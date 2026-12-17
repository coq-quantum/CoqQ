# Rocq Crypto tutorial on programs, types, modules, and permissions

<a id="scope"></a>

## 0. The front end and the semantics

This tutorial introduces the four front-end files in the `quantum.crypto_lang` namespace in dependency order.

- [`syntax.v`](syntax.v) defines the object language, mutually coinductive procedures and modules, context projections, and the dependency graph.
- [`typing.v`](typing.v) gives declarative rules and executable checks for quantum registers, expressions, patterns, commands, procedures, and modules.
- [`permission.v`](permission.v) covers permissions on call targets, reachability through calls, access to classical and quantum resources, and finite effect summaries.
- [`module_types.v`](module_types.v) introduces module types using Hierarchy Builder (HB) and illustrates them with a counter, a client, and permission checks.

Given a Rocq procedure `Proc` or module `ModuleObj`, the front end can check its syntax, default context, finite dependencies, and static permissions. Each call node stores the actual procedure object. Checking requires no access to the runtime classical store or the quantum state.

The front end imports `language` from CoqQ's `quantum.example.relational` in `typing.v`. See the [project guide](README.md) for the environment, compilation order, and kernel checks.

`ModuleWF`, `ProcWF`, and proofs of permissions provide static premises. To conclude that execution preserves a particular part of the store, we also need the corresponding semantic theorem. The [mathematical account](SEMANTICS.md) presents the operational semantics, the classical–quantum denotational semantics, and their equivalence. The [guide to the formalization](semantics/README.md) identifies the Rocq theorems and their hypotheses.

---

## 1. Object model

### 1.1 Names, procedure kinds, and declarations

The object language uses Rocq strings for names.

```coq
Definition Name := string.
Inductive ProcKind := Classical | Quantum.
```

A `Classical` procedure can call only classical procedures. A `Quantum` procedure can call either kind.

$$
\mathsf{kind\_allows}(k_1,k_2) \iff
\begin{cases}
k_2=\mathsf{Classical},&k_1=\mathsf{Classical},\\
\mathsf{True},&k_1=\mathsf{Quantum}.
\end{cases}
$$

Classical and quantum variables have separate declaration types.

```coq
Record QDecl := {
  qdecl_name : Name;
  qdecl_type : qreg.qType
}.

Record VarDecl := {
  decl_name : Name;
  decl_type : Type
}.
```

CoqQ represents quantum types by codes in `qreg.qType`. Classical types are native Rocq types in `Type`. The following helpers provide convenient notation for the record constructors.

```coq
qdeclare "q" qreg.QBool
 declare "x" nat
```

A quantum declaration adds its name to the quantum context, and a classical declaration adds its name to the classical context. A name alone does not designate a memory address. Quantum checks identify resources through `Root` and `View`, while classical access checks use the module and field names together.

### 1.2 Quantum register syntax

A quantum register is an untyped syntax tree. The checker computes its type.

```coq
Inductive QReg : Type :=
| QVar : Name -> QReg
| QPair : QReg -> QReg -> QReg
| QFst : QReg -> QReg
| QSnd : QReg -> QReg.
```

The corresponding grammar is

$$
r ::= x_q \mid (r,r) \mid \mathsf{fst}(r) \mid \mathsf{snd}(r).
$$

`QFst` and `QSnd` carry no type annotations. If `r` has type `QPair A B`, then `fst(r)` has type `A` and `snd(r)` has type `B`. Thus, for disjoint `a` and `b`, the register `(fst(a,b),b)` denotes two disjoint systems. In `fst(q,q)`, resolution detects the repeated resource in the inner pair. Projecting from that pair cannot make it valid.

### 1.3 Patterns and expressions

Patterns specify the destinations of assignments, declarations, procedure results, and measurement outcomes.

```coq
Inductive Pattern : Type :=
| PIgnore : Pattern
| PVar : Name -> Pattern
| PPair : Type -> Type -> Pattern -> Pattern -> Pattern.
```

The two type parameters of `PPair A B p q` are classical data stored in the pattern constructor. They introduce no additional runtime context. The following recursive function collects the names bound by a pattern.

$$
\begin{aligned}
\mathsf{targets}(\_)&=[];\\
\mathsf{targets}(x)&=[x];\\
\mathsf{targets}((p,q))&=\mathsf{targets}(p)++\mathsf{targets}(q)
\end{aligned}
$$

The resulting list must satisfy `NoDup`.

Expressions use native Rocq functions for pure computation. The object language has no lambda constructor.

```coq
Inductive Expr : Type :=
| EVar : Name -> Expr
| ENative : forall A : Type, A -> Expr
| EApply : forall A B : Type, (A -> B) -> Expr -> Expr
| EPair : Expr -> Expr -> Expr.
```

The abstract syntax is

$$
e ::= x \mid \langle v:A\rangle \mid F(e) \mid (e_1,e_2).
$$

`EApply` takes one expression argument. For a binary function, `eapply2` pairs the two expressions before applying the native function. The explicit `EPair` constructor lets programs build product values for arguments and results. It never copies a quantum state.

Common notation for native values includes the following forms.

```coq
eunit : Expr
 enat n : Expr
 ebool b : Expr
```

Expressions carry no context index. The supplied `Context` determines whether `EVar x` is valid.

### 1.4 Commands

Commands form a finite, strictly positive inductive syntax. A procedure can call itself or participate in mutual recursion through the `Proc` values stored directly in call nodes.

```coq
Inductive Command (P : Type) : Type :=
| CSkip
| CAbort
| CSeq : Command P -> Command P -> Command P
| CBlock : Command P -> Command P
| CDeclare : VarDecl -> option Expr -> Command P
| CAssign : Pattern -> Expr -> Command P
| CSample : Type -> Pattern -> Expr -> Command P
| CIf : Expr -> Command P -> Command P -> Command P
| CWhile : Expr -> Command P -> Command P
| CCall : Pattern -> P -> list Expr -> list QReg -> Command P
| CQuantumDeclare : QDecl -> Command P
| CQuantumInit : QReg -> Expr -> Command P
| CQuantumApply : Expr -> QReg -> Command P
| CMeasure : qreg.qType -> Pattern -> Expr -> QReg -> Command P.
```

`Cmd` abbreviates `Command Proc`. The table summarizes each constructor.

| Constructor | Static interpretation |
|---|---|
| `CSkip`, `CAbort` | Do nothing, or abort explicitly without a normal return. |
| `CSeq c1 c2` | Execute in sequence. Local declarations introduced by `c1` are in scope in `c2`. |
| `CBlock c` | Check `c` in a local scope. The resource semantics handles local quantum systems at the end of their lifetime. |
| `CDeclare d init` | Declare a classical local variable with an optional initializer. |
| `CAssign p e` | Write the value of `e` to pattern `p`. |
| `CSample T p e` | Sample from an expression of type `Distribution T` and write the result to `p`. |
| `CIf e c1 c2` | Require a `bool` guard and check both branches. |
| `CWhile e c` | Require a `bool` guard and check the body. The static scan computes an upper bound on the set of resources used by inspecting the body once. |
| `CCall dst f args qargs` | Call the actual procedure `f`, passing classical arguments by value and quantum registers by reference. |
| `CQuantumDeclare d` | Declare a local quantum variable. The static summary records `Allocate` and `Reset`. The operational semantics initializes the system to the zero state and traces it out at the end of its lifetime. |
| `CQuantumInit r e` | Initialize register `r` using a `Ket` expression. |
| `CQuantumApply e r` | Apply a `Gate` of the appropriate type to `r`. |
| `CMeasure o p e r` | Apply an `Instrument o` to `r` and write the outcome to a pattern of type `Outcome o`. |

The language has no `return` command. A procedure stores its result expression in `proc_return`. The operational semantics defines how to evaluate it.

---

## 2. Procedures, modules, and context recovery

### 2.1 Mutually coinductive objects

Rocq defines procedures and modules by mutual coinduction.

```coq
CoInductive Proc : Type := ProcDef {
  proc_kind : ProcKind;
  proc_owner : option ModuleObj;
  proc_name : Name;
  proc_parameters : list VarDecl;
  proc_qparameters : list QDecl;
  proc_result : Type;
  proc_body : Command Proc;
  proc_return : Expr
}
with ModuleObj : Type := ModuleDef {
  module_name : Name;
  module_globals : list VarDecl;
  module_qglobals : list QDecl;
  module_procedures : list Proc
}.
```

The `proc_owner` field is either `None` or `Some` applied to an actual module value. A module stores its procedure objects directly in a list. Neither `ProcDef` nor `ModuleDef` requires name lookup or an external registry. Mutually recursive `CoFixpoint` definitions can construct a module together with its members and can also express cycles of recursive calls.

### 2.2 Default contexts

For a procedure `p`, the following projections obtain its module fields directly from `proc_owner`.

$$
\begin{aligned}
\mathsf{fieldsC}(p)&=
\begin{cases}
\mathsf{module\_globals}(M),&\mathsf{proc\_owner}(p)=\mathsf{Some}(M),\\
[],&\mathsf{None},
\end{cases}\\
\mathsf{fieldsQ}(p)&=
\begin{cases}
\mathsf{module\_qglobals}(M),&\mathsf{proc\_owner}(p)=\mathsf{Some}(M),\\
[],&\mathsf{None},
\end{cases}\\
\mathsf{entryC}(p)&=\mathsf{proc\_parameters}(p)++\mathsf{fieldsC}(p),\\
\mathsf{entryQ}(p)&=\mathsf{proc\_qparameters}(p)++\mathsf{fieldsQ}(p).
\end{aligned}
$$

`[context of p]` denotes `(fieldsC p, fieldsQ p)`. Each actual procedure therefore determines a unique default context, with no need to look up its owner by name.

A module owns a procedure under the following condition.

$$
\mathsf{Own}(M,p) \iff p\in\mathsf{module\_procedures}(M)
\land \mathsf{proc\_owner}(p)=\mathsf{Some}(M).
$$

`Own` checks both list membership and the owner field. A procedure that names the correct owner but is absent from the module's procedure list fails this check.

A procedure signature has the following form.

$$
\begin{aligned}
\mathsf{Signature}(p,k,\bar A,\bar Q,R) \iff{}&
\mathsf{proc\_kind}(p)=k\\
&\land \mathsf{map}~\mathsf{decl\_type}(\mathsf{proc\_parameters}(p))=\bar A\\
&\land \mathsf{map}~\mathsf{qdecl\_type}(\mathsf{proc\_qparameters}(p))=\bar Q\\
&\land \mathsf{proc\_result}(p)=R.
\end{aligned}
$$

### 2.3 Dependency graph

The graph has two kinds of nodes and three kinds of direct edges.

```coq
Inductive Node := ProcNode : Proc -> Node | ModuleNode : ModuleObj -> Node.
```

$$
\begin{aligned}
\frac{\mathsf{proc\_owner}(p)=\mathsf{Some}(M)}
     {\mathsf{ProcNode}(p)\leadsto\mathsf{ModuleNode}(M)}
&\quad(D_{\mathrm{owner}})\\[1em]
\frac{q\in\mathsf{calls}(\mathsf{proc\_body}(p))}
     {\mathsf{ProcNode}(p)\leadsto\mathsf{ProcNode}(q)}
&\quad(D_{\mathrm{call}})\\[1em]
\frac{p\in\mathsf{module\_procedures}(M)}
     {\mathsf{ModuleNode}(M)\leadsto\mathsf{ProcNode}(p)}
&\quad(D_{\mathrm{member}})
\end{aligned}
$$

`Reach` is the reflexive transitive closure of these edges. `CallReach` takes the same closure using only call edges. This gives the following dependency predicates.

```coq
ProcDepends p q   := Reach (ProcNode p) (ProcNode q)
ProcModules p M   := Reach (ProcNode p) (ModuleNode M)
ModuleProcs M p   := Reach (ModuleNode M) (ProcNode p)
ModuleDepends M N := Reach (ModuleNode M) (ModuleNode N)
```

For a finite path, `follow_path root path` follows a sequence of indices into successive `successors` lists. It satisfies

$$
\mathsf{Reach}(x,y)\iff
\exists\pi,\mathsf{follow\_path}(x,\pi)=\mathsf{Some}(y).
$$

`recover_context root path` applies `node_context` to the endpoint. This lets us recover dependencies and their contexts starting from either a procedure or a module. The predicate `DependencyClosed P root` has the form

$$
\forall x,\mathsf{Reach}(root,x)\to P(x).
$$

The well-formedness and finite permission checks below use this predicate to express closure. It introduces no runtime global environment.

---

## 3. Quantum registers, type codes, and references

### 3.1 Roots, views, and disjointness

The following data describe references to quantum resources separately from the `QReg` syntax.

```coq
Inductive Root :=
| GlobalRoot : Name -> Name -> Root
| LocalRoot : nat -> Root.

Inductive View :=
| VRegion : (Root * list bool) -> View
| VPair : View -> View -> View.
```

`GlobalRoot module field` denotes a module's quantum field. `LocalRoot n` denotes the identifier allocated by a local quantum declaration. In a path, `false` selects the left component and `true` the right.

Two regions overlap precisely when they have the same root and one path is a prefix of the other.

$$
\mathsf{Overlap}((r,p),(s,q))\iff
r=s\land(\mathsf{Prefix}(p,q)\lor\mathsf{Prefix}(q,p)).
$$

A list of regions is separated under the following condition.

$$
\begin{aligned}
\mathsf{Separated}([])&\iff\mathsf{True},\\
\mathsf{Separated}(r::R)&\iff
(\forall s\in R,\neg\mathsf{Overlap}(r,s))\land\mathsf{Separated}(R).
\end{aligned}
$$

The functions `overlapb` and `separatedb` compute these predicates. The lemmas `overlapb_spec` and `separatedb_spec` prove that their Boolean results agree with the corresponding propositions.

### 3.2 Typing rules for registers

We write the register typing judgment `QRegTyped Q r A` as `Q ⊢ r : A`.

$$
\frac{\mathsf{qlookup}(x,Q)=A}{Q\vdash QVar(x):A}
\quad
\frac{Q\vdash r:A\qquad Q\vdash s:B}{Q\vdash QPair(r,s):QPair(A,B)}
$$

$$
\frac{Q\vdash r:QPair(A,B)}{Q\vdash QFst(r):A}
\qquad
\frac{Q\vdash r:QPair(A,B)}{Q\vdash QSnd(r):B}.
$$

The function `reg_type Q r` computes this judgment. It looks up variables, checks the components of pairs recursively, and permits projection only from a type of the form `QPair A B`. Its correctness property is

$$
\mathsf{reg\_type}(Q,r)=\mathsf{Some}(A)
\iff Q\vdash r:A.
$$

Register types are unique. If `Q ⊢ r : A` and `Q ⊢ r : B`, then `A = B`. The function `same_qtype` decides equality of quantum type codes. The checker assumes no general decision procedure for equality of classical types in Rocq's `Type`.

The caller's actual view has a separate typing judgment relative to the root types, `ViewTyped(roots,v,A)`.

$$
\frac{roots(r)=A}{ViewTyped(roots,VRegion(r,[]),A)}
\quad
\frac{ViewTyped(roots,v,A)\quad ViewTyped(roots,w,B)}
 {ViewTyped(roots,VPair(v,w),QPair(A,B))}
$$

$$
\frac{ViewTyped(roots,v,QPair(A,B))}{ViewTyped(roots,first(v),A)}
\qquad
\frac{ViewTyped(roots,v,QPair(A,B))}{ViewTyped(roots,second(v),B)}.
$$

The corresponding judgment for environments is

$$
EnvTyped(roots,Q,E):=\forall x,A,
qlookup(x,Q)=Some(A)\Rightarrow
\exists v,E(x)=Some(v)\land ViewTyped(roots,v,A).
$$

`resolve_preserves_typing` relates the type of a syntactic register to the type of its resolved view. `bind_qargs_typed` relates a list of quantum parameters to the caller's list of views.

### 3.3 Resolving quantum arguments

`resolve env r` follows these recursive rules.

$$
\begin{aligned}
\mathsf{resolve}(E,QVar(x))&=\mathsf{checked\_view}(E(x)),\\
\mathsf{resolve}(E,QPair(r,s))&=\mathsf{checked\_view}(VPair(v,w))\\
&\quad\text{if }\mathsf{resolve}(E,r)=v,\ \mathsf{resolve}(E,s)=w,\\
\mathsf{resolve}(E,QFst(r))&=\mathsf{checked\_view}(\mathsf{first}(v)),\\
\mathsf{resolve}(E,QSnd(r))&=\mathsf{checked\_view}(\mathsf{second}(v)).
\end{aligned}
$$

Here `checked_view v` returns `Some v` only if `regions v` is separated. A list of arguments must also satisfy

$$
\mathsf{checked\_registers}(E,\bar r)=\mathsf{Some}(\bar v)
\iff
\mathsf{resolve\_many}(E,\bar r)=\mathsf{Some}(\bar v)
\land\mathsf{Separated}(\mathsf{all\_regions}(\bar v)).
$$

Thus all quantum arguments in a single call must be mutually disjoint. The register supplied to a gate or a measurement must also be internally disjoint.

### 3.4 Passing quantum parameters by reference

`bind_qargs params args` binds formal parameter names to actual values of type `View`. The function `merge_qenv` overlays these bindings on the module's global environment. Each quantum parameter in the body is another name for the caller's register, so no quantum state is copied. `ViewTyped roots v A` relates the root types to the product structure of the view. `resolve_preserves_typing` ensures that successful resolution preserves types.

A local quantum declaration allocates a fresh `LocalRoot next`. The predicates `FreshEnv` and `ResourceChecked` ensure that this identifier is unused. The front end records this resource requirement. The operational semantics handles initialization to the zero state and the partial trace at scope exit, independently of the `QReg` constructors.

The two propositions are

$$
\mathsf{FreshEnv}(E,next):\iff
\forall name,v,n,path,
E(name)=Some(v)\land (LocalRoot(n),path)\in regions(v)\Rightarrow n<next,
$$

$$
\begin{aligned}
\mathsf{ResourceChecked}(p,args,next):\iff{}&
\forall v,n,path,
v\in args\land(LocalRoot(n),path)\in regions(v)\Rightarrow n<next\\
&\land\exists last,check\_procedure(p,args,next)=Some(last).
\end{aligned}
$$

---

## 4. Declarative typing rules

This section presents the specification in `typing.v` as propositions in `Prop`. Later in the same file, the `check_*` functions produce finite lists of constraints of type `Constraints`. The `*_sound` lemmas link these results to the propositions.

### 4.1 Expressions

We write `ExprTyped G e A` as `G ⊢ e : A`.

$$
\frac{\mathsf{lookup}(x,G)=\mathsf{Some}(A)}{G\vdash EVar(x):A}
\quad(T\text{-Var})
$$

$$
\frac{v:A\text{ in Rocq}}{G\vdash ENative(v):A}
\quad(T\text{-Native})
$$

$$
\frac{G\vdash e:A}{G\vdash EApply(f,e):B}
\quad f:A\to B
\quad(T\text{-Apply})
$$

$$
\frac{G\vdash e:A\qquad G\vdash f:B}{G\vdash EPair(e,f):A*B}
\quad(T\text{-Pair}).
$$

`result_carrier G e` infers a type by finite recursion. The lemma `typed_result_carrier` states that

$$
G\vdash e:A\Rightarrow\mathsf{result\_carrier}(G,e)=\mathsf{Some}(A).
$$

If `lookup x G=None`, then `G⊬EVar(x):A`. A variable expression cannot introduce a missing binding. Expression types are unique.

$$
(G\vdash e:A\land G\vdash e:B)\Rightarrow A=B.
$$

### 4.2 Patterns and arguments

We write `PatternTyped G p A` as `G ⊢ p : A`.

$$
\frac{}{G\vdash PIgnore:A}\quad(T\text{-Ignore})
\qquad
\frac{\mathsf{lookup}(x,G)=A}{G\vdash PVar(x):A}\quad(T\text{-Target})
$$

$$
\frac{G\vdash p:A\qquad G\vdash q:B}
 {G\vdash PPair(A,B,p,q):A*B}\quad(T\text{-TargetPair}).
$$

A destination must additionally satisfy

$$
\mathsf{TargetTyped}(G,p,A)\iff
G\vdash p:A\land\mathsf{NoDup}(\mathsf{pattern\_targets}(p)).
$$

The argument list judgment is written `G ⊢ \bar e : \bar d`.

$$
\frac{}{G\vdash []:[]}\quad
\frac{G\vdash e:\mathsf{decl\_type}(d)\qquad G\vdash\bar e:\bar d}
 {G\vdash e::\bar e:d::\bar d}.
$$

For quantum arguments the judgment is `QArgumentsTyped Q rs ds`.

$$
\frac{Q\vdash r:\mathsf{qdecl\_type}(d)\qquad Q\vdash\bar r:\bar d}
 {Q\vdash r::\bar r:d::\bar d}.
$$

### 4.3 Commands

We write the command judgment as

$$
(k,O;G,Q)\vdash c,
$$

which corresponds to `LocalCmdTyped k O G Q c` in Rocq. In a sequence, the second command is checked in the context left by the first.

$$
\frac{(k,O;G,Q)\vdash c_1\qquad
(k,O;\mathsf{context\_after}(G,c_1),\mathsf{qcontext\_after}(Q,c_1))\vdash c_2}
{(k,O;G,Q)\vdash CSeq(c_1,c_2)}.
$$

The basic rules are

$$
\frac{}{(k,O;G,Q)\vdash CSkip}\qquad
\frac{}{(k,O;G,Q)\vdash CAbort}
$$

$$
\frac{(k,O;G,Q)\vdash c}{(k,O;G,Q)\vdash CBlock(c)}.
$$

A classical declaration requires a name fresh for both the classical and the quantum context.

$$
\frac{x\notin\mathsf{names}(G)++\mathsf{qnames}(Q)\qquad
I=None\ \lor\ G\vdash e:A}
{(k,O;G,Q)\vdash CDeclare(\mathsf{declare}(x,A),I)}.
$$

Assignment, sampling, branching, and iteration use the following rules.

$$
\frac{G\vdash p:A\quad\mathsf{NoDup}(\mathsf{targets}(p))\quad G\vdash e:A}
{(k,O;G,Q)\vdash CAssign(p,e)}
$$

$$
\frac{G\vdash p:A\quad\mathsf{NoDup}(\mathsf{targets}(p))\quad G\vdash e:\mathsf{Distribution}(A)}
{(k,O;G,Q)\vdash CSample(A,p,e)}
$$

$$
\frac{G\vdash e:bool\quad(k,O;G,Q)\vdash c_1\quad(k,O;G,Q)\vdash c_2}
{(k,O;G,Q)\vdash CIf(e,c_1,c_2)}
\qquad
\frac{G\vdash e:bool\quad(k,O;G,Q)\vdash c}
{(k,O;G,Q)\vdash CWhile(e,c)}.
$$

A procedure call must satisfy all the premises of the following rule.

$$
\frac{
G\vdash\bar e:\mathsf{proc\_parameters}(p)
\quad G\vdash dst:\mathsf{proc\_result}(p)
\quad k\mathrel{\triangleright}\mathsf{proc\_kind}(p)
\quad Q\vdash\bar r:\mathsf{proc\_qparameters}(p)}
{(k,O;G,Q)\vdash CCall(dst,p,\bar e,\bar r)}.
$$

Here `k ▹ l` denotes `kind_allows k l`. The call stores the procedure object `p` directly.

Only quantum procedures admit quantum commands.

$$
\frac{k=Quantum\quad x\notin\mathsf{names}(G)++\mathsf{qnames}(Q)}
{(k,O;G,Q)\vdash CQuantumDeclare(\mathsf{qdeclare}(x,A))}
$$

$$
\frac{k=Quantum\quad Q\vdash r:T\quad G\vdash e:\mathsf{Ket}(T)}
{(k,O;G,Q)\vdash CQuantumInit(r,e)}
$$

$$
\frac{k=Quantum\quad Q\vdash r:T\quad G\vdash e:\mathsf{Gate}(T)}
{(k,O;G,Q)\vdash CQuantumApply(e,r)}
$$

$$
\frac{k=Quantum\quad Q\vdash r:T\quad G\vdash e:\mathsf{Instrument}(o,T)\quad
G\vdash p:\mathsf{Outcome}(o)}
{(k,O;G,Q)\vdash CMeasure(o,p,e,r)}.
$$

`LocalCmdTyped` updates `G` and `Q` recursively along a sequence. Each branch restores the enclosing context on exit. Local declarations inside a `CBlock` or a loop stay within its scope.

The command judgment `CmdTyped` additionally requires every actual callee to pass the typing check over its entire call closure.

$$
\mathsf{CmdTyped}(k,O,G,Q,c)\iff
\mathsf{LocalCmdTyped}(k,O,G,Q,c)\land
\forall q, q\in\mathsf{calls}(c)\Rightarrow\mathsf{ProcTyped}(q).
$$

This extra condition separates the local syntax check from recursive checks on callees. At each call, `LocalCmdTyped` checks only the arguments, registers, and context of the current command.

The `owner` parameter belongs to the interface of `LocalCmdTyped`. Individual cases do not look up a module. The predicates `ProcedureOwnership`, `ModuleDeclarations`, and `GraphWF` check ownership, so command syntax needs neither name resolution nor a dynamic table of owners.

### 4.4 Procedure typing

The procedure body is checked in the default context formed from the entry parameters and the owner's fields.

$$
\begin{aligned}
\mathsf{ProcBodyTyped}(p,C,R)\iff{}&
\mathsf{NoDup}(\mathsf{names}(\bar x++C)++\mathsf{qnames}(\bar q++R))\\
&\land(\mathsf{kind}(p)=Classical\Rightarrow\bar q=[])\\
&\land\mathsf{LocalCmdTyped}(\mathsf{kind}(p),\mathsf{owner}(p),\bar x++C,\bar q++R,\mathsf{body}(p))\\
&\land\mathsf{ExprTyped}(\mathsf{context\_after}(\bar x++C,\mathsf{body}(p)),\mathsf{return}(p),\mathsf{result}(p)).
\end{aligned}
$$

$$
\mathsf{LocalProcTyped}(p):=\mathsf{ProcBodyTyped}(p,\mathsf{fieldsC}(p),\mathsf{fieldsQ}(p)).
$$

Typing over the full call closure is defined by

$$
\mathsf{ProcTyped}(p)\iff
\forall q,\mathsf{CallReach}(p,q)\Rightarrow\mathsf{LocalProcTyped}(q).
$$

The procedure and each recursively reachable callee must therefore use their own default contexts. `Typed` gives a coinductive formulation of this condition. The lemma `typed_iff_proc_typed` proves the two formulations equivalent.

### 4.5 Module well-formedness

Module declarations obey the following rules.

$$
\begin{aligned}
\mathsf{ModuleDeclarations}(M)\iff{}&
\mathsf{NoDup}(\mathsf{names}(\mathsf{globals}(M))++\mathsf{qnames}(\mathsf{qglobals}(M)))\\
&\land\mathsf{NoDup}(\mathsf{map}\ \mathsf{proc\_name}(\mathsf{members}(M)))\\
&\land\mathsf{Forall}(\lambda p.\mathsf{owner}(p)=\mathsf{Some}(M),\mathsf{members}(M)).
\end{aligned}
$$

Shared schemas must agree. Within a dependency closure, modules with the same name must declare identical classical and quantum fields.

$$
\begin{aligned}
\mathsf{SharedSchemaCoherent}(root)\iff{}&
\forall M,N,\mathsf{Reach}(root,M)\land\mathsf{Reach}(root,N)\\
&\land\mathsf{name}(M)=\mathsf{name}(N)\\
&\Rightarrow\mathsf{globals}(M)=\mathsf{globals}(N)\land\mathsf{qglobals}(M)=\mathsf{qglobals}(N).
\end{aligned}
$$

Local well-formedness of a node is defined by

$$
\mathsf{NodeLocalWF}(ProcNode(p))\iff
\mathsf{ProcedureOwnership}(p)\land\mathsf{LocalProcTyped}(p),
$$

where

$$
\begin{aligned}
\mathsf{OriginOwn}(Some(M),p)&\iff\mathsf{Own}(M,p),\\
\mathsf{OriginOwn}(None,p)&\iff\mathsf{proc\_owner}(p)=None,\\
\mathsf{ProcedureOwnership}(p)&:=\mathsf{OriginOwn}(\mathsf{proc\_owner}(p),p),\\
\mathsf{OriginValid}(Some(M),p)&:=\mathsf{Own}(M,p)\land\mathsf{ModuleDeclarations}(M),\\
\mathsf{OriginValid}(None,p)&:=\mathsf{proc\_owner}(p)=None.
\end{aligned}
$$

The last two lines expand the pattern match in the Rocq definition of `OriginValid`. An independent procedure has no additional module declaration obligation.

$$
\mathsf{NodeLocalWF}(ModuleNode(M))\iff\mathsf{ModuleDeclarations}(M).
$$

Combining these conditions gives

$$
\begin{aligned}
\mathsf{GraphWF}(root)&\iff
\mathsf{DependencyClosed}(\mathsf{NodeLocalWF},root)\land
\mathsf{SharedSchemaCoherent}(root),\\
\mathsf{ModuleWF}(M)&:=\mathsf{GraphWF}(ModuleNode(M)),\\
\mathsf{ProcWF}(p)&:=\mathsf{GraphWF}(ProcNode(p)).
\end{aligned}
$$

`ModuleWF` enforces typing, ownership, valid declarations, and agreement of shared schemas throughout the dependency closure. Permission checks remain separate. The HB record `WFModule` packages only a proof of `ModuleWF` with its carrier.

---

## 5. Executable type checking and constraints

### 5.1 Checking equality by proof

The static checker produces results of the following type.

```coq
Inductive CheckItem : Type :=
| NativeTypeEquation : Type -> Type -> CheckItem
| ActualNodeEquation : Node -> Node -> CheckItem
| ActualNodeDisequality : Node -> Node -> CheckItem
| ActualOwnerEquation : Origin -> Origin -> CheckItem
| ClassicalSchemaEquation : Context -> Context -> CheckItem
| QuantumSchemaEquation : QContext -> QContext -> CheckItem
| Invalid : CheckError -> CheckItem.
```

Each check item denotes a proposition.

$$
\begin{aligned}
\mathsf{holds}(\mathsf{NativeTypeEquation}(A,B))&\iff A=B,\\
\mathsf{holds}(\mathsf{ActualNodeEquation}(x,y))&\iff x=y,\\
\mathsf{holds}(\mathsf{ActualNodeDisequality}(x,y))&\iff x\ne y,\\
\mathsf{holds}(\mathsf{ActualOwnerEquation}(A,B))&\iff A=B,\\
\mathsf{holds}(\mathsf{ClassicalSchemaEquation}(G,H))&\iff G=H,\\
\mathsf{holds}(\mathsf{QuantumSchemaEquation}(Q,R))&\iff Q=R,\\
\mathsf{holds}(\mathsf{Invalid}(e))&\iff\mathsf{False}.
\end{aligned}
$$

A list of items holds when every item holds.

$$
\mathsf{holds}([])=\mathsf{True},\qquad
\mathsf{holds}(c::C)=\mathsf{holds}(c)\land\mathsf{holds}(C).
$$

Equalities between native Rocq types or procedure objects remain explicit proof obligations. The front end can discharge a `CheckItem` with evidence verified by the kernel. A failed conversion check does not prove disequality, and an `Invalid` item cannot be discarded.

The relation `CheckReduction original residual` has three rules.

$$
\frac{}{\mathsf{CheckReduction}([],[])}
\qquad
\frac{R\leadsto R'}{c::R\leadsto c::R'}
\qquad
\frac{\mathsf{constraint\_holds}(c)\quad R\leadsto R'}{c::R\leadsto R'}.
$$

The lemma `check_reduction_empty_sound` proves `holds original` whenever the original constraints reduce to the empty list.

### 5.2 Checking registers and procedures

`check_command env next c` recursively checks quantum declarations, call arguments, and registers used by gates and measurements. It checks both branches of a conditional and restores the enclosing environment after checking a loop body. The function `entry_references p args` checks disjointness across all actual quantum arguments, the number of parameter bindings, and their names. It then merges the parameter environment with the owner's global environment. The caller must supply separate evidence of view typing using `Forall2 ViewTyped` and `bind_qargs_typed`, since `entry_references` itself checks neither `ViewTyped` nor `qType`. The access checker validates the arguments separately with `access_argumentsb`.

`check_procedure p args next` starts the check. `ResourceChecked p args next` also requires `n < next` for every `LocalRoot n` in scope and a successful check yielding a final allocation index.

The following functions check classical expressions and commands.

```coq
infer_expr G e : option (Type * Constraints)
check_expr G e expected : Constraints
check_pattern G p T : Constraints
check_arguments G es ds : Constraints
check_qarguments Q rs ds : bool
check_local_command kind G Q c : Constraints
check_local_procedure p : Constraints
```

The lemmas `infer_expr_sound`, `check_expr_sound`, `check_pattern_sound`, `check_arguments_sound`, `check_local_command_sound`, and `check_local_procedure_sound` connect these functions to the declarative rules of Section 4, respectively. The functions `check_module_typing` and `check_proc_typing` generate module and procedure constraints over a finite dependency table. The tactics `check_module` and `check_proc` automate proofs of `ModuleWF` and `ProcWF` for the existing syntax.

### 5.3 Checking modules and procedures with finite dependency tables

The finite list `table` stores actual `Node` values. Each row of `rows` gives the successor indices of one node. The list `members` records each procedure's index in its owner's member list. These data must satisfy

$$
\begin{aligned}
\mathsf{FiniteConstraintsValid}(T,R,I)&:=\mathsf{holds}(\mathsf{finite\_module\_constraints}(T,R,I)),\\
\mathsf{check\_graph\_typing}(x,T,R,I,k)&:=\mathsf{root\_equation}(x,T,k)++\mathsf{finite\_module\_constraints}(T,R,I),\\
\mathsf{check\_module\_typing}(M,...)&:=\mathsf{check\_graph\_typing}(ModuleNode(M),...),\\
\mathsf{check\_proc\_typing}(p,...)&:=\mathsf{check\_graph\_typing}(ProcNode(p),...).
\end{aligned}
$$

If the root index falls outside the table, the result contains `Invalid InvalidIndex`. When all root equalities, local node constraints, successor indices, and shared schema constraints hold, we obtain

$$
\begin{aligned}
\mathsf{holds}(\mathsf{check\_module\_typing}(M,...))&\Rightarrow\mathsf{ModuleWF}(M),\\
\mathsf{holds}(\mathsf{check\_proc\_typing}(p,...))&\Rightarrow\mathsf{ProcWF}(p).
\end{aligned}
$$

The tactics `check_module` and `check_proc` inspect `successors` incrementally from the root. They use Rocq conversion to match actual objects with table entries. They fail if they exhaust the budget or encounter an opaque object that prevents further exploration. Names alone never determine a global mapping.

---

## 6. Call permissions

### 6.1 Abstract predicates

The basic permission relation takes actual objects as arguments.

$$
\mathsf{Permission}:=\mathsf{Origin}\to\mathsf{Proc}\to\mathsf{Origin}\to\mathsf{Proc}\to\mathsf{Prop}.
$$

For procedures we write

$$
\mathsf{Allowed}(p,q):=\mathsf{permit}(owner(p),p,owner(q),q).
$$

Direct calls and their closure are given by

$$
\begin{aligned}
\mathsf{LocalAllowed}(p)&:=\forall q,\mathsf{DirectCall}(p,q)\Rightarrow\mathsf{Allowed}(p,q),\\
\mathsf{Audit}(p)&:=\forall q,\mathsf{CallReach}(p,q)\Rightarrow\mathsf{LocalAllowed}(q),\\
\mathsf{GraphAudit}(root)&:=\mathsf{DependencyClosed}(\lambda x.\
  \begin{cases}\mathsf{LocalAllowed}(p),&x=ProcNode(p)\\\mathsf{True},&x=ModuleNode(M),\end{cases}\ root).
\end{aligned}
$$

Since `CallReach` is reflexive, the edge condition in `Audit p` applies to the outgoing calls of `p` itself, including recursive calls. `GraphAudit` also follows ownership and membership edges.

A `CallChain` must contain at least one direct call edge.

$$
\frac{\mathsf{DirectCall}(p,q)}{\mathsf{CallChain}(p,q)}
\qquad
\frac{\mathsf{DirectCall}(p,r)\quad\mathsf{CallChain}(r,q)}
 {\mathsf{CallChain}(p,q)}.
$$

`AuthorizedPath` attaches a proof of `Allowed` to each edge. Consequently,

$$
\mathsf{CallChain}(p,q)\land\mathsf{Audit}(p)
\Rightarrow\mathsf{Audit}(q)\land\mathsf{AuthorizedPath}(p,q).
$$

`Checked p K` combines `ProcWF`, `Audit`, and the coverage condition `Covers p K` for fixed external entry points.

$$
\mathsf{Checked}(p,K)\iff
\mathsf{ProcWF}(p)\land\mathsf{Audit}_{permit}(p)\land
\mathsf{Covers}(p,K).
$$

After instantiation, `CheckedInstance` carries four additional pieces of evidence. They establish `Forall2 ViewTyped` for quantum parameters and actual views, `EnvTyped` for the entry environment, freshness of the local root index, and `CallResourceChecked`. Its structure is

$$
\begin{aligned}
\mathsf{CheckedInstance}(p,K,roots,args,next)\iff{}&
\mathsf{Checked}(p,K)\\
&\land\mathsf{Forall2}(ViewTyped(roots),qparams(p),args)\\
&\land\mathsf{EntryEnvTyped}(p,roots,args)\\
&\land\mathsf{FreshRoots}(roots,next)\\
&\land\mathsf{CallResourceChecked}(p,args,next).
\end{aligned}
$$

`BoolPermission` presents the same relation through a Boolean function.

$$
\mathsf{BoolPermission}:=Origin\to Proc\to Origin\to Proc\to bool,
\qquad
\mathsf{permission\_of}(b)(A,p,B,q)\iff b(A,p,B,q)=true.
$$

`check_local_permissions` scans the entries of `calls (proc_body p)` one by one. Its specification is

$$
\mathsf{check\_local\_permissions}(b,p)=true
\iff\mathsf{LocalAllowed}(p)\text{ under }\mathsf{permission\_of}(b).
$$

`check_call_permissions` follows only call edges to establish `Audit`. The function `check_graph_permissions` also follows ownership and membership edges to establish `GraphAudit`. Both check permissions to call procedures. Access to resources requires a separate check.

### 6.2 Selectors and masks

There are three forms of call target selector.

```coq
Inductive CallSelector :=
| SelectProc : Proc -> CallSelector
| SelectMembers : ModuleObj -> CallSelector
| SelectExports : ModuleObj -> list Proc -> CallSelector.
```

$$
\begin{aligned}
\mathsf{entries}(SelectProc(p))&=[p],\\
\mathsf{entries}(SelectMembers(M))&=\mathsf{members}(M),\\
\mathsf{entries}(SelectExports(M,ps))&=ps,\\
\mathsf{selects}(s,p)&\iff p\in\mathsf{entries}(s).
\end{aligned}
$$

`SelectorWF` requires `ProcWF` for `SelectProc` and `ModuleWF` for `SelectMembers`. For `SelectExports M ps` it requires both `ModuleWF M` and `Forall (Own M) ps`. The selector itself does not check names or signatures. When `ps` comes from an HB module type view, the view supplies those guarantees.

A mask records a Boolean selection decision for each table slot.

$$
\mathsf{MaskCorrect}(T,b)\iff
|b.values|=|T|\land
\forall i,p,\mathsf{nth\_error}(T,i)=p\Rightarrow
(b[i]=true\iff\mathsf{selects}(b.selector,p)).
$$

`selected bs p` holds when some mask selects `p`. `MasksCorrect` requires each mask in the list to satisfy the condition above. A table index `Some k` generates an `ActualNodeEquation`. An absent index `None` generates `ActualNodeDisequality` obligations for the actual members of the selector. Any equality that still needs a proof remains in the constraint list.

The table certificate for a policy is

$$
\begin{aligned}
\mathsf{TargetPolicyCorrect}(T,P)\iff{}&
(P.allow=None\lor\mathsf{MasksCorrect}(T,P.allow))\\
&\land\mathsf{MasksCorrect}(T,P.forbid)\\
&\land\forall(U,L)\in P.scopes,
  \mathsf{MasksCorrect}(T,U)\land\mathsf{MasksCorrect}(T,L).
\end{aligned}
$$

This certificate establishes correspondence between the masks and the finite table. The scope rule in `TargetAdmits` remains unchanged.

### 6.3 Target policies

```coq
Record TargetPolicy := {
  target_allow : option (list SelectorMask);
  target_forbid : list SelectorMask;
  target_scopes : list (list SelectorMask * list SelectorMask)
}.
```

The mathematical definition is

$$
\begin{aligned}
\mathsf{TargetAdmits}(P,p):\iff{}&
(\mathsf{allow}(P)=None\lor\mathsf{selected}(\mathsf{allow}(P),p))\\
&\land\neg\mathsf{selected}(\mathsf{forbid}(P),p)\\
&\land\forall(U,L)\in\mathsf{scopes}(P),
(\neg\mathsf{selected}(U,p)\lor\mathsf{selected}(L,p)).
\end{aligned}
$$

`None` imposes no positive restriction, while `Some []` gives an empty allowlist. Exclusions take precedence. The scope rule is `p∉U ∨ p∈L`. The implementation imposes no additional condition `L ⊆ U`.

The finite table supports three restrictions on calls.

$$
\begin{aligned}
\mathsf{DirectTargets}(S,P)&:=
\forall p,q,S(p)\land DirectCall(p,q)\Rightarrow TargetAdmits(P,q),\\
\mathsf{ReachableTargets}(S,P)&:=
\forall p,q,S(p)\land CallChain(p,q)\Rightarrow TargetAdmits(P,q),\\
\mathsf{EveryEdge}(S,R)&:=
\forall p,u,v,S(p)\land CallReach(p,u)\land DirectCall(u,v)\Rightarrow R(u,v).
\end{aligned}
$$

`DirectTargets` checks immediate edges. `ReachableTargets` checks all targets reachable by a nonempty path. `EveryEdge` applies a policy to each outgoing edge of each reachable caller. For A → C → B, a ban on B as a target from A passes the direct check and fails the reachability check. If `R` forbids only the edge A → B, `EveryEdge` can allow both A → C and C → B.

### 6.4 Finite call tables and their checks

`CallRowsCorrect T rows` uses `Forall2` to match the index list at each slot with the exact list `calls (proc_body p)`. The function `call_edgeb rows i j` tests whether row `i` contains `j`. The functions `finite_reachb` and `reach_column` compute reachability with a recursion bound given by the table size. The function `finite_closedb` checks that following another edge cannot enlarge this closure.

$$
\begin{aligned}
\mathsf{call\_reachb}(T,R,i,j)&=\text{reflexive transitive closure on the finite table},\\
\mathsf{call\_positiveb}(T,R,i,j)&:=
\exists k,\mathsf{edge}(i,k)\land\mathsf{call\_reachb}(T,R,k,j).
\end{aligned}
$$

The first relation admits the zero-step path from a node to itself. The second requires an initial edge. A recursive self-loop therefore witnesses positive reachability, while the empty path at a node with no outgoing edges does not. Given correct tables and masks, coverage of the sources, and proofs that the policy matches the specification, we have

$$
\begin{aligned}
\mathsf{holds}(\mathsf{check\_call\_direct}(...))&\iff\mathsf{DirectTargets},\\
\mathsf{holds}(\mathsf{check\_call\_reachable}(...))&\iff\mathsf{ReachableTargets}\quad(\mathsf{finite\_closedb}=true),\\
\mathsf{holds}(\mathsf{check\_call\_every\_edge}(...))&\iff\mathsf{EveryEdge}\quad(\mathsf{finite\_closedb}=true).
\end{aligned}
$$

Equivalence for direct checks requires no `finite_closedb` evidence. Positive reachability and per-edge checks require it. Per-edge equivalence also requires `policy i j = true` on the finite table to hold exactly when `R p q` holds in `Prop`. Failure to establish closure yields `Invalid InvalidClosure`, and a policy violation yields `Invalid PermissionDenied`. Both results indicate failure.

---

## 7. Resource access permissions

Call permissions and permissions to access fields or quantum resources are independent. Permission to call a procedure grants no direct access to its fields. Even if the procedure itself never reads a particular field, a callee may still read it.

### 7.1 Resources

The access kinds are

$$
K ::= Read\mid Write\mid Borrow\mid Reset\mid Gate\mid Measure\mid Allocate\mid Release.
$$

The roots and views used for access checks are

```coq
AccessRoot := AGlobal module field | AFormal nat | ALocal nat.
AccessView := ARegion root path qType | APair view view.
```

Classical resource atoms are `ACField M x`, `ACPrivate M`, and `ACModule M`. Quantum atoms take the form `AQLocation root path qType`. The checker uses `AInternal` to mark internal effects when normalizing allocation and release. It also treats all `AQLocation (ALocal n) ...` atoms as internal. Operations on local roots therefore bypass the module resource policy. Static resource checks still govern the numbering, creation, and release of local roots. An access effect has the form

$$
\mathsf{AccessEffect}=K\times\mathsf{AccessAtom},
\qquad
\mathsf{AccessSummary}=\mathsf{list}~\mathsf{AccessEffect}.
$$

The resource selectors are

```coq
ModuleResources name
PrivateResources name
CField name field
QRegion name field path
```

`ModuleResources M` selects resources under the module name `M`. It covers `ACPrivate`, `ACModule`, `ACField`, and named global quantum resources in that namespace. An individual `CField` selector cannot cover `ACPrivate`. An effect on `AInternal` or a local root `ALocal` passes through the internal case of `StaticAccessAllowed`. Positive and negative selectors constrain only resolved external resources.

The containment relation for resource selectors is

$$
\begin{aligned}
\mathsf{Contains}(ModuleResources(n),a)&\iff\mathsf{AccessNamed}(n,a),\\
\mathsf{Contains}(PrivateResources(n),ACPrivate(m))&\iff n=m,\\
\mathsf{Contains}(CField(n,x),ACField(m,y))&\iff n=m\land x=y,\\
\mathsf{Contains}(QRegion(n,x,p),AQLocation(GlobalRoot(m,y),q,T))&\iff
n=m\land x=y\land\mathsf{Prefix}(p,q).
\end{aligned}
$$

`Contains` is false for all other combinations of constructors. Overlap requires an exact match for classical resources. Quantum regions overlap when they have the same module and field and satisfy `Prefix(p,q)\lor Prefix(q,p)`. For a classical atom, `ResourceCovered(S,a)` means `\exists s\in S,Contains(s,a)`. For a `QPair`, it recursively requires coverage of every leaf region.

### 7.2 Positive and negative sets and the access decision

```coq
Record AccessPolicy := {
  access_positive : option (list ResourceSelector);
  access_negative : list ResourceSelector
}.
```

The positive and negative sets determine access as follows.

$$
\begin{aligned}
\mathsf{AccessPositive}(P,a)&:=
\begin{cases}
\mathsf{True},&P.positive=None,\\
\mathsf{ResourceCovered}(S,a),&P.positive=Some(S),
\end{cases}\\
\mathsf{AccessAdmitted}(P,a)&:=
\mathsf{AccessPositive}(P,a)\land
\forall s\in P.negative,\neg\mathsf{SelectorOverlap}(s,a).
\end{aligned}
$$

`None` imposes no positive restriction, while `Some []` gives an empty positive set. The negative set takes precedence. When a positive set is present, a classical field must be contained in a single positive selector. Several subregions of a known layout may jointly cover a quantum `QPair` region. Any overlap with a negative selector blocks access. Each `AccessKind` has its own policy, so a policy can permit reads while prohibiting writes.

Each of `selector_containsb`, `selector_overlapb`, `resource_coveredb`, and `access_admittedb` has a reflection theorem linking its Boolean result to a predicate in `Prop`. Basic coverage by a `QRegion` selector uses the module, field, and projection path. Exact summary inclusion and instantiation of `AFormal` also compare the `qType` along the path. A spurious `QPair` label therefore cannot establish a region's validity.

### 7.3 Static access analysis

The scan maintains the following state.

$$
\mathsf{AccessScope}=(owner,globals,locals,qenv,next,live).
$$

The rules for computing the reads of an expression are

$$
\begin{aligned}
\mathsf{read}(EVar(x))&=\mathsf{read\_local/global}(x),\\
\mathsf{read}(ENative(v))&=[],\\
\mathsf{read}(EApply(f,e))&=\mathsf{read}(e),\\
\mathsf{read}(EPair(e_1,e_2))&=\mathsf{read}(e_1)++\mathsf{read}(e_2).
\end{aligned}
$$

For writes to a pattern, `PIgnore` contributes no writes, `PVar x` writes to `x`, and `PPair` combines the results recursively. The function `scan_access_cmd` covers every command constructor.

- A sequence combines effects. A block releases local roots on exit.
- A declaration records reads by the initializer and the new local slot.
- An assignment records reads on the right-hand side and writes to the destination. Sampling records reads of the distribution and writes to the destination.
- A conditional combines both branches. A loop scans the syntax of its body.
- A call records reads of classical arguments, writes to the result destination, a `Borrow` effect on the quantum arguments, and the actual callee.
- A quantum declaration records `Allocate` and a `Reset` to the zero state.
- Quantum initialization, gates, and measurements each record their respective effects.
- The scan of a procedure also covers its result expression.

We define

$$
\mathsf{LocalUses}(p):=\mathsf{effects}(\mathsf{scan\_access\_proc}(p))
$$

This summary covers only the procedure's own body and result expression. It excludes the bodies of callees.

The static access judgment is

$$
\mathsf{StaticAccessAllowed}(P,E):\iff
\forall(k,a)\in E,
\mathsf{internal}(a)\lor
(\neg\mathsf{unresolved}(a)\land\mathsf{AccessAdmitted}(P_k,a)).
$$

An unresolved `AFormal` cannot be treated as an empty access. Missing arguments or a mismatch in arity yield `Invalid InvalidQuantumArguments`. A failed path projection or register resolution yields `Invalid InvalidQuantumRegister`.

### 7.4 Instantiating quantum parameters

`access_substitute args effects` applies the projection path of `AFormal i` to the actual `AccessView` at index `i`. It checks that the projected formal type agrees with the `qType` of the corresponding actual view. The function `access_argumentsb` separately checks the total argument count and disjointness across arguments. The instantiated effects are

$$
\mathsf{InstanceEffects}(\bar v,E)=
\mathsf{flat\_map}(\lambda v.\mathsf{BorrowRegions}(v),\bar v)++
\mathsf{substitute}(\bar v,E).
$$

Here `BorrowRegions` recursively decomposes an `APair` into all its leaf regions. The implementation uses `flat_map (access_quantum ABorrow) args`, recording each leaf separately. The function `access_argumentsb` checks the number of parameters, the type of each view, and `Separated` for all actual views together. The function `check_instantiated_access` adds the constraints from scanning the procedure itself and checks the access policy after instantiation.

### 7.5 LocalUses and FullUses

The full effect relation is defined inductively by finite unfolding.

$$
\frac{e\in LocalUses(p)}{FullUses(p,e)}
\quad(F\text{-Local})
$$

$$
\frac{
call\in access\_calls(\mathsf{scan\_access\_proc}(p))\quad
FullUses(\mathsf{fst}(call),e)\quad
result\in\mathsf{fst}(\mathsf{access\_substitute\_effect}(\mathsf{snd}(call),e))}
{FullUses(p,result)}
\quad(F\text{-Call}).
$$

Even on a cyclic call graph, every `FullUses` derivation has finite depth. The rules give effect facts at each finite depth without requiring the entire transitive closure of a recursive graph to be finite. We write `FullUsesCovered p S` for

$$
\forall e,FullUses(p,e)\Rightarrow e\in S.
$$

`ModuleUses M V e` selects the members of `M` in `V` and applies `FullUses` to them. `LocalModuleUses` uses each member's `LocalUses` instead. `FullUses` covers fixed calls, calls through parameters, recursion, and callbacks. Calling a procedure an oracle gives no reason to stop unfolding at that procedure.

### 7.6 Transparent summaries and abstract contracts

`AccessRow` has two forms.

```coq
TransparentAccess indices
AbstractAccess
```

For a transparent row, `check_exact_access_summary` checks the procedure scan, inclusion in the summary, and call indices. For an abstract row, the checker skips the body and requires an externally supplied contract

$$
\mathsf{FullUsesCovered}(p,S)
$$

The predicate `AbstractAccessContracts table rows` requires this hypothesis for every abstract row. It follows that

$$
\begin{aligned}
\mathsf{AbstractContracts}\land
\mathsf{holds}(\mathsf{check\_full\_uses\_root}(P,T,R,i,\bar v))
\Rightarrow{}&\exists p,S,\mathsf{root\_entry}(p,S)\\
&\land FullUsesCovered(p,S)\\
&\land InstantiatedAccessAllowed(P,p,\bar v,S),
\end{aligned}
$$

and hence

$$
\forall e,FullUses(p,e)\Rightarrow
StaticAccessAllowed(P,\mathsf{fst}(\mathsf{access\_substitute\_effect}(\bar v,e))).
$$

An empty list of checks for an abstract row leaves the contract as an explicit premise in `Prop`. The earlier `check_full_access_root` interface checks a post-fixed summary using coarse regions. The stronger `check_full_uses_root` interface uses exact effect inclusion and explicit contracts for abstract rows. The coarse check alone cannot establish the exact inclusion result for the full call closure.

---

## 8. HB module types and interfaces

### 8.1 The common core

The opening definitions of [module_types.v](module_types.v) provide a generic HB interface for well-formed modules.

```coq
HB.mixin Record IsModuleWF (M : ModuleObj) := {
  wf_module : ModuleWF M
}.

HB.structure Definition WFModule := { M of IsModuleWF M }.
```

The carrier of `WFModule` is an actual `ModuleObj` with a proof of `ModuleWF M`.

$$
\mathsf{WFModule}(M)=(M,h),\qquad h:\mathsf{ModuleWF}(M).
$$

This construction preserves the existing module syntax and keeps permissions separate from `ModuleWF`. The rest of the file illustrates concrete interfaces with `HasGet`, `Counter`, `ClientType`, and `HasSecretIsolation`.

### 8.2 The Counter interface and multiple inheritance

A single mutually recursive `CoFixpoint` defines `counter_object owner` together with `counter_init`, `counter_add`, and `counter_get`. The module has one field, `count : nat`. Each procedure explicitly records its owner as `Some (counter_object owner)`.

The fields `get`, `get_named`, `get_owned`, and `get_sig` of the example interface express the following conditions jointly.

$$
\mathsf{HasGet}(M):\iff
\exists p,\mathsf{get\_M}=p\land
\mathsf{Own}(M,p)\land name(p)=get\land
\mathsf{Signature}(p,Classical,[],[],nat).
$$

The HB record stores the actual procedure with separate proofs in the `_named`, `_owned`, and `_sig` fields. `HasInit`, `HasAdd`, and `HasPeek` provide entry points in the same way. `ResetCounter` and `AddingCounter` both inherit from `ReadCounter`. The interface `Counter` inherits from both through HB multiple inheritance.

Uniqueness of member names in a well-formed module gives

$$
\mathsf{Own}(M,p)\land\mathsf{Own}(M,q)\land
name(p)=name(q)\Rightarrow p=q.
$$

If two interface views of the same actual module export an entry with the same name, their projections must select the same procedure. HB canonical inference builds each view from registered instances and proofs without resolving names at runtime.

### 8.3 A parameterized client with a fixed external call

`Client O` is an actual module with a Rocq parameter `O` of type `Counter`. Its procedure body makes both kinds of call.

1. It calls the initialization procedure of the fixed module `BackupCounter`.
2. It calls the `init`, `add`, and `get` procedures of the parameter `O`.

Fixed and parameterized calls can coexist. Ordinary Rocq function application instantiates the module parameter, and HB records an instance for `Client MainCounter`.

The generic well-formedness proof for `Client` takes an explicit premise requiring shared schemas to agree. After instantiation, `check_module` checks the actual object again in its default context. `RestrictedClientType` extends `ClientType` with the permission evidence for this example. This illustrates how HB keeps well-formedness and permissions in separate layers.

---

<a id="a-c-b-example"></a>

## 9. A complete permission example with A → C → B

### 9.1 The program

The three modules can be defined independently, each in its own block.

```coq
CoFixpoint permission_B : ModuleObj :=
  ModuleDef "PermissionB" [declare "secret" nat] [] [permission_b]
with permission_b : Proc :=
  ProcDef Classical (Some permission_B) "b" [] [] nat CSkip (EVar "secret").

CoFixpoint permission_C : ModuleObj :=
  ModuleDef "PermissionC" [] [] [permission_c]
with permission_c : Proc :=
  ProcDef Classical (Some permission_C) "c" [] [] unit
    (CCall PIgnore permission_b [] []) eunit.

CoFixpoint permission_A : ModuleObj :=
  ModuleDef "PermissionA" [] [] [permission_a]
with permission_a : Proc :=
  ProcDef Classical (Some permission_A) "a" [] [] unit
    (CCall PIgnore permission_c [] []) eunit.
```

Procedure `B.b` returns `B.secret`. Module C calls B, and A calls C. Projections of the objects recover the member lists and procedure owners.

### 9.2 Checking call permissions

The finite table and call rows are

```coq
permission_table := [permission_a; permission_c; permission_b]
permission_rows  := [[1]; [2]; []]
```

We select A as the source and forbid all members of B as targets.

```coq
source_a := computed_selector_mask (SelectProc permission_a)
             [Some 0; None; None].
target_b := computed_selector_mask (SelectMembers permission_B)
             [None; None; Some 0].
deny_b := {| target_allow := None;
             target_forbid := [target_b];
             target_scopes := [] |}.
```

The results are

$$
\begin{aligned}
DirectTargets(\{A.a\},denyB)&=\mathsf{True},\\
ReachableTargets(\{A.a\},denyB)&=\mathsf{False},\\
\text{because }A.a\to C.c\to B.b.
\end{aligned}
$$

The computations are `permission_direct_pass` and `permission_closure_reject`. Both use `CallRestriction`, which combines certificates for the table, masks, source coverage, and policy before running the underlying direct or reachability check. The second example retains `Invalid PermissionDenied` as evidence of rejection.

### 9.3 Local and full resource permissions

Consider the following resource policy.

```coq
deny_secret_access := {| access_positive := None;
                          access_negative :=
                            [ModuleResources "PermissionB"] |}.
```

`LocalUses permission_a` scans only `A.a` itself, so it omits `B.secret`. The summary `LocalUses permission_b` includes the read in the result expression of `B.b`. Hence

```coq
check_local_access deny_secret_access permission_a = []
In (Invalid PermissionDenied)
  (check_local_access deny_secret_access permission_b)
```

In `permission_full_access_secret_reject`, the hand-written `permission_access_table` deliberately uses the same conservative summary containing `B.secret` for A and C. This causes the coarse region check `check_full_access_root` to reject the policy. The checker receives that summary as input. It does not derive it by automatically unfolding A → C → B. The later example `permission_strict_full_access` uses transparent summaries and the stricter `FullUses` interface to verify coverage of finite unfoldings explicitly. The example illustrates five distinctions.

- Call permissions determine which actual procedures may be called.
- Resource permissions determine which resources an effect may read, write, or borrow.
- Local permissions cover the current procedure only.
- Full permissions cover finite unfoldings of calls.
- The example HB interface `HasSecretIsolation` stores only a local proof for each member. Full isolation requires further evidence.

### 9.4 Regression checks for quantum permissions

The actual views must have the correct `qType`, and all argument regions must be mutually disjoint. For a root of pair type we have

$$
\mathsf{fst}(a,b)\text{ and }b\text{ are disjoint}.
$$

The two components have left and right paths in `AQLocation`. Resolution rejects `fst(pair(q,q))` because its two leaves duplicate the same region. The example `permission_quantum_parameter_aliases_actual_root` shows how a formal path is instantiated at the actual root. The example `permission_quantum_project_then_pair` illustrates the valid combination `(fst(a,b),b)`.

---

## 10. Interpreting checker results

The public front-end functions return two kinds of results.

1. `bool` or `option` supports recursive register computations, disjointness tests, and local checks.
2. `Constraints` records pending equalities, disequalities, schema checks, and reasons for failure.

A successful check means that computation produced no `Invalid` item and that `CheckReduction` and kernel-checked evidence discharged the remaining items of type `CheckItem`. This does not require decidable equality for arbitrary Rocq objects. The checker distinguishes the following outcomes.

- `Invalid UnknownExpression` indicates that type inference failed for an expression.
- `Invalid InvalidQuantumArguments` indicates a mismatch in the number or types of quantum arguments or a failure of disjointness.
- `Invalid InvalidOwnerMember` indicates a discrepancy between the owner and the module's member list.
- `Invalid InvalidClosure` means that the finite call table failed the closure stability check.
- `Invalid PermissionDenied` records an explicit policy violation.
- Undischarged items such as `ActualNodeEquation` and `ActualNodeDisequality` still require proofs about the objects. They must remain on the list until proved.

The complete list of `CheckError` constructors is

```text
UnknownExpression | UnknownTarget name | RepeatedNames
ArgumentCountMismatch | InvalidCallKind | InvalidQuantumArguments
ExpectedQuantumProcedure | InvalidQuantumRegister | InvalidIndex
InvalidClosure | InvalidOwnerMember | PermissionDenied
```

Each error appears in the `Invalid` case of `CheckItem`. `UnknownTarget` records the missing name, and the other constructors encode specific reasons for failure. For every error item, `constraint_holds` is `False`.

`check_module` and `check_proc` check actual objects in their default contexts. HB instances for `WFModule` and module types package propositions that have already been proved. Neither the checker nor a policy can grant membership, and a name alone cannot stand in for an actual object.

---

## 11. From front-end checks to semantic theorems

Keep the following principles in mind when using the front end.

- A procedure call stores the actual `Proc` object.
- Modules and procedures are Rocq objects. The owner, member, and body projections determine their dependencies.
- Parameterization uses native Rocq parameters and function application, without a separate `MFunctor` constructor.
- Module types are HB record interfaces over the existing `ModuleObj` syntax.
- Typing and well-formedness are separate from permissions. Permissions in turn distinguish call targets from resource access.
- Quantum arguments are passed by reference. All quantum arguments in a single call must be mutually disjoint.
- The semantics initializes local quantum resources to the zero state and releases them at the end of their lifetime. The front end checks their identifiers and reference conditions.
- The core uses `CIf` for branching and has no `CMatch` or `Cases` constructors.
- `Expr` has no lambda constructor. Pure functions are native Rocq functions.

Sections 2–5 of the [mathematical account](SEMANTICS.md) explain execution states, classical–quantum kernels, and event probabilities. Sections 6–8 cover private storage, permissions, and locality. For the call chain in Section 9 of this tutorial, proving that a classical field retains its value after execution requires checking the writes of indirect callees as well. The [guide to the formalization](semantics/README.md) gives the semantic premises and the corresponding Rocq proofs.

---

## 12. Source index

| Topic | Source | Entry points |
|---|---|---|
| Syntax and dependencies | [`syntax.v`](syntax.v) | `QReg`, `Expr`, `Command`, `Proc`, `ModuleObj`, `Reach` |
| Typing and well-formedness | [`typing.v`](typing.v) | `ExprTyped`, `LocalCmdTyped`, `ProcTyped`, `ModuleWF`, `check_module` |
| Call permissions | [`permission.v`](permission.v) | `Permission`, `TargetPolicy`, `DirectTargets`, `ReachableTargets`, `EveryEdge` |
| Access permissions | [`permission.v`](permission.v) | `AccessPolicy`, `LocalUses`, `FullUses`, `check_full_uses_root` |
| Module types | [`module_types.v`](module_types.v) | `IsModuleWF`, `WFModule`, `Counter`, `ClientType` |
| Operational and denotational semantics | [Mathematical account](SEMANTICS.md) | States, execution paths, classical–quantum kernels, recursion, and locality |
| Semantic proofs | [Guide to the formalization](semantics/README.md) | Five semantic units and the corresponding theorems |
| Compilation and kernel checks | [Project guide](README.md) | Environment and build instructions |

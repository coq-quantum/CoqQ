# Semantics of Quantum Programs with Recursive Procedures and Modules

**Abstract.** We study programs with classical control, quantum registers, recursive procedures, and shared module state. We represent the probability of a computation and its output state together by a partial density operator. We define the operational semantics by finite derivations and the denotational semantics by families of completely positive maps. Finite iterations of the loop body determine the denotation of a loop. The denotations of recursive procedures form the least solution of a system of simultaneous equations for all procedures. We prove that, for each input and output, the sum of the branch maps over all normally terminating computations equals the corresponding component of the program denotation. We then give a semantics for call and resource permissions, prove preservation of classical variables and locality of quantum subsystems, and examine how a module's private state affects external observations.

**Keywords**  Quantum program semantics, recursive procedures, least fixed point, access permissions, locality

## 1 Programs and Modules

Let $p$ be a Boolean-valued procedure in module $M$. Once the body of $p$ and the procedures it calls are fixed, the input $(x,\rho)$ and the actual arguments completely determine the probability that $p$ returns true. Given only an interface to $M$, we can also ask whether a program using this interface can distinguish two private states of $M$. We may fix an implementation to determine the behavior of a single procedure, whereas proving that two states are indistinguishable through an interface requires considering every implementation the interface permits.

We follow the convention in quantum program semantics of representing computation branches by partial density operators [1–3]. A procedure may call itself recursively, and a caller may pass different subsystems of the same register to a callee. The semantics must therefore track both the current variable bindings and the correlations among quantum systems. We first present the language and its state space, then prove the equivalence of the two semantics (Theorem 6), and finally discuss the distinguishability of module states (Theorems 8–14). Section 9 gives the proofs.

### 1.1 Syntax

We use $A,B$ for classical types and $t,u$ for quantum types. Any native Rocq type may serve as a classical type. We write $t$ for a quantum type and $H_t$ for its state space, with $H_{t\times u}=H_t\otimes H_u$. Every quantum system considered here has a finite-dimensional state space. Variable, procedure, and module names are strings.

**Definition 1 (Programs).** Let $a$ be a variable name, $v$ a classical value, and $f$ a native pure function. The following grammar defines expressions $e$, assignment patterns $d$, and registers $r$.
$$
\begin{aligned}
 e &::= a \mid \underline v \mid f(e) \mid (e_1,e_2),\\
 d &::= \_ \mid a \mid (d_1,d_2),\\
 r &::= a \mid (r_1,r_2) \mid \mathsf{fst}(r) \mid \mathsf{snd}(r).
\end{aligned}
$$
Let $p$ range over procedures. Commands have the syntax
$$
\begin{aligned}
 c ::= {}&\mathsf{skip}\mid\mathsf{abort}\mid c_1;c_2\mid\mathsf{block}\ c\\
     \mid{}&\mathsf{var}\ a:A\ [:=e]\mid d:=e\mid d\overset{\$}{\gets}e\\
     \mid{}&\mathsf{if}\ e\ \mathsf{then}\ c_1\ \mathsf{else}\ c_0\ \mathsf{fi}\\
     \mid{}&\mathsf{while}\ e\ \mathsf{do}\ c\ \mathsf{od}
             \mid d\gets p(\vec e\,;\vec r)\\
     \mid{}&\mathsf{qvar}\ a:t\mid \mathsf{init}\ r\ e
             \mid \mathsf{apply}\ e[r]\mid d\gets\mathsf{meas}\ e[r].
\end{aligned}
$$
The brackets in $[:=e]$ indicate an optional initializer. We omit type parameters in pair patterns, sampling, and measurement when they are unambiguous. Guards of conditionals and loops are classical Boolean expressions. A quantum measurement outcome may be assigned to a classical variable for use in subsequent guards.

A procedure $p$ and a module $M$ have the respective forms
$$
 p=(k_p,o_p,f_p,D_p,Q_p,A_p,c_p,e_p),\qquad
 M=(m,G_M,R_M,\operatorname{members}(M)).
$$
Here $k_p$ is the procedure kind (classical or quantum), $o_p$ is the owning module, if any, $f_p$ is the procedure name, $D_p,Q_p$ are the two lists of formal parameter declarations, and $A_p$ is the return type. After executing the body $c_p$, the procedure evaluates the return expression $e_p$. A module $M$ consists of a declaration name $m$, classical and quantum field declarations $G_M,R_M$, and a member list. For a procedure without an owning module, we take both lists of field declarations to be empty.

Each command is a finite tree, and $p$ in a call node is the actual procedure. Procedures and modules may refer to one another, so we interpret them as mutually coinductive objects. We write $\mathsf{Own}(M,p)$ when $p\in\operatorname{members}(M)$ and $o_p=M$. The signature of a procedure consists of its kind, the two lists of formal parameter types, and its return type. A module type specifies members, signatures, and constraints on an actual module. Once the module parameters have been instantiated, the same call rule applies to procedures supplied by parameters and to fixed procedures.

**Definition 2 (Dependencies and calls).** We define a dependency relation on the union of the sets of procedures and modules. A module depends on its members. A procedure depends on its owning module and on the procedures called directly in its body. Write $\mathsf{Reach}$ for the reflexive transitive closure of this relation. We also consider the direct call relation separately. We write $p\to q$ if $c_p$ contains a call with target $q$. Its transitive closure and reflexive transitive closure are denoted by $\to^+$ and $\to^*$, respectively.

For example, $\mathsf{Own}(M,p)$ gives two mutually dependent objects, yet $p\to^+p$ need not hold. Conversely, even if $p\to p$, some inputs may cause $p$ to return before its first recursive call.

### 1.2 Well-Typedness

**Definition 3 (Well-typed programs).** Let $\Gamma=(k,o,D,Q)$ be a typing environment, where $D,Q$ are the currently visible classical and quantum local declarations, including formal parameters. Classical and quantum variables are looked up in $D\mathbin{+\!+}G_o$ and $Q\mathbin{+\!+}R_o$, respectively, where $+\!+$ denotes list concatenation. All names across the two lists are distinct. Write $\Gamma[c]$ for the exit environment of command $c$. Classical and quantum declarations prepend an entry to the respective list in $D,Q$. For sequential composition, $\Gamma[c_1;c_2]=(\Gamma[c_1])[c_2]$. In all other cases, $\Gamma[c]=\Gamma$.

We consider only programs that satisfy the following conditions.

(i) In each module reachable by the dependency relation, the classical and quantum fields have pairwise distinct names across both lists, the member names are pairwise distinct, and each member belongs to that module. Every procedure with an owner appears in its owner's member list. Modules with the same declaration name have identical lists of classical field declarations and identical lists of quantum field declarations.

(ii) For each procedure $p$ reachable by the dependency relation, let $\Gamma_p=(k_p,o_p,D_p,Q_p)$. We require $c_p$ to be well-typed under $\Gamma_p$ and require $\Gamma_p[c_p]\vdash e_p:A_p$. Classical procedures have no quantum formal parameters and may call only classical procedures. Quantum procedures may call procedures of either kind. Quantum declarations, initializations, unitary transformations, and measurements occur only in quantum procedures. In each of the two argument lists, actual and formal parameter types agree pointwise. The receiving pattern has the corresponding type and contains no repeated target variable.

(iii) A standalone command is well-typed under the given $\Gamma$, and the procedures it calls satisfy the preceding conditions. When we consider several programs together, condition (i) holds over the union of their dependency closures.

**Remark 1.** Procedure identity and storage location are distinct. Two instances of a module may have the same declaration name $m$. They then share the fields and private space of $m$, although their member procedures may differ. Well-typedness guarantees neither that every variable has been assigned a value before it is read nor that quantum arguments are disjoint at run time. Section 3 treats cases in which the corresponding operations are undefined.

## 2 Classical–Quantum States and Memory

In this section, when $A,B$ denote modules, they also stand for their declaration names. Consider the following call in module $A$.
$$
 z\gets B.p(k\,;\mathsf{fst}(q)).
$$
Let $k$ be a natural-number variable and $q$ a register consisting of two qubits. Procedure $p$ receives the value of $k$ and a reference to the first qubit of $q$. During the call, the local variables of $A$ are temporarily out of scope, yet the two qubits of $q$ may remain entangled. To determine the effect of the command, we need the value of $k$, the subsystem to which $\mathsf{fst}(q)$ refers, and the joint state of that subsystem and the rest of the system. On return we must also determine which variables to restore and which changes to retain. These requirements guide our definition of memory. Section 2.9 works through one execution of the command.

### 2.1 State Space

Let $H$ be a finite-dimensional Hilbert space. Write $\mathcal L(H)$ for the set of all linear operators on $H$, $I_H$ for the identity operator, and $\operatorname{tr}$ for the trace. Put
$$
 \mathcal D_{\leq}(H)=
 \{\rho\in\mathcal L(H):\rho\geq0,\ \operatorname{tr}\rho\leq1\}.
$$
Here $\rho\geq0$ means that $\rho$ is positive semidefinite. We call the elements of $\mathcal D_{\leq}(H)$ partial density operators. If a branch occurs with probability $\lambda$ and produces the normalized state $\widehat\rho$, we represent the branch by $\rho=\lambda\widehat\rho$. Then $\operatorname{tr}\rho=\lambda$. Whenever $\lambda>0$, the conditional state is $\rho/\lambda$. The zero operator represents a branch of zero mass, for which no conditional state need be chosen. A single linear rule thus applies to all branches.

Consider first the simplest case. The program has just one classical variable $z:\mathbb B$ and one qubit $q$, where $\mathbb B=\{0,1\}$. For now, assume that $z$ has been assigned a value. The declaration $z:\mathbb B$ specifies which values $z$ may take. The assignments $z\mapsto0$ and $z\mapsto1$ give two distinct classical states. If we measure $q$ and store the outcome in $z$, we read one of these values in a single run. To describe all possible outcomes of this measurement, we must also give the probability of each value and the state of $q$ conditional on that outcome.

**Definition 4 (Classical store, register interpretation, and quantum state).** At a fixed program point, let $\Gamma=(k,o,D,Q)$ be the typing environment. The declarations $D,Q$ and the field declarations of the owning module determine which variables are available and their types. We specify separately the values assigned to program variables, the meta-level information needed to interpret quantum variables, and the state of the quantum systems.

(i) **Classical store.** Write
$$
 \gamma=(g,\ell)\in\Sigma_\Gamma .
$$
Here $g$ assigns values to global classical fields, and $\ell$ assigns values to the classical formal parameters and local classical variables of the current invocation. The set $\Sigma_\Gamma$ comprises all such assignments compatible with the declarations, as detailed in Section 2.2. For instance, $(z:\mathbb B)\in D$ is a declaration, whereas $\ell(z)=0$ is a particular assignment. Evaluating the expression $z$ requires only the scope determined by the declarations and $\gamma$. We reserve the term “classical store” for this assignment of values to program variables.

(ii) **Register interpretation at the meta-level.** Let $q$ be a quantum variable. The typing judgment assigns $q$ the type $t$. To interpret a gate applied to $q$, we must also specify the tensor factors of the joint space on which the gate acts. To this end, we introduce the interpretation environment
$$
 \mathfrak m=(\eta,L,j,h),\qquad H_{\mathfrak m}=H_h\otimes H_L .
$$
The map $\eta$ interprets quantum variable names as references to subsystems. The layout $L$ specifies the allocated quantum systems, their types, and their tensor order. The counter $j$ supplies a fresh name for the next local allocation. The sequence $h$ records the owners and lengths of the private quantum blocks. Sections 2.3 and 2.4 give the compatibility conditions on these components. The language provides no command that reads or assigns a value to $\eta,L,j,h$.

Both $\Gamma$ and $\mathfrak m$ contribute to the interpretation of a program, but they supply different information. The declarations and program point determine the former. The latter also depends on the actual bindings at entry and on the current scope. Given a call site and the caller's interpretation environment, we can compute the callee's formal register bindings from the syntax of the actual arguments. This computation reads neither classical variable values nor the quantum state.

(iii) **Branch state.** Let $b$ denote the private classical blocks of the modules. Their owners and lengths describe the organization of the blocks, and the bits they contain are private data. These bits are separate from the assignment to named program variables. For fixed typing and interpretation environments, a single branch takes the form
$$
 \Gamma\,;\mathfrak m\ \vdash\ (\gamma,b,\rho),
 \qquad \gamma\in\Sigma_\Gamma,\quad
 \rho\in\mathcal D_{\leq}(H_{\mathfrak m}) .
$$
Here $\vdash$ indicates only that the data on the right are interpreted in the environments on the left. The operator $\rho$ is the joint partial density operator of all quantum systems. The map $\eta$ determines how to interpret a quantum variable in this joint state. No separate density operator is stored for the variable.

**A common index.** The operational rules must specify changes to both variable assignments and the interpretation environment. For example, a classical assignment changes $\gamma$, and binding a quantum formal parameter changes $\eta$. To shorten subsequent formulas, write
$$
 x=(\mathfrak m\,;\gamma,b),\qquad H_x=H_{\mathfrak m},\qquad
 X_\Gamma=\{(\mathfrak m\,;\gamma,b)\mid
      \mathfrak m,\gamma,b\ \text{satisfy the compatibility conditions above}\}.
$$
We call $x$ a **configuration index**. In the notation $(x,\rho)$, the meta-level environment, the program's classical store, and the private data remain distinct as above. Subscripts select components, as in $\gamma_x=(g_x,\ell_x)$ and $\mathfrak m_x=(\eta_x,L_x,j_x,h_x)$. Equality of the classical stores in two computations requires only $\gamma_x=\gamma_y$. Equality $x=y$ additionally requires equality of the interpretation environments and of the private classical blocks.

The set of all individual branches can be written as
$$
 \mathsf{Branch}_\Gamma
    =\{(x,\rho)\mid x\in X_\Gamma,\ \rho\in\mathcal D_{\leq}(H_x)\}
    =\bigcup_{x\in X_\Gamma}\bigl(\{x\}\times\mathcal D_{\leq}(H_x)\bigr).
$$
The sets corresponding to distinct $x$ are disjoint because the first components of the ordered pairs differ. This disjoint union accommodates different quantum spaces. If $L$ contains just one qubit and the private space is empty, $\rho$ is a $2\times2$ matrix. Adding one private qubit changes $h$, and $\rho$ becomes a $4\times4$ matrix, while $\gamma$ remains unchanged.

In the example at the beginning of this subsection, let $z$ be a local variable and $q$ the only qubit. Fix $\mathfrak m,b,g$ and put $\ell_i=\{z\mapsto i\}$. Restricting attention to states in which $z$ has been assigned a value gives two classical stores and two corresponding configuration indices.
$$
 \gamma_i=(g,\ell_i),\qquad x_i=(\mathfrak m\,;\gamma_i,b),\quad i=0,1 .
$$
Both stores use the same quantum space. With $D_q=\mathcal D_{\leq}(\mathbb C^2)$, the set of branch states is
$$
 (\{x_0\}\times D_q)\ \cup\ (\{x_1\}\times D_q).
$$
Choosing one element selects a classical value and a corresponding quantum state. To describe both outcomes together, we need the following definition.

(iv) **Classical–quantum state.** First fix $\mathfrak m$ and $b$. Collecting the quantum outputs of the branches by classical store gives
$$
 \Delta_{\mathfrak m,b}:\Sigma_\Gamma\longrightarrow
          \mathcal D_{\leq}(H_{\mathfrak m}),\qquad
 \gamma\longmapsto\Delta_{\mathfrak m,b}(\gamma).
$$
To accommodate different interpretation environments or private classical blocks, take a family of these functions indexed by $(\mathfrak m,b)$. Write
$$
 \Delta(x)=\Delta_{\mathfrak m,b}(\gamma)
 \quad\text{when }x=(\mathfrak m\,;\gamma,b).
$$

We require the support $\operatorname{supp}\Delta=\{x\mid\Delta(x)\ne0_{H_x}\}$ to be at most countable and impose the bound
$$
 \operatorname{tr}\Delta
  :=\sum_{x\in\operatorname{supp}\Delta}\operatorname{tr}\Delta(x)\leq1.
$$
Write $\mathsf{CQ}_\Gamma$ for the set of all such families. For a normalized input, the probability that the computation reaches this point with configuration index $x$ is $p_x=\operatorname{tr}\Delta(x)$. If $p_x>0$, the corresponding conditional quantum state is $\Delta(x)/p_x$. When we count only normally terminating outputs, $\operatorname{tr}\Delta$ is the total probability of return.

**From branches to a CQ state.** Let the mutually exclusive branches $\nu$ have outcomes $(x_\nu,\rho_\nu)$, where each $\rho_\nu$ already incorporates the probability weight of its branch. For each $x$ define
$$
 \Delta(x)=\sum_{\nu:\,x_\nu=x}\rho_\nu .
$$
All operators in the sum act on the same space $H_x$. If no branch reaches $x$, the right-hand side is the zero operator $0_{H_x}$ on that space. In particular, a single branch gives
$$
 \iota(x,\rho)(y)=
 \begin{cases}
   \rho & y=x,\\
   0_{H_y} & y\ne x .
 \end{cases}
$$
When $\operatorname{tr}\rho>0$, the support is exactly $\{x\}$. All pairs $(x,0_{H_x})$ give the same zero CQ state. Thus the operational semantics can distinguish paths of zero mass, whereas the aggregated CQ state retains no record of them.

**A measurement example.** Use the indices $x_0,x_1$ from (iii). Prepare $q$ in the state $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$, measure it in the computational basis, and write the outcome to $z$. The two branch states are
$$
 (x_0,\tfrac12|0\rangle\langle0|),\qquad
 (x_1,\tfrac12|1\rangle\langle1|).
$$
Together they give **one** CQ state with
$$
 \Delta(x_0)=\tfrac12|0\rangle\langle0|,\qquad
 \Delta(x_1)=\tfrac12|1\rangle\langle1|,
$$
and all other components zero. If we then unconditionally set $z$ to 0, the two branches have the same configuration index $x_0$. We obtain
$$
 \Delta'(x_0)=\tfrac12|0\rangle\langle0|+
               \tfrac12|1\rangle\langle1|=I_2/2,\qquad
 \Delta'(x_1)=0 .
$$
Before and after overwriting $z$, the reduced state of $q$ alone is $I_2/2$. Only before overwriting $z$ can we determine the outcome of that measurement by reading $z$.

**Relation to earlier definitions.** Feng and Ying [4, Definition 3.1] fix a set $V$ of quantum variables and use $\Sigma$ for the set of well-typed assignments to classical variables and $\Delta(\sigma)$ for the partial density operator associated with the assignment $\sigma\in\Sigma$. Their $\sigma$ corresponds here to the program assignment $\gamma$. For fixed $\mathfrak m,b$, the function $\Delta_{\mathfrak m,b}$ has precisely this form. Including different interpretation environments in the common index $x$ lets us express the semantics of procedure calls and local allocation. The program itself cannot read the interpretation environment.

In what follows, $\epsilon$ denotes the empty path and $[]$ the empty sequence. We write $a::l$ for the result of prepending $a$ to the sequence $l$ and $|l|$ for its length. The update $f[a\mapsto v]$ changes only the value of $f$ at $a$ to $v$, and $f|_S$ denotes the restriction of $f$ to $S$.

### 2.2 Global Fields and Local Assignments

**Declarations and addresses.** Let $\mathcal N$ be the set of names and let $m,a,q\in\mathcal N$. If the declaration name of module $M$ is $m$ and $(a:A)\in G_M$, then $(m,a)$ is a classical field address, and we set $\Sigma_{\rm c}(m,a)=A$. Similarly, if $(q:t)\in R_M$, set $\Sigma_{\rm q}(m,q)=t$. These two partial functions derived from the declarations are fixed for the program under consideration. The compatibility condition on shared names in Definition 3 gives each address a unique type. Write $K_{\rm c},K_{\rm q}$ for their respective domains.

Including the module's declaration name in an address serves two purposes. Modules $A,B$ with distinct declaration names may each declare a field $n$. In this case $(A,n)$ and $(B,n)$ refer to distinct locations. If two instances of a parameterized module retain the same declaration name $m$, both access $n$ at the same location $(m,n)$. The actual procedure in the command still determines the call target. The address $(m,n)$ alone cannot identify the callee.

**Global assignment $g$.** For a classical type $A$, write $A_\bot=A\sqcup\{\bot_v\}$, where $\bot_v$ is a distinguished marker for an unassigned value. Given the declarations, $g$ has type
$$
 g\in\prod_{\alpha\in K_{\rm c}}\Sigma_{\rm c}(\alpha)_\bot .
$$
The product specifies an assignment at each address. If $\Sigma_{\rm c}(A,n)=\mathbb N$, then $g(A,n)$ can be any natural number or $\bot_v$. In a tabular representation of an assignment, each declared field absent from the table has value $\bot_v$. A compatible store may also contain fields outside the program. Addresses unused by the current program pass through unchanged. A declaration determines whether an address is available, and an assignment determines the value it currently holds.

**Local assignment $\ell$.** Let $D=[a_1:A_1,\ldots,a_d:A_d]$. Write $\operatorname{names}(D)=\{a_1,\ldots,a_d\}$ and record the type lookup as $D(a_i)=A_i$. Then
$$
 \operatorname{dom}\ell=\operatorname{names}(D),\qquad
 \ell\in\prod_{a\in\operatorname{names}(D)}D(a)_\bot .
$$
The assignment $\ell$ covers the classical formal parameters of the current invocation and the local declarations already in scope. Each procedure entry creates a fresh $\ell$. In a recursive call $p(k-1)$, for instance, both invocations may use the name $k$. The current frame and the outer frame on the call stack hold the two bindings separately. An address consisting solely of the procedure and variable names could not retain both bindings at once.

For a local name $a$, three cases arise. If $a\notin\operatorname{dom}\ell$, we look up the corresponding field in the current module. If $\ell(a)=\bot_v$, the local declaration exists and a read fails, but a write can assign a value. If $\ell(a)=v\in D(a)$, a read yields $v$. For example, at type $\mathsf{option}(\mathbb N)$, the assigned value $\mathsf{None}$ is distinct from the unassigned marker $\bot_v$. A procedure can return the former.

We write $\mathsf{loc}(a)$ and $\mathsf{glob}(m,a)$ for the two kinds of addresses. For any such address $\alpha$, the notation $\gamma(\alpha)$ denotes the corresponding store entry, and $\gamma[\alpha\mapsto v]$ updates only that entry. A classical assignment leaves $\mathfrak m$, $b$, and $\rho$ unchanged.

### 2.3 Quantum Roots, Layouts, and References

**Why introduce roots?** Suppose module $M$ declares two quantum fields of the same type, $q,q':t\times t$. Both $\mathsf{fst}(q)$ and $\mathsf{fst}(q')$ have type $t$ and projection path 0. Yet the program must act on distinct subsystems. Conversely, if a formal parameter $v$ is bound to $\mathsf{fst}(q)$, the two distinct expressions $v$ and $\mathsf{fst}(q)$ refer to the same subsystem in their respective environments.

The front end uses [`Root`](typing.v#L46) to identify **the entire quantum system obtained in a single allocation**. Represent its product type as a tree. The root of this tree is what we call the root of the system. The subtree reached by following path $w$ from the root represents the corresponding subsystem. For $r=\mathsf G(M,q)$ and $r'=\mathsf G(M,q')$, we obtain
$$
 \begin{array}{c|c|c}
 \text{Register}&\text{Region}&\text{Type}\\ \hline
 q &(r,\epsilon)&t\times t\\
 \mathsf{fst}(q)&(r,0)&t\\
 \mathsf{snd}(q)&(r,1)&t\\
 \mathsf{fst}(q')&(r',0)&t
 \end{array}
$$
Here $\epsilon$ denotes the empty path. The table involves only two global allocations. Projection allocates no new system. A root identifies an allocation at the meta-level. It occupies no additional tensor factor and has no value that the program can read.

In this representation, the root identifies the allocation, the path selects a part of it, and the layout locates it in the current tensor product. On the same root, the empty path overlaps the left path, whereas the left and right paths are disjoint. Left paths on distinct roots are also disjoint. Calls, gates, and measurements all use this criterion for region disjointness.

**Roots and layout $L$.** Formally, the set of roots is
$$
 \mathsf{Root}=
   \{\mathsf G(m,q):(m,q)\in K_{\rm q}\}
    \ \sqcup\ \{\mathsf L(i):i\in\mathbb N\}.
$$
Here $\mathsf G(m,q)$ is the global root of quantum field $q$, and $\mathsf L(i)$ is the local root with identifier $i$. The two constructors carry distinct tags. Upright $\mathsf L(i)$ denotes a root, and italic $L$ denotes the entire layout. Write
$$
 L=[(r_1,t_1),\ldots,(r_n,t_n)],\qquad
 \operatorname{roots}(L)=\{r_1,\ldots,r_n\},\qquad
 L(r_i)=t_i .
$$
The roots $r_i$ are pairwise distinct. The type $L(r)$ is defined only when $r\in\operatorname{roots}(L)$. If $r_i=\mathsf G(m,q)$, then $t_i=\Sigma_{\rm q}(m,q)$. The space determined by $L$ is
$$
 H_L=H_{t_1}\otimes\cdots\otimes H_{t_n},\qquad H_{[]}=\mathbb C .
$$
If $t_i=u\times v$, entry $i$ contributes the two factors $H_u\otimes H_v$ while occupying a single root entry. Their order fixes how the matrix representation of an operator corresponds to the factors. Prepending an entry to the layout increases the sequence index of each existing root by 1 while leaving the roots themselves and all references to them unchanged.

For a given entry point, we require $L$ to contain the quantum fields of the current owning module and of the owners of all procedures reachable by calls, with types matching the declarations. This is the condition expressed by [`globals_live`](semantics/Execution.v#L2576). The layout may contain roots that the current procedure cannot name, in particular local roots allocated by invocations that have yet to return. Each concrete layout is finite. Cycles in the call graph do not increase the number of required global roots. An entry point requiring infinitely many distinct global roots admits no input with a compatible finite layout.

**Fresh identifier $j$.** For every local root we require
$$
 j\in\mathbb N,\qquad
 \mathsf L(i)\in\operatorname{roots}(L)\ \Longrightarrow\ i<j .
$$
A local quantum declaration uses $\mathsf L(j)$ and advances the counter to $j+1$. Releasing the variable leaves the counter unchanged. Thus two executions of the same declaration can yield distinct roots, and identically named local quantum variables in recursive invocations have their own storage locations. The counter $j$ need not equal the number of live local roots. For example, starting from an empty layout, allocating a local root and then releasing it leaves the layout empty again, but $j$ has advanced from 0 to 1. Recording $j$ lets the current interpretation environment determine the next allocation without consulting the allocation history.

**Register environment $\eta$.** Let $\mathsf{View}_L(t)$ be the set of views over layout $L$ of type $t$. A view selects a subsystem by a root and a path in its product type, or pairs two views in a specified order. Definition 7 gives the recursive definition. Combine $Q$ with the current module's $R_o$ to obtain $Q^+=Q\mathbin{+\!+}R_o$. We require
$$
 \operatorname{dom}\eta=\operatorname{names}(Q^+),\qquad
 \eta(a)\in\mathsf{View}_L(Q^+(a)).
$$
**Types and references.** Write $Q^+\vdash u:t$ to assert that register expression $u$ has type $t$, and let $V_\eta(u)$ be its view under $\eta$. The former determines the types of operations available, and the latter determines where they act. For instance, suppose procedure $p$ has a single quantum formal parameter $v:t$, where $t$ is the type of one qubit. Compare the calls
$$
 p(\,;\mathsf{fst}(q))\qquad\text{and}\qquad p(\,;\mathsf{snd}(q)).
$$
Inside $p$, both calls give $Q^+(v)=t$, with respective bindings
$$
 \eta_0(v)=(r,0),\qquad \eta_1(v)=(r,1).
$$
Even for identical classical stores and quantum inputs, the same command in $p$, namely $\mathsf{apply}\ X[v]$, acts on $q$ as $X\otimes I$ and $I\otimes X$, respectively. For input $|00\rangle$, the two outputs are $|10\rangle$ and $|01\rangle$. The formal parameter type alone therefore cannot select the operator. The program needs no classical variable to record which qubit was selected.

Given the caller's $\eta$, actual arguments $u_1,\ldots,u_n$, and corresponding formal parameters $v_1,\ldots,v_n$, we enter the callee with
$$
 \eta_p(v_i)=V_\eta(u_i),\qquad
 \eta_p(a)=(\mathsf G(m_p,a),\epsilon)
       \quad\bigl(a\in\operatorname{names}(R_{o_p})\bigr),
$$
where $m_p$ is the declaration name of the callee's owning module. The second clause contributes no bindings if there is no owner. The disjointness condition on actual arguments applies to the combined list of regions of $V_\eta(u_1),\ldots,V_\eta(u_n)$. It does not require the formal parameters to be disjoint from every field of the callee's module. The call creates no new quantum root. If the caller's bindings are known, this substitution can take place before execution. We can also interpret a recursive procedure parametrically in arbitrary well-typed bindings without enumerating all calls in advance.

**Information required by the representation.** If quantum variables were permanently assigned to distinct tensor factors, variable names alone could label the factors. In this language we could instead substitute actual argument views directly for formal parameters or interpret each live register as an ordered sequence of factors. These representations can dispense with an explicit $\eta$ table or a root data type. They must still retain enough information to identify references to the same subsystem and determine the selection order and overlaps. In particular, two executions of the same local declaration in recursive calls may create systems that coexist, while an argument passed to the next level still refers to an existing system. Roots and paths give a uniform treatment of both cases during allocation, borrowing, projection, and release.

### 2.4 Private Module Memory and the Joint Quantum State

**Classical blocks $b$ and quantum block descriptors $h$.** A module may have private memory absent from all field declarations. Even when $G_M=R_M=[]$, module $M$ has its own private memory, whose current capacity may be zero. For each state take two finite sequences
$$
 b=[(m_i,\beta_i)]_{i=1}^{s},\quad \beta_i\in\{0,1\}^*,\qquad
 h=[(n_i,k_i)]_{i=1}^{d},\quad k_i\in\mathbb N .
$$
Here $m_i,n_i$ are module declaration names. Each entry of $b$ contains a complete classical bit string of length $|\beta_i|$. Each entry of $h$ specifies only the module that owns a quantum block and the number of qubits it contains. The joint operator below describes the quantum contents. The two sequences may differ in length, and the blocks need not correspond one to one.

For each declaration name $m$, select the entries of $b$ with $m_i=m$ and concatenate their bit strings in their original order to obtain the module's private classical contents. Its classical and quantum capacities are, respectively,
$$
 N_{\rm c}(m,b)=\sum_{i:m_i=m}|\beta_i|,\qquad
 N_{\rm q}(m,h)=\sum_{i:n_i=m}k_i .
$$
For example, if $b=[(A,10),(B,1),(A,011)]$, the private classical contents of $A$ are $10011$. If $h=[(A,1),(B,2),(A,1)]$, the two private qubits of $A$ are the first and fourth qubits of the private part, with the two qubits of $B$ in between. A label may therefore occur more than once. The declaration name determines ownership, and the position in the sequence distinguishes blocks with the same name.

A program in the owning module can access a named field by name even if an interface omits it. Private blocks have no variable names to which expressions or registers can refer. For a fixed procedure, the semantics preserves these blocks, and the program cannot address them directly. When considering what further services a module might provide, we must retain the information those services may use. Section 6 characterizes both classes of observations on the same state space.

**Joint state $\rho$.** Let $\mathcal B=\mathbb C^2$ be the state space of a single qubit. Following the orders in $h$ and $L$, define
$$
 H_h=\bigotimes_{i=1}^{d}\mathcal B^{\otimes k_i},
 \qquad
 H_x=\left(\bigotimes_{i=1}^{d}\mathcal B^{\otimes k_i}\right)
          \otimes\left(\bigotimes_{a=1}^{n} H_{t_a}\right).
$$
We take $\mathcal B^{\otimes0}=\mathbb C$. Thus $\rho$ is a positive semidefinite matrix of order
$2^{\sum_i k_i}\prod_{a=1}^{n}\dim H_{t_a}$
with trace at most 1. Neither the classical bit strings $\beta_i$ nor the references $\eta(a)$ increase the dimension of the quantum space.

Suppose $H_x=H_S\otimes H_T$, reordering the tensor factors first if necessary. To observe only $S$, we use the reduced state
$$
 \rho_S=\operatorname{Tr}_{H_T}\rho
      =\sum_i (I_S\otimes\langle i|)\rho(I_S\otimes |i\rangle),
$$
where $\{|i\rangle\}_i$ is any orthonormal basis of $H_T$. The symbol $\operatorname{Tr}_{H_T}$ denotes the partial trace over $T$, and $\operatorname{tr}$ the trace over the entire system. When a quantum system temporarily has no visible name, we retain its joint state with the other systems. We take the corresponding partial trace only upon release of that system or when considering exclusively observations of the other systems.

Why does it not suffice to store a separate density operator for each root? Suppose two qubits occupy distinct roots and consider
$$
 |\Phi^\pm\rangle=\frac{|00\rangle\pm|11\rangle}{\sqrt2}.
$$
In both cases, each root has reduced state $I_2/2$. Pair the two roots, apply a controlled-NOT with the first qubit as control and the second as target, then apply a Hadamard gate to the first qubit and measure it in the computational basis. The two inputs give outcomes 0 and 1, respectively, each with probability 1. Retaining only the individual reduced states would identify these two inputs. Section 9.1 gives the calculation.

To retain an external reference system $R$, use $R\otimes H_x$ in place of $H_x$ and extend each quantum operation $T$ to $\mathsf{id}_R\otimes T$, where $\mathsf{id}_R$ is the identity map on $\mathcal L(R)$. The space $R$ may be any finite-dimensional space, and its initial state need not be independent of the program's memory.

**Information needed for summation.** Two branches with the same exit typing environment and classical assignment may still differ at the meta-level. For example, one arm of a conditional may declare and release a quantum variable within a block while the other executes only $\mathsf{skip}$. Both arms restore the original references and layout on exit, but the first increments $j$ by 1. Even if a subsequent assignment overwrites the guard variable and makes the two classical assignments equal, the values of $j$ may still differ. We retain this distinction in computations along individual paths and sum only over branches with the same $x$ as in Definition 4(iv). A difference in $j$ alone is unobservable as a program result.

### 2.5 Initial States, Extension, and Hiding

**Definition 5 (Setting up memory).** We distinguish two kinds of initial state.

(i) **Supplied input state.** If the input already contains memory satisfying the preceding conditions and its joint state, execution starts directly from this state. In particular, given a state $\rho_L$ on the named and local systems, we can take $b=h=[]$ to obtain an input with empty private space. The isomorphism $\mathbb C\otimes H_L\simeq H_L$ ensures that this operation preserves $\rho_L$ and all its entanglement.

(ii) **Standard initial state from a table of initial values.** Suppose we are given a finite table $\mathit{cells}=[(\alpha_i,v_i)]_i$ and an installation list $D_0=[(r_1,t_1),\ldots,(r_n,t_n)]$ of global quantum roots. Look up each address in $\mathit{cells}$ in order, taking the first value found as its initial value and $\bot_v$ if it is absent. Denote the resulting assignment by $g_0$. Each classical value in the table is interpreted at its declared type. Finiteness bounds only the number of supplied addresses and leaves the domains of classical types unrestricted.

Start with the empty layout and the scalar state 1 on a one-dimensional space. In the order specified by $D_0$, prepend each new root and its default zero state to the existing sequence. Installation fails on a local or repeated root. With $\delta_t=|0_t\rangle\langle0_t|$, a successful installation yields
$$
 \begin{aligned}
 L_0&=[(r_n,t_n),\ldots,(r_1,t_1)],\\
 x_0&=((\varnothing,L_0,0,[])\,;(g_0,\varnothing),[]),\\
 \rho_0&=\delta_{t_n}\otimes\cdots\otimes\delta_{t_1}.
 \end{aligned}
$$
Here $x_0$ is the configuration index **before** entry into the outermost procedure. The empty map in the interpretation environment indicates that there are no register bindings yet, and the empty map in the classical store indicates that there are no local classical variables yet. Procedure entry establishes $\ell,\eta$ from the formal parameters and the owning module. For example, installing $r_1$ followed by $r_2$ places $r_2$ before $r_1$ in the layout. The map $\eta$ still refers to the corresponding systems by root.

The installation tables specify only the initial contents. We check classical field types against the declarations in the dependency closure and determine the global quantum roots required at entry from the call closure. Constructing a state from tables and checking its suitability as input to a given entry point are therefore separate operations.

**Extending private space.** For $u,v\in\mathbb N$, the operation $\operatorname{provide}_{m,u,v}$ extends the state by giving module $m$ an additional $u$ classical bits and $v$ qubits. Write $0^u$ for the all-zero string of length $u$ and put
$$
 \begin{aligned}
 x'&=((\eta,L,j,(m,v)::h)\,;\gamma,(m,0^u)::b),\\
 \operatorname{provide}_{m,u,v}(x,\rho)
      &=(x',|0^v\rangle\langle0^v|\otimes\rho).
 \end{aligned}
$$
Even a block of length zero may retain an entry. The existing blocks all shift back together in the new sequence, preserving their relative order and contents. Such an extension exists for every finite choice of $u,v$, and each individual state still has finite capacity. Extension takes place at the semantic level. A local quantum declaration in a program changes only $L,\eta,j$ and the corresponding joint state.

**Forgetting and hiding.** To forget the space just added, remove only the new block entries and trace out the new qubits. To observe everything outside the entire private space, put
$$
 x^\circ=((\eta,L,j,[])\,;\gamma,[]),\qquad
 \mathsf{hide}(x,\rho)=(x^\circ,\operatorname{Tr}_{H_h}\rho).
$$
For a mixed input, add the branches with the same $x^\circ$ after taking the partial trace. Hiding gives the reduced state available to the observer. If the next permitted call may still use the original private space, that call receives the full state.

### 2.6 Expressions and Registers

**Definition 6 (Expressions and assignments).** Write $E_\gamma(e)$ for the value of $e$ in $\gamma$. Let $\operatorname{loc}_\Gamma(a)$ be the address of $a$ in the current environment $\Gamma$. The declarations determine the address as follows.
$$
 \operatorname{loc}_\Gamma(a)=
 \begin{cases}
  \mathsf{loc}(a) & a\in\operatorname{names}(D),\\
  \mathsf{glob}(m,a) & a\notin\operatorname{names}(D),\quad
       o\text{ has declaration name }m,\quad a\in\operatorname{names}(G_o).
 \end{cases}
$$
The second case does not apply if there is no owner. Assuming that all locations read have been assigned values, we have
$$
\begin{aligned}
 E_\gamma(a)&=\gamma(\operatorname{loc}_\Gamma(a)),&
 E_\gamma(\underline v)&=v,\\
 E_\gamma(f(e))&=f(E_\gamma(e)),&
 E_\gamma((e_1,e_2))&=(E_\gamma(e_1),E_\gamma(e_2)).
\end{aligned}
$$
If the location read contains $\bot_v$, evaluation of the variable is undefined. The operations above evaluate their operands from left to right. If any subexpression is undefined, the entire expression is undefined. The interpretation fixes both the function $f$ and its native parameters.

Write $W_\gamma(d,v)$ for the classical store obtained by assigning the previously computed value $v$ to $d$. Then
$$
\begin{aligned}
 W_\gamma(\_,v)&=\gamma,& W_\gamma(a,v)&=\gamma[\operatorname{loc}_\Gamma(a)\mapsto v],\\
 W_\gamma((d_1,d_2),(v_1,v_2))&=W_{W_\gamma(d_1,v_1)}(d_2,v_2).
\end{aligned}
$$
A newly declared variable enters $\ell$ only after evaluation of its initializer. If the initializer is omitted, its value is $\bot_v$.

We write $E_x(e)=E_{\gamma_x}(e)$ and extend pattern assignment to the full configuration index by setting
$$
 W_x(d,v)=(\mathfrak m_x\,;W_{\gamma_x}(d,v),b_x).
$$
Neither operation consults register bindings.

**Definition 7 (Views).** A region is a pair $(r,w)$, where $r$ is a root and $w\in\{0,1\}^*$ is a path from that root in the product type tree. The empty path selects the entire root, and 0 and 1 select the left and right subtrees, respectively. A view is a region or an ordered pair of views. For $i=0,1$ define
$$
 \pi_i(v_0,v_1)=v_i,\qquad \pi_i(r,w)=(r,wi)
$$
The second equation requires the endpoint of $w$ to have product type. Two regions overlap if and only if they have the same root and one path is a prefix of the other. We call a collection of views disjoint if flattening them into a list of regions yields pairwise nonoverlapping entries.

The interpretation $V_\eta$ looks up variables in $\eta$, maps pairs to ordered pairs, and interprets $\mathsf{fst},\mathsf{snd}$ by $\pi_0,\pi_1$, respectively. At every step, the regions of the resulting view must be pairwise disjoint. For a list of quantum arguments, all their views must also be disjoint. This requirement places no restriction on other variables that are not passed as arguments. We write $V_x(u)$ for $V_{\eta_x}(u)$. Evaluation does not consult $g_x,\ell_x,b_x$.

**Example 1.** Let $a,b$ denote disjoint registers. The expression $(\mathsf{fst}((a,b)),b)$ evaluates to $(\eta(a),\eta(b))$. In contrast, $\mathsf{fst}((a,a))$ is undefined because its subexpression $(a,a)$ already violates the disjointness condition.

### 2.7 Quantum Operations

**Definition 8 (Extension of quantum operations).** Let $v$ be a view of type $t$. Use the unitary operator
$U_v:H_x\longrightarrow H_t\otimes H_{\bar v}$
to move the tensor factors selected by $v$ to the front in the order specified by the view, preserving the relative order of all remaining factors. For $B\in\mathcal L(H_t)$ put
$$
 B^{[v]}=U_v^\dagger(B\otimes I_{\bar v})U_v,\qquad
 \mathcal A_{B,v}(\rho)=B^{[v]}\rho B^{[v]\dagger}.
$$
Let $|\psi\rangle\in H_t$ be a unit vector, $U$ a unitary operator on $H_t$, and $M=(M_i)_{i\in I}$ a measurement satisfying $\sum_{i\in I} M_i^\dagger M_i=I_{H_t}$, where $I$ is the finite index set of the computational basis of the outcome type. We define initialization, unitary evolution, and measurement branch $i$, respectively, by
$$
 \mathcal R_{\psi,v}=\sum_a\mathcal A_{|\psi\rangle\langle a|,v},
 \qquad \mathcal U_v=\mathcal A_{U,v},
 \qquad \mathcal M_{v,i}=\mathcal A_{M_i,v}.
$$
Here $\{|a\rangle\}_a$ is the computational basis of $H_t$. In particular, initialization sets the selected system to $|\psi\rangle$ and leaves the reduced state of the remaining systems unchanged.

Declaring a local quantum variable $a:t$ prepends $(\mathsf L(j),t)$ to $L$, sets $\eta(a)=(\mathsf L(j),\epsilon)$, and increments $j$ by 1. The corresponding quantum operation inserts between $H_h$ and $H_L$ the state $|0_t\rangle\langle0_t|$. Releasing a local root traces out the system it occupies.

### 2.8 Local Variables and Procedure Calls

**Definition 9 (Scope).** Let $x$ be the configuration index on entry to a scope. The following partial operations save the requisite interpretation environment and classical assignments without copying the quantum state.

(i) Let $y$ be the configuration index on exit, with $L_y=L'\mathbin{+\!+}L_x$, where $L'$ contains only local roots introduced in this scope. Define
$$
 \mathsf{close}_x(y)=(z,\operatorname{Tr}_{H_{L'}}),\qquad
 z=((\eta_x,L_x,j_y,h_y)\,;(g_y,\ell_y|_{\operatorname{dom}\ell_x}),b_y).
$$
This operation applies to blocks, branches of conditionals, and each iteration of a loop.

(ii) Let $\mathsf{args}_x(p,\vec e,\vec r)=(E_x(\vec e),V_x(\vec r))$ and suppose the result is $(\vec a,\vec v)$. When both argument lists have the required lengths and types and the quantum views are disjoint, $\mathsf{in}_p(x,\vec a,\vec v)$ replaces $\ell_x$ by a map from the classical formal parameters to the values $\vec a$. It replaces $\eta_x$ by the bindings of the quantum formal parameters to $\vec v$ together with the bindings of the quantum fields of $o_p$ to their global roots. All other components remain unchanged. Classical arguments are passed by value and quantum arguments by reference.

(iii) Let $y$ be the configuration index when the procedure body terminates, with $L_y$ as in (i). Define
$$
 \mathsf{out}_{p,x}(y)=(z,E_y(e_p),\operatorname{Tr}_{H_{L'}}),\qquad
 z=((\eta_x,L_x,j_y,h_y)\,;(g_y,\ell_x),b_y).
$$
The procedure evaluates its return expression before restoring the caller's local variables and references. If the call has a receiving pattern $d$, the corresponding assignment takes place in $z$. In particular, even when $d=\_$, the procedure must evaluate $e_p$.

To compare these three scope operations, let $x$ be the configuration index just before entry, $y$ the index just before exit, and $\ell_p,\eta_p$ the bindings established from the actual arguments. Let $D_{y/x}$ trace out only the newly allocated prefix of $L_y$. When $L_y=L_x$, this map is the identity. The last column of the table gives the components before assignment of the return value.
$$
\begin{array}{c|ccc}
 \text{Component}&\text{Block exit}&\text{Procedure entry}&\text{Procedure return}\\ \hline
 g & g_y & g_x & g_y\\
 \ell & \ell_y|_{\operatorname{dom}\ell_x} & \ell_p & \ell_x\\
 \eta & \eta_x & \eta_p & \eta_x\\
 L & L_x & L_x & L_x\\
 j & j_y & j_x & j_y\\
 (b,h)& (b_y,h_y)&(b_x,h_x)&(b_y,h_y)\\
 \rho & D_{y/x}(\rho_y) & \rho_x & D_{y/x}(\rho_y)
\end{array}
$$
Here $\rho_x,\rho_y$ denote the operators carried by the states at the two program points. The configuration index alone does not determine the operator. An assignment within a block to an outer local variable persists on exit. In contrast, an assignment to a classical formal parameter within a procedure leaves the corresponding local variable of the caller unchanged on return. In both kinds of exit, the surviving roots retain their joint state after the operations.

**Theorem 1 (Basic operations).** Let $(x,\rho)$ be a well-typed state.

(i) The operations of Definitions 6 and 7 preserve types wherever defined, and every successfully resolved view selects pairwise disjoint tensor factors.

(ii) All maps in Definition 8 are completely positive. Initialization, unitary evolution, allocation, and release preserve the trace, as does $\sum_i\mathcal M_{v,i}$. These properties continue to hold in the presence of an arbitrary finite-dimensional reference system.

(iii) For any $m,u,v$, the operation $\operatorname{provide}_{m,u,v}$ gives $m$ an additional $u$ classical bits and $v$ qubits, preserving the private blocks of all other modules. Forgetting the added blocks then recovers the original state exactly.

### 2.9 A Cross-Module Call

We return to the call at the beginning of this section. Suppose the two modules have distinct declaration names. Each has a natural-number field $n$, and $A$ also has a quantum field $q:t\times t$, where $t$ is the type of one qubit. Let $\mathbb B=\{0,1\}$ be the outcome type of a computational basis measurement. Both the caller and $B.p$ are quantum procedures. The caller belongs to $A$ and has current local variables $k:\mathbb N,z:\mathbb B$. The classical formal parameter of the callee $B.p$ is also named $k$, and its quantum formal parameter is $v:t$. The procedure body and return expression are as follows, where $M_Z$ denotes computational basis measurement.
$$
 \begin{aligned}
 c_p={}&k:=k+1\,;\ n:=k\,;\ \mathsf{var}\ y:\mathbb B\,;\\
       &\mathsf{qvar}\ a:t\,;\ \mathsf{apply}\ \mathsf{CNOT}[(v,a)]\,;\
         y\gets\mathsf{meas}\ M_Z[a],\\
 e_p={}&y .
 \end{aligned}
$$
Here $v$ is the control qubit and $a$ the target. The caller executes $z\gets B.p(k\,;\mathsf{fst}(q))$. To track each component, write
$r=\mathsf G(A,q)$ and $s=\mathsf L(0)$. We describe the memory at each stage.

**Before the call.** Take
$$
 \begin{aligned}
 &g(A,n)=7,\quad g(B,n)=0,\quad \ell=\{k\mapsto5,z\mapsto\bot_v\},\\
 &\eta=\{q\mapsto(r,\epsilon)\},\qquad L=[(r,t\times t)],\qquad j=0,\\
 &b=[(B,10)],\quad h=[(B,1)],\qquad
 \rho=\omega\otimes|\Phi^+\rangle\langle\Phi^+| .
 \end{aligned}
$$
Here $\omega$ is an arbitrary normalized state of a private qubit of $B$, and $|\Phi^+\rangle$ is the joint state of the two qubits of $q$ given in Section 2.4. We take the product of the two states to simplify the calculation, although Definition 4 allows entanglement between the two subsystems. At this point the joint space is that of three qubits.

**Entering $B.p$.** The classical argument evaluates to 5, and the quantum argument has view $(r,0)$. The caller's local environment and references remain on the stack. The two current components become
$$
 \ell_1=\{k\mapsto5\},\qquad \eta_1=\{v\mapsto(r,0)\}.
$$
The name $q$ is now unavailable in $B.p$. Both qubits remain in $L$, and $\rho$ is unchanged. The assignment $k:=k+1$ updates only the binding in $\ell_1$ for $k$. The subsequent assignment $n:=k$ is interpreted in $B$, yielding
$g'=g[(B,n)\mapsto6]$.

**Allocating local variables.** After both declarations execute, we have
$$
 \begin{aligned}
 \ell_2&=\{k\mapsto6,y\mapsto\bot_v\},&
 \eta_2&=\{v\mapsto(r,0),a\mapsto(s,\epsilon)\},\\
 L_2&=[(s,t),(r,t\times t)],& j_2&=1 .
 \end{aligned}
$$
Denote the left and right qubits of $q$ by $q_0,q_1$ and the private qubit by $P$. The order of the factors in the joint state is $P,a,q_0,q_1$. Writing $\delta_0=|0\rangle\langle0|$, we obtain
$$
 \rho_2=\omega\otimes\delta_0\otimes|\Phi^+\rangle\langle\Phi^+| .
$$
At this point $\eta_2$ contains only two names, yet the joint state comprises four qubits. The gate argument $(v,a)$ selects the factors in the order $q_0,a$, reversing their relative order in the layout.

**Measurement and return.** The measurement has two branches. For $i=0,1$, upon observing outcome $i$, the variable $y$ has value $i$. Before the release of $a$, the branch state is
$$
 \rho_{3,i}=\tfrac12\,\omega\otimes|iii\rangle\langle iii|_{a,q_0,q_1}.
$$
The procedure computes the return value $i$, releases $a$, and restores the caller's environment. Finally, the caller writes $i$ to $z$. Output $i$ is
$$
 \begin{aligned}
 x_{4,i}&=((\eta,L,1,h)\,;(g',\{k\mapsto5,z\mapsto i\}),b),\\
 \rho_{4,i}&=\tfrac12\,\omega\otimes|ii\rangle\langle ii|_{q_0,q_1}.
 \end{aligned}
$$
In the notation of Definition 4(iv), the call produces a single CQ state $\Delta_{\rm out}$ whose only nonzero components are
$$
 \Delta_{\rm out}(x_{4,0})=\rho_{4,0},\qquad
 \Delta_{\rm out}(x_{4,1})=\rho_{4,1}.
$$
Each branch has trace $1/2$. In particular, $g'(A,n)=7$ and $g'(B,n)=6$. The caller's $k$ still has value 5, and $q$ still refers to $r$, but the conditional state of its two qubits has changed. The named field and the private blocks of $B$ have the same owner. The call updates the field and preserves the blocks. Section 9.1 gives the details of the calculation.

If the rest of the program chooses an operation according to the value of $z$, we must retain the correspondence between $z=i$ and $\rho_{4,i}$. If we observe only $q$ and discard $z$ and the private bits, the resulting reduced state is
$$
 \tfrac12|00\rangle\langle00|+\tfrac12|11\rangle\langle11|.
$$
This reduced state determines the statistics of observations of $q$ alone. It does not allow us to recover the correlations between $z$ and $q$.

### 2.10 Sufficiency of the Memory State

A memory representation is sufficient for a language if, given the remaining program and its control information, the representation supplies all data needed to determine the future behavior of the computation. This behavior includes the probability, return value, and final memory of every subsequent branch.

**Memory and control.** At command entry, given $\Gamma$ and $c$, the memory needed to execute the command is $(x,\rho)$. At procedure entry, we must also specify the target procedure and the actual arguments. The program text, the interpretation of native functions, and the module declarations are fixed, so there is no need to record them in each $x$. For the open modules of Section 6, we must first fix a common completion. A service that needs to remember earlier calls must retain the relevant information in persistent memory it is permitted to use.

If a computation may be suspended partway through execution, the full configuration is
$$
 \langle\chi,\Gamma,\kappa\,;\,x,\rho\rangle .
$$
Here $\chi$ specifies the current operation and any intermediate results already computed, $\Gamma$ specifies the current owner, procedure kind, and local declarations, and $\kappa$ is the stack of pending operations (Definition 12). For example, while evaluating the right component of a pair, the value of the left component belongs to $\chi$. During execution of a procedure body, $\kappa$ determines which variable to write on return and which frame's local variables to restore. A stack entry may store an entry index. No stack entry stores an earlier quantum state for restoration on return.

In general, the current procedure body and $(x,\rho)$ alone do not suffice to resume a suspended computation. For instance, $z\gets p()$ and $\_\gets p()$ may have identical memory inside the body of $p$ yet perform different writes on return. Likewise, two recursive invocations may execute the same return statement but have to restore different outer frames. Hence a claim of sufficiency at an intermediate configuration must fix the control information, including the stack.

**Proposition 1 (Sufficiency of the memory state).** Fix a well-typed program and its interpretation. Suppose two computations reach the same control point $\xi=(\chi,\Gamma,\kappa)$.

(i) If they have the same $x$, they admit the same finite continuation paths, with the same changes of configuration index and the same quantum maps along the branches. We retain the measurement branches of Definition 10, which may have zero mass. If $\rho$ is also the same, each continuation path has the same mass and output state in both computations.

(ii) More generally, consider pairwise disjoint computation prefixes at a common control point. Index these prefixes by $\nu$, write $(x_\nu,\rho_\nu)$ for their respective outputs, and suppose $\sum_\nu\operatorname{tr}\rho_\nu\leq1$. Assume the family of prefixes is at most countable and define
$$
 \sigma_x=\sum_{\nu:\,x_\nu=x}\rho_\nu .
$$
If two families of prefixes yield the same $(\sigma_x)_x$, continuing from that point along any common finite path gives identical output states block by block. The joint distributions of return values and final memory over all normally terminating computations also agree. This conclusion holds with any finite-dimensional reference system retained.

To continue execution, we need no separate record of executed instructions or the order of earlier branches. To observe a past event, such as the number of calls to a procedure so far, we must retain an appropriate record or introduce a counter variable in the program. The proposition does not require a minimal representation. We retain $j$ to make the naming of fresh roots deterministic and keep private blocks so that the same memory model supports the module interactions of Section 6. Section 9.15 proves Proposition 1.

## 3 Operational Semantics

We write $\langle c,x,\rho\rangle$ for a program configuration. If neither the program nor any procedure reachable through its calls contains sampling or measurement, each input admits at most one terminating computation. In general, distinct computations may produce the same output. To count each computation exactly once, we label its path by $r$ and record the outcome of every sampling and measurement step.

### 3.1 Elementary Transitions

**Definition 10 (Elementary transitions).** We write
$$
 x\xrightarrow{c,i}(y,T)
 \qquad\text{or, equivalently,}\qquad
 \langle c,x,\rho\rangle\xrightarrow{i}\langle\downarrow,y,T(\rho)\rangle
 \quad(\rho\in\mathcal D_{\leq}(H_x)).
$$
Here $\downarrow$ denotes normal termination, and $T$ is the quantum operation associated with the branch. We label deterministic transitions by $\bullet$. Let $\mathsf{decl}_x(a,A,e)$ denote the declaration operation of Definition 6, and let $\mathsf{new}_x(a,t)$ denote the pair consisting of the configuration index and the allocation map produced by the quantum declaration of Definition 8. The elementary transitions are as follows.
$$
\begin{array}{ll}
 (\mathrm{Sk})& x\xrightarrow{\mathsf{skip},\bullet}(x,\mathsf{id})\\[3pt]
 (\mathrm{Var})&x\xrightarrow{\mathsf{var}\ a:A\ [:=e],\bullet}
      (\mathsf{decl}_x(a,A,e),\mathsf{id})\\[3pt]
 (\mathrm{As})& x\xrightarrow{d:=e,\bullet}(W_x(d,E_x(e)),\mathsf{id})\\[3pt]
 (\mathrm{Sam})&x\xrightarrow{d\overset{\$}{\gets}e,a}
       (W_x(d,a),\mu(a)\mathsf{id})\qquad(\mu=E_x(e),\ \mu(a)>0)\\[3pt]
 (\mathrm{QVar})&x\xrightarrow{\mathsf{qvar}\ a:t,\bullet}\mathsf{new}_x(a,t)\\[3pt]
 (\mathrm{In})&x\xrightarrow{\mathsf{init}\ r\ e,\bullet}(x,\mathcal R_{\psi,v})
       \qquad(v=V_x(r),\ |\psi\rangle=E_x(e))\\[3pt]
 (\mathrm{UT})&x\xrightarrow{\mathsf{apply}\ e[r],\bullet}(x,\mathcal U_v)
       \qquad(v=V_x(r),\ U=E_x(e))\\[3pt]
 (\mathrm{Meas})&x\xrightarrow{d\gets\mathsf{meas}\ e[r],i}
       (W_x(d,i),\mathcal M_{v,i})\quad(v=V_x(r),\ M=E_x(e),\ i\in I).
\end{array}
$$
A rule applies only when all partial operations in it are defined. The command $\mathsf{abort}$ has no transitions. In (Sam), $\mu$ is a normalized discrete distribution. In (Meas), the mass of branch $i$ is $\operatorname{tr}\mathcal M_{v,i}(\rho)$. This trace already accounts for the probability of the measurement outcome.

### 3.2 Terminating Computations

**Definition 11 (Operational semantics).** Let $r,s$ denote finite computation paths. We write
$$
 x\vdash_o c\Downarrow_r(y,T),\qquad
 (x,\vec a,\vec v)\vdash p\Downarrow_r(z,w,T)
$$
to express, respectively, that command $c$ executed in its owning module $o$ terminates along $r$ at $y$, and that procedure $p$ terminates along $r$ at $z$ and returns $w$. For any input $\rho$, the corresponding quantum output is $T(\rho)$. We define the two relations simultaneously as the least relations satisfying the following rules.

Set $\alpha(\bullet)=\mathsf{Atomic}$ and, for each sampling or measurement outcome $i$, set $\alpha(i)=\mathsf{Outcome}(i)$. The constructors $\mathsf{Nested}$ and $\mathsf{Then}$ record a single subpath and two successive subpaths, respectively. When the same symbol denotes outcomes of different types, the outcome type of the current command determines its interpretation.
$$
 \frac{x\xrightarrow{c,i}(y,T)}
      {x\vdash_o c\Downarrow_{\alpha(i)}(y,T)}
 \tag{At}
$$
$$
 \frac{x\vdash_o c_1\Downarrow_r(y,T)\qquad
       y\vdash_o c_2\Downarrow_s(z,U)}
      {x\vdash_o c_1;c_2\Downarrow_{\mathsf{Then}(r,s)}(z,U\circ T)}
 \tag{Seq}
$$
$$
 \frac{x\vdash_o c\Downarrow_r(y,T)\qquad \mathsf{close}_x(y)=(z,D)}
      {x\vdash_o\mathsf{block}\ c\Downarrow_{\mathsf{Nested}(r)}(z,D\circ T)}
 \tag{Blk}
$$
Let $C=\mathsf{if}\ e\ \mathsf{then}\ c_1\ \mathsf{else}\ c_0\ \mathsf{fi}$, where 1 and 0 denote true and false, respectively. Let $W=\mathsf{while}\ e\ \mathsf{do}\ c\ \mathsf{od}$.
$$
 \frac{E_x(e)=b\qquad x\vdash_o c_b\Downarrow_r(y,T)
       \qquad\mathsf{close}_x(y)=(z,D)}
      {x\vdash_o C\Downarrow_{\mathsf{Nested}(r)}(z,D\circ T)}
 \tag{If}
$$
$$
 \frac{E_x(e)=0}{x\vdash_o W\Downarrow_{\mathsf{Atomic}}(x,\mathsf{id})}
 \tag{L0}
$$
$$
 \frac{\begin{gathered}
       E_x(e)=1\qquad x\vdash_o c\Downarrow_r(y,T)\\
       \mathsf{close}_x(y)=(z,D)\qquad z\vdash_o W\Downarrow_s(u,U)
       \end{gathered}}
      {x\vdash_o W\Downarrow_{\mathsf{Then}(r,s)}(u,U\circ D\circ T)}
 \tag{L1}
$$
The following rules govern procedures, call commands, and module entry points.
$$
 \frac{\mathsf{in}_p(x,\vec a,\vec v)=b\qquad
        b\vdash_{o_p} c_p\Downarrow_r(y,T)\qquad
        \mathsf{out}_{p,x}(y)=(z,w,D)}
      {(x,\vec a,\vec v)\vdash p\Downarrow_r(z,w,D\circ T)}
 \tag{Proc}
$$
$$
 \frac{\begin{gathered}
        \mathsf{args}_x(p,\vec e,\vec r)=(\vec a,\vec v)\\
        (x,\vec a,\vec v)\vdash p\Downarrow_s(z,w,T)
        \qquad W_z(d,w)=u
       \end{gathered}}
      {x\vdash_o d\gets p(\vec e\,;\vec r)
             \Downarrow_{\mathsf{Nested}(s)}(u,T)}
 \tag{Invoke}
$$
$$
 \frac{\mathsf{Own}(M,p)\qquad
       (x,\vec a,\vec v)\vdash p\Downarrow_r(z,w,T)}
      {(x,\vec a,\vec v)\vdash M.p\Downarrow_r(z,w,T)}
 \tag{Mod}
$$
In (Proc), the body always executes under $o_p$. Each recursive call receives a fresh local environment and restores the previous environment on return. The empty sequence of calls to a module acts as the identity. Each successive call takes the state left by its predecessor as input. We record its return value and compose the maps of the calls in execution order. The next entry point and its arguments may depend on the return values recorded so far.

### 3.3 Computation Prefixes and Operational Results

To study which resources a program accesses before it returns, we also consider finite prefixes that need not extend to terminating computations.

**Definition 12 (Computation prefixes).** We use the full configurations of Section 2.10. The stack $\kappa$ holds the computation that remains after the current command finishes. Initially the stack is empty. Elementary commands execute according to Definition 10. Compound commands execute in the following order.

(i) For $c_1;c_2$, push $c_2$ onto the stack and execute $c_1$. For a block or the selected branch of a conditional, push $\mathsf{close}_x$ onto the stack before executing the corresponding body. If a loop guard is true, execute the body, $\mathsf{close}_x$, and the original loop in that order. If the guard is false, exit the loop.

(ii) For a call, evaluate the arguments, save the caller's configuration index, owning module, and destination pattern together with the callee's return expression, and enter the callee. When its body terminates, evaluate the return value, restore the caller's environment, and perform the assignment, in that order. The outermost procedure simply returns its result. On completing each item, resume the computation specified by the top of the stack.

(iii) Reads, resolution, and assignments follow the order of their respective suboperations. Execution fails at $\mathsf{abort}$ or an undefined operation, and no further transition is possible. Definitions 10 and 11 specify the quantum action of each step.

Any finite sequence of steps obtained in this way is a computation prefix. This includes finite prefixes of failed and infinite computations.

**Definition 13 (Operational results).** For a given input, define
$$
 \begin{aligned}
 O_c(x,y)&=\sum_{r:\,x\vdash_o c\Downarrow_r(y,T_r)} T_r,\\
 O_p(x,\vec a,\vec v;z,w)
   &=\sum_{r:\,(x,\vec a,\vec v)\vdash p\Downarrow_r(z,w,T_r)}T_r .
 \end{aligned}
$$
These sums count paths with multiplicity. Even two paths with the same final state and return value contribute separately. The empty sum is zero. For $E\subseteq A_p$, the probability that the return value belongs to $E$ is the sum of the output traces over all terminating paths with $w\in E$. Theorem 6 establishes convergence of these series.

**Theorem 2 (Path uniqueness and type preservation).** Fix a well-typed input and well-typed arguments. For each path, the output and branch map of the corresponding judgment in Definition 11 are unique whenever they exist. There are at most countably many terminating paths, and each branch map is completely positive and trace-nonincreasing. If $x\vdash_o c\Downarrow_r(y,T)$, then $y$ is compatible with $\Gamma[c]$. If $(x,\vec a,\vec v)\vdash p\Downarrow_r(z,w,T)$, then $w\in A_p$ and
$$
 (\ell_z,\eta_z,L_z)=(\ell_x,\eta_x,L_x),\qquad j_z\ge j_x .
$$
Both cases preserve the types of global fields and the freshness of local roots. Equality of layouts here places no requirement on restoring borrowed quantum systems to their original states.

## 4 Denotational Semantics

A quantum program without classical variables typically denotes a completely positive trace-nonincreasing map [2, 3]. In our language, the values of classical variables determine which command executes next, and declaring or releasing quantum variables can change the state space. We therefore express the denotation of a program as a family of maps indexed by entry and exit indices.

### 4.1 Classical–Quantum Kernels

**Definition 14 (CQ states over arbitrary index sets).** To treat commands, procedures with arguments, and their return values uniformly, we generalize $X_\Gamma$ in Definition 4 to an index set $X$. Each $x\in X$ specifies a quantum space $H_x$. We write $\sigma_x$ for the component denoted by $\Delta(x)$ in Section 2. A CQ state is a family $\sigma=(\sigma_x)_{x\in X}$ with at most countable support satisfying
$$
 \sigma_x\in\mathcal L(H_x),\qquad \sigma_x\geq0,\qquad
 \|\sigma\|_1=\sum_{x\in X}\operatorname{tr}\sigma_x\leq1 .
$$
The set $X$ itself may be uncountable. For a command, the input index is the entry configuration index $x$ and the output index is the exit configuration index $y$. For a procedure, the input also includes the two lists of arguments, and the output includes the return value. Thus even if two branches terminate at the same configuration index $z$, distinct return values $w_1,w_2$ give distinct output indices $(z,w_1)$ and $(z,w_2)$.

**Definition 15 (Kernels).** A CQ kernel from $X$ to $Y$ is a family $K$ of completely positive linear maps
$$
 K_{xy}:\mathcal L(H_x)\longrightarrow\mathcal L(H_y)
 \qquad (x\in X,\ y\in Y),
$$
such that for each $x$, at most countably many $K_{xy}$ are nonzero, and for every finite subset $J\subseteq Y$,
$$
 \sum_{y\in J} K_{xy}^{*}(I_{H_y})\le I_{H_x} .
 \tag{1}
$$
Here $K_{xy}^*$ is the trace dual map, and $\le$ denotes the Löwner order. Write $\mathcal K(X,Y)$ for the set of all such kernels. We define the action, composition, and order of kernels as follows.
$$
\begin{aligned}
 (K\sigma)_y&=\sum_x K_{xy}(\sigma_x),&
 (K;L)_{xz}&=\sum_y L_{yz}\circ K_{xy},\\
 K\sqsubseteq K'&\ \Longleftrightarrow\
   \forall x,y,\ K'_{xy}-K_{xy}\ \text{is completely positive}.
\end{aligned}
$$
For a single branch as in Definition 4(iii), we write $K(x,\rho)=K(\iota(x,\rho))$, so $(K(x,\rho))_y=K_{xy}(\rho)$. The identity kernel $\mathbf1$ has identity maps on the diagonal and zero maps elsewhere. We write $\mathbf0$ for the zero kernel. We compare families of kernels componentwise.

**Theorem 3 (Continuity of kernels).** Let $K\in\mathcal K(X,Y)$ and $L\in\mathcal K(Y,Z)$.

(i) For every CQ state $\sigma$, the output $K\sigma$ is a CQ state and $\|K\sigma\|_1\le\|\sigma\|_1$. Moreover, $K;L\in\mathcal K(X,Z)$. Composition is associative with identity $\mathbf1$.

(ii) The poset $(\mathcal K(X,Y),\sqsubseteq)$ and any product of such posets have a least element and suprema of increasing countable chains. The least element is zero, and each supremum is the componentwise norm limit in finite dimensions.

(iii) If $K_n$ and $L_n$ are increasing chains in their respective kernel spaces, then
$$
 \left(\bigsqcup_n K_n\right);\left(\bigsqcup_n L_n\right)
       =\bigsqcup_n(K_n;L_n).
 \tag{2}
$$
Selecting a branch according to the given input, composing with a fixed operation before or after a kernel, and merging output indices with the same quantum space also preserve suprema of increasing countable chains. We call this property continuity.

### 4.2 Denotations of Commands

**Definition 16 (Procedure environments).** For each actual procedure $p$ reachable by calls, let $X_p$ be the set of inputs $(x,\vec a,\vec v)$ and $Y_p$ the set of outputs $(z,w)$, where $w\in A_p$. The input and output quantum spaces are $H_x$ and $H_z$, respectively. Each index carries the type environment of the corresponding caller. A procedure environment $P=(P_p)_p$ satisfies $P_p\in\mathcal K(X_p,Y_p)$ and
$$
 (P_p)_{(x,\vec a,\vec v),(z,w)}\ne0
 \ \Longrightarrow\
 (\ell_z,\eta_z,L_z,b_z,h_z)=(\ell_x,\eta_x,L_x,b_x,h_x)\ \land\ j_z\ge j_x .
$$
The input and output share the same caller environment, and global fields conform to their declarations. An invalid argument list at entry gives a zero input row. Write $\mathcal P$ for the poset of all such environments.

If a partial operation $f$ at $x$ produces $(y,T)$, write $[f]_{xy}=T$ and set all other output components to zero. If $f(x)$ is undefined, set the entire row to zero. A purely classical operation acts as the identity on the quantum space. Define
$$
 \mathcal S(K)_{xz}=\sum_y [\mathsf{close}_x]_{yz}\circ K_{xy}.
$$
Thus $\mathcal S$ closes the current local scope after executing $K$.

**Definition 17 (Command denotations relative to $P$).** Write $D_P(c)$ for the denotation of command $c$ in environment $P$, with input and output environments $\Gamma,\Gamma[c]$, respectively. The following clauses cover all commands except loops.

(i) $D_P(\mathsf{skip})=\mathbf1,\ D_P(\mathsf{abort})=\mathbf0$. Declarations, assignments, quantum declarations, initializations, and unitary transformations denote the kernels of the corresponding partial operations in Definitions 6 and 8. Sampling and measurement have denotations
$$
\begin{aligned}
 D_P(d\overset{\$}{\gets}e)_{xy}
     &=\sum_{a:\,W_x(d,a)=y}\mu(a)\mathsf{id},\\
 D_P(d\gets\mathsf{meas}\ e[r])_{xy}
     &=\sum_{i:\,W_x(d,i)=y}\mathcal M_{v,i}.
\end{aligned}
$$
In the first equation take $\mu=E_x(e)$, and in the second take $M=E_x(e), v=V_x(r)$. The first sum ranges over the support of $\mu$, and the second over measurement outcomes. An undefined required value gives a zero row.

(ii) Let $T_e,F_e$ be the partial identity kernels that pass the input through when $E_x(e)=1,0$, respectively. If $E_x(e)$ is undefined, both kernels have zero rows at $x$. With $C$ denoting the conditional of Definition 11, we have
$$
\begin{aligned}
 D_P(c_1;c_2)&=D_P(c_1);D_P(c_2),\\
 D_P(\mathsf{block}\ c)&=\mathcal S(D_P(c)),\\
 D_P(C)&=(T_e;\mathcal S(D_P(c_1)))+(F_e;\mathcal S(D_P(c_0))).
\end{aligned}
$$
In the last equation, the two summands have disjoint sets of nonzero input rows.

(iii) If $\mathsf{args}_x(p,\vec e,\vec r)=(\vec a,\vec v)$, then
$$
 D_P(d\gets p(\vec e\,;\vec r))_{xu}
  =\sum_{(z,w):\,W_z(d,w)=u} (P_p)_{(x,\vec a,\vec v),(z,w)} .
 \tag{3}
$$
Otherwise the row is zero. Equation (3) reads only the designated component of $P$ without unfolding the body of $p$.

### 4.3 Loops and Recursive Procedures

Given a procedure environment $P$, we can use the semantics of the loop body to define finite unfoldings of a loop. The procedure environment itself also requires an unfolding construction, since the semantics of a procedure may depend on its own semantics. We give the two constructions separately.

**Definition 18 (Loops).** For $W=\mathsf{while}\ e\ \mathsf{do}\ c\ \mathsf{od}$, let
$$
\begin{aligned}
 \Psi_P(X)&=F_e+(T_e;\mathcal S(D_P(c));X),\\
 W_{P,0}&=\mathbf0,\qquad W_{P,n+1}=\Psi_P(W_{P,n}),\\
 D_P(W)&=\mu X.\Psi_P(X)=\bigsqcup_{n\geq0}W_{P,n}.
\end{aligned}
\tag{4}
$$
Here $\mu$ denotes the least fixed point. The approximant $W_{P,n}$ counts only computations that terminate after at most $n$ guard tests, the last of which evaluates to false. In particular, $W_{P,1}=F_e$.

**Definition 19 (Recursive procedures and modules).** Define $\Phi:\mathcal P\longrightarrow\mathcal P$ as follows. For each $p$ and $a=(x,\vec a,\vec v)$, if $b=\mathsf{in}_p(a)$ is defined, set
$$
 \Phi(P)_p(a;z,w)
  =\sum_y [\mathsf{out}_{p,x}]_{y,(z,w)}\circ D_P(c_p)_{by}.
 \tag{5}
$$
Otherwise the row is zero. In (5), $c_p$ has type environment $\Gamma_p$. Let
$$
 P^0=\mathbf0,\qquad P^{n+1}=\Phi(P^n),\qquad
 P^\star=\mu P.\Phi(P)=\bigsqcup_{n\geq0}P^n .
 \tag{6}
$$
The denotations of commands, procedures, and modules are, respectively,
$$
 \llbracket c\rrbracket=D_{P^\star}(c),\qquad
 \llbracket p\rrbracket=P^\star_p,\qquad
 \llbracket M\rrbracket=(P^\star_p)_{p\in\operatorname{members}(M)} .
$$
All components of a module act on the same store. Given an interface, we select the appropriate components by ownership and signature. For a parameterized module, we first substitute its actual arguments. This construction requires no finiteness assumption on the call graph.

**Remark 2.** Equations (4)–(6) follow the approach taken in CoqQ to [loops](https://github.com/coq-quantum/CoqQ/blob/1f8b7ac970a7fdd69b3abda4d11b1ef5d3d04c38/src/example/qlaws/qwhile.v#L198), [iteration from zero](https://github.com/coq-quantum/CoqQ/blob/1f8b7ac970a7fdd69b3abda4d11b1ef5d3d04c38/src/quantum.v#L1918), and [semantic substitution for recursive procedures](https://github.com/coq-quantum/CoqQ/blob/1f8b7ac970a7fdd69b3abda4d11b1ef5d3d04c38/src/example/qlaws/recursive.v#L280). Here guards are classical expressions, and actual procedures index the family of procedures. For each $P^n$, loops in procedure bodies use the full supremum in (4). For instance, two successive calls may reach the same nesting depth and hence may each use the same level of approximation.

**Theorem 4 (Least fixed points).** For every well-typed command $c$, the map $P\mapsto D_P(c)$ is monotone and continuous. The map $(P,X)\mapsto\Psi_P(X)$ is jointly continuous, and $\Phi$ is a continuous endomap of $\mathcal P$. In particular,
$$
 \begin{aligned}
 D_P(W)&=\Psi_P(D_P(W)),&
 \Psi_P(X)\sqsubseteq X&\ \Longrightarrow\ D_P(W)\sqsubseteq X,\\
 P^\star&=\Phi(P^\star),&
 \Phi(Q)\sqsubseteq Q&\ \Longrightarrow\ P^\star\sqsubseteq Q .
 \end{aligned}
$$
Thus even when these equations have multiple solutions, their least solution is unique.

**Theorem 5 (Unfolding and substitution).** Unfold a program up to a bound on the nesting depth of procedure calls. At level 0, replace each call by $\mathsf{abort}$. At level $n+1$, each call site binds the arguments, executes the level-$n$ unfolding of the procedure body, returns, and performs the assignment, in that order.

(i) At level $n$, procedures denote $P^n$ and commands denote $D_{P^n}(c)$. In particular, when $P^0=\mathbf0$, commands containing no calls retain their original denotations.

(ii) For any loop $W$,
$$
 D_{P^\star}(W)
  =\bigsqcup_n\bigsqcup_l W_{P^n,l}
  =\bigsqcup_l\bigsqcup_n W_{P^n,l}.
$$

(iii) If $P,Q$ agree on every call target occurring directly in $c$, then $D_P(c)=D_Q(c)$. For a substitution involving mutually recursive procedures, equality of the corresponding components of the two families at every approximation level suffices for equality of the corresponding components of their least solutions.

## 5 Equivalence of Operational and Denotational Semantics

The **procedure depth** of a terminating computation is the maximum number of procedures active simultaneously during the computation. When a procedure executes directly, the outermost procedure counts as one level. When a command executes, counting starts with its first procedure call. Write $O_c^{[n]},O_p^{[n]}$ for the maps obtained by restricting the sums in Definition 13 to paths of procedure depth at most $n$.

**Theorem 6 (Equivalence).** For every well-typed command $c$ and procedure $p$ and all compatible inputs and outputs, the sums in Definition 13 converge and satisfy
$$
 \begin{aligned}
 O_c(x,y)&=\llbracket c\rrbracket_{xy},\\
 O_p(x,\vec a,\vec v;z,w)
      &=\llbracket p\rrbracket_{(x,\vec a,\vec v),(z,w)} .
 \end{aligned}
 \tag{7}
$$
More precisely, for every $n\geq0$,
$$
 O_p^{[n]}=P_p^n,\qquad O_c^{[n]}=D_{P^n}(c) .
 \tag{8}
$$
For any finite sequence of legal calls to a module, fix a return history and a final configuration index. The sum of the maps over the corresponding computation paths equals the corresponding component of the kernel obtained by composing the entry-point denotations in order. These equalities hold for arbitrary CQ inputs and remain valid when one adjoins any finite-dimensional reference system.

Feng and Ying [4, Definition 4.3] define the denotation of a program by collecting the results of all terminating computations. Here we first define the denotation independently by least fixed points. Equation (7) then relates it to the sum over terminating paths. In particular, for a single input $(x,\rho)$,
$$
 \bigl(\llbracket c\rrbracket\,\iota(x,\rho)\bigr)_y
   =O_c(x,y)(\rho)
   =\sum_{r:\,x\vdash_o c\Downarrow_r(y,T_r)} T_r(\rho).
$$
For a general CQ input, we also sum the contributions over all input indices $x$.

Equation (7) is an equality of completely positive maps. In particular, it determines both the distribution of return values and the quantum output associated with each return value. To compute the probability of an event that depends only on the return value, we may discard all other output information.

**Definition 20 (Return events).** Fix $p,x,\vec a,\vec v$ and write
$K_{z,w}=\llbracket p\rrbracket_{(x,\vec a,\vec v),(z,w)}$.
For any $E\subseteq A_p$, let
$$
 \mathcal E_{p,E}=\sum_{z,w:\ w\in E}K_{z,w},\qquad
 \Pr_{x,\rho}[p\in E]=\operatorname{tr}\bigl(\mathcal E_{p,E}(\rho)\bigr).
 \tag{9}
$$
All summands have the same output quantum space. If the event also depends on the output index, take the trace of each component satisfying the event and sum the traces. For a real-valued function $f$ of the return value, define
$$
 \mathbb E_{x,\rho}[f]=
   \sum_{z,w} f(w)\operatorname{tr}\bigl(K_{z,w}(\rho)\bigr)
$$
provided that the right-hand side is absolutely summable. For a mixed input, also sum over input indices.

**Theorem 7 (Return probabilities).** The map $\mathcal E_{p,E}$ is completely positive and trace-nonincreasing. For every $E$,
$$
 \Pr_{x,\rho}[p\in E]
   =\sum_{r:\,w_r\in E}\operatorname{tr}T_r(\rho)
   =\lim_{n\to\infty}\Pr^{[n]}_{x,\rho}[p\in E]
   \leq\operatorname{tr}\rho ,
$$
where $r$ ranges over terminating computation paths, $w_r,T_r$ are the return value and branch map, respectively, and $\Pr^{[n]}$ denotes the probability obtained by replacing the procedure denotation in (9) with $P_p^n$. The sequence increases monotonically to its limit. Return probabilities are countably additive over pairwise disjoint events. For bounded $f$, the expectation is the weighted sum of $f(w_r)$ over all terminating paths, with weights $\operatorname{tr}T_r(\rho)$.

**Example 2 (Recursion and termination).** Suppose the input has trace 1 and all the operations below are defined.

(i) The procedure [`permission_self`](module_types.v#L500) calls itself unconditionally. Its return probability is 0.

(ii) On input 0, procedures $\mathsf{even},\mathsf{odd}$ return true and false, respectively. On input $k+1$, each calls the other on $k$ and returns the result. Both procedures return with probability 1.

(iii) Procedure $p$ returns immediately with probability $1/2$ and calls itself and returns the result with probability $1/2$. The level-$n$ approximant has return probability $1-2^{-n}$, so the total return probability is 1.

A procedure has a unique denotation on a given input even when its return value has a nontrivial probability distribution. When only a module interface is given, we must also specify which parts of the program it determines.

## 6 Private Space and Observability of Modules

Whether an observer can distinguish two initial states of the same module depends on which procedures the observer may call. We first examine how a given procedure acts on private space, then consider what an observer can learn given only a module interface.

### 6.1 Extending and Hiding Private Space

**Definition 21 (Closed programs).** A procedure $p$ is closed if, for every $p\to^*q$, the body and return expression of $q$ are specified, as are all native functions and values occurring in them. The definition for commands is analogous. A closed program may still have classical and quantum parameters.

Every module $M$ has the private space of Definition 4, even when $G_M=R_M=[]$. Both named fields and private blocks belong to the module's persistent store. Variable and register expressions in the language can refer only to named fields, local variables, and objects designated by parameters. In particular, the module name alone does not suffice to construct the address of its private block.

**Theorem 8 (Locality of private space).** Let $P$ be a closed program, and let $T_r$ be the branch map of $P$ along a terminating path $r$ with private space removed. For arbitrary private classical data $b$ and private quantum layout $h$, $P$ has the same terminating paths, preserves $b,h$, and acts along path $r$ by the map
$$
 I_{\rm priv}^{\rm map}\otimes T_r ,
$$
where $I_{\rm priv}^{\rm map}$ is the identity map on $\mathcal L(H_h)$. This factorization holds for every command output block, procedure return block, and return event. In particular, for any corresponding map $T$ and any joint input state $\rho$,
$$
 \operatorname{Tr}_{\rm priv}\bigl[(I_{\rm priv}^{\rm map}\otimes T)(\rho)\bigr]
       =T(\operatorname{Tr}_{\rm priv}\rho).
$$
Extending private space by any finite amount as in Definition 5 before running $P$ and discarding the added space afterward gives the same output as running $P$ directly. The private systems may be entangled with the other systems.

### 6.2 Completions of Module Interfaces

An interface may specify only some procedures of a module. Even if all these procedures are closed, the behavior of the remaining procedures may still affect the observability of the module.

**Definition 22 (Completions).** Let $I_M$ be an interface for module $M$ that specifies the known entry points and their signatures, the shared store specification, and the behavioral contracts. We call $\theta$ a completion of $I_M$ if it satisfies the following conditions.

(i) A well-typed procedure satisfying its specification implements each unspecified procedure parameter. A pure function satisfying its specification interprets each unspecified native function. All given code, actual call relations, sharing keys, and interface contracts remain unchanged.

(ii) $\theta$ specifies the set $U_M^\theta$ of services available beyond the interface, together with the signature and interpretation of each service. We allow $U_M^\theta=\varnothing$. Each such service satisfies the contract in Definition 23.

All calls in an interaction use the same $\theta$ and share the store left by earlier calls. The least fixed point of Section 4 still interprets the actual procedures in (i), even when the observer cannot see their definitions. The additional services available to the observer in (ii) leave the callee designated by `CCall` unchanged.

**Definition 23 (Locality contract for services).** Let $\mathcal R_m$ denote all resources of the module with declaration name $m$, including its named classical fields, all factors of its named quantum fields, and its private classical and quantum blocks. A service denotes a CQ kernel from its inputs to its return values and the store. Let $C_{\rm r},C_{\rm w}$ be the sets of classical cells the service may read and write, respectively, and let $S$ be the set of quantum factors on which it may act. The service satisfies the locality contract if the following conditions hold for each choice of public parameters, types, layouts, capacities, and borrowed views.

(i) The classical branch indices, return values, values written, and corresponding local quantum operations depend only on the explicit inputs and the classical data in $C_{\rm r}$. Classical cells outside $C_{\rm w}$ remain unchanged.

(ii) After reordering the tensor factors, the quantum operation of each branch takes the form
$$
 \Lambda_i\otimes I_{\bar S}^{\rm map},\qquad
 \sum_{i\in J}\Lambda_i^*(I_S)\leq I_S
 \quad\text{for every finite index set }J,
$$
where $\Lambda_i$ is a completely positive map on $S$ and $\bar S$ comprises the remaining factors. The trace of the corresponding output state gives the branch probability.

(iii) The service preserves the caller's local frame and the layout of allocated space. Conditions (i) and (ii) constrain all effects on the persistent store and borrowed systems, including indirect effects through other services.

Each call takes place in a given finite space. Any necessary extension of that space may take place before the first call or between consecutive calls as in Definition 5. A contract that also distinguishes resets, gates, and measurements must specify a decomposition into operations or impose corresponding behavioral constraints. The same input-output kernel may admit different decompositions into operations.

**Definition 24 (Access rights and observations).** Fix a completion $\theta$. We distinguish three kinds of access.

(i) **Access to known entry points** permits calls to the procedures specified in $I_M$.

(ii) **Member access** permits calls to all actual procedures in $\operatorname{members}(M)$.

(iii) **Full module access** permits calls to all actual procedures of the module and to the services in $U_M^\theta$. It allows those services to operate on $\mathcal R_m$ according to their contracts. Access to resources of other modules still requires the corresponding borrowing or authorization.

Given a set $A$ of permitted calls, an observation strategy $\alpha$ uses its own state and the return history so far to choose the next legal call, perform an authorized operation, or stop. Write $\operatorname{Obs}_{\theta,\alpha}(\sigma)$ for the CQ state comprising the return history and visible outputs of a finite interaction from initial state $\sigma$. Two initial states are indistinguishable with respect to $A$, written $\sigma\sim_{\theta,A}\tau$, if the public inputs agree and
$$
 \operatorname{Obs}_{\theta,\alpha}(\sigma)
   =\operatorname{Obs}_{\theta,\alpha}(\tau)
 \qquad\text{for every authorized strategy }\alpha .
$$
Indistinguishability with respect to an interface requires this equality to hold separately for every completion satisfying the contracts. We place no prior probability distribution on the set of completions.

**Theorem 9 (Access rights and distinguishability).** The following statements hold.

(i) Fix $\theta$. If $A\subseteq B$ and the interpretations of all calls in $A$ remain unchanged, then every observation achievable under $A$ is also achievable under $B$. In particular,
$$
 \sigma\sim_{\theta,B}\tau\quad\Longrightarrow\quad
 \sigma\sim_{\theta,A}\tau .
$$

(ii) There exist an interface, a valid completion, and two initial states that are indistinguishable with access only to known entry points but that an observer with full module access can distinguish with probability $1$.

(iii) Let $p$ be a closed procedure. If $\theta'$ is obtained from $\theta$ by adding services that neither $p$ nor any procedure reachable from it references, then on the common input space,
$$
 \llbracket p\rrbracket_{\theta'}=\llbracket p\rrbracket_\theta .
$$
If procedure parameters or native functions used by $p$ remain unspecified, each completion still determines a unique denotation, although the denotations may vary across completions.

**Remark 3.** `module_procedures` gives the table of actual members. `SelectMembers` selects procedures from that table, and `ModuleResources` specifies resources by declaration name and kind of access. Each of the latter two constructs specifies only one aspect of full module access in Definition 24.

## 7 Call Permissions and Resource Permissions

A procedure may access a resource indirectly by calling other procedures. We therefore specify restrictions on the call relation and on resource access separately and examine how recursive calls preserve these restrictions.

### 7.1 Restrictions on the Call Relation

**Definition 25 (Call policies).** A procedure selector designates an actual procedure, all members of a module, or a set of exported procedures whose ownership $\mathsf{Own}$ certifies. Multiple selectors designate the union of their respective sets. Let $S$ be a set of source procedures and $P=(A,B,\mathcal U)$ a target policy, where $A$ is the allowed set, $B$ is the forbidden set, and $\mathcal U$ is a collection of pairs $(U,V)$ of procedure sets. If omitted, $A$ defaults to the set of all procedures. Define
$$
 \operatorname{ok}_P(q)\ \Longleftrightarrow\
 q\in A\setminus B\ \land\
 \bigwedge_{(U,V)\in\mathcal U}(q\in U\Rightarrow q\in V).
$$
Given a relation $R$ on procedures, define the following three conditions. All free procedure variables in the formulas are universally quantified.
$$
\begin{aligned}
 \mathsf{DirectTargets}(S,P)&\ \Longleftrightarrow\
 (p\in S\land p\to q)\Rightarrow\operatorname{ok}_P(q),\\
 \mathsf{ReachableTargets}(S,P)&\ \Longleftrightarrow\
 (p\in S\land p\to^+q)\Rightarrow\operatorname{ok}_P(q),\\
 \mathsf{EveryEdge}(S,R)&\ \Longleftrightarrow\
 (p\in S\land p\to^*u\land u\to v)\Rightarrow R(u,v).
\end{aligned}
$$
In the second condition, $p\to^+p$ requires a call cycle of positive length. The relation $R$ may depend on procedures and their owning modules. For fixed $R$, write $\mathsf{Audit}(p)=\mathsf{EveryEdge}(\{p\},R)$. `GraphAudit` replaces call reachability here with dependency reachability as in Definition 2 and checks the direct calls of each reachable procedure.

Let $o_p$ denote the owning module of $p$ or a null value. If there is a path
$$
 p=p_0\to\cdots\to p_n\to q,\qquad
 o_{p_0}=\cdots=o_{p_n}\ne o_q ,
$$
then we call $q$ an external entry point of $p$ and write $\mathsf{External}(p,o_q,q)$. Given a contract $K$, write
$$
 \mathsf{Covers}(p,K)\ \Longleftrightarrow\
 \forall q\,\bigl(\mathsf{External}(p,o_q,q)\Rightarrow K(o_q,q)\bigr).
$$
These comparisons concern actual modules. In Section 7.2 the declaration name of a module determines the identity of its storage cells.

**Theorem 10 (Soundness of call policies).** Let $\pi$ be any finite prefix of a computation starting at $p\in S$. Each call in $\pi$ follows a call edge of Definition 2. At any point, if the stack of active procedures is $p=p_0,\ldots,p_n$, then
$$
 p_0\to p_1\to\cdots\to p_n .
$$
The first condition of Definition 25 guarantees $\operatorname{ok}_P(p_1)$ when $n>0$. The second guarantees that for every $1\le i\le n$ we have $\operatorname{ok}_P(p_i)$. The third guarantees that for every $1\le i\le n$ we have $R(p_{i-1},p_i)$. Moreover, if $\mathsf{Audit}(p)$ holds, then every $p_i$ satisfies $\mathsf{Audit}$. If $\mathsf{Covers}(p,K)$ also holds, then the target $q$ of the first cross-module call satisfies $K(o_q,q)$.

### 7.2 Resources and Local Access

**Definition 26 (Access effects and resource policies).** An access effect is a pair $(k,a)$, where $k$ is a read, write, borrow, reset, gate application, measurement, allocation, or release, and $a$ is a resource atom. A key $(m,x)$ identifies a classical field atom. A root, a path, and the type after projection identify a quantum region atom. Atoms may also represent entire modules, private module space, and internal operations. These additional atoms describe access effects without introducing new addresses into the program. See [`AccessAtom`](permission.v#L1183) for the corresponding constructors. The access kinds range from `ARead` to `ARelease`.

For each $k$, specify sets $P_k,N_k$ of positive and negative selectors, respectively. The set $P_k$ is optional. We define what it means for $d$ to contain $a$ as follows. `ModuleResources m` contains the module atom with name $m$ and all its classical fields, private space, and named quantum regions. `PrivateResources m` contains only the corresponding private atom. `CField m x` contains only the classical field with key $(m,x)$. `QRegion m x w` contains the quantum regions whose root is $\mathsf G(m,x)$ and whose path has prefix $w$.

Write $d\mathrel{\#}a$ when $d$ and $a$ are disjoint. A selector or atom representing an entire module overlaps every resource with the same module name. In the remaining cases, classical fields and private spaces overlap precisely when they have the same kind and key. Two quantum regions overlap if and only if they have the same root and one path is a prefix of the other.

We say that $P_k$ **covers** $a$ if some $d\in P_k$ contains $a$, or if $a$ is a quantum region of product type and $P_k$ covers both components. This recursive definition follows only the product structure of the actual type. For an external atom $a$, define
$$
 \mathsf{Allow}_k(a)\ \Longleftrightarrow\
 (P_k\text{ is unspecified or }P_k\text{ covers }a)
 \land\ (\forall d\in N_k)\ d\mathrel{\#}a .
$$
Specifying $P_k=\varnothing$ disallows every external access of this kind. We treat local locations `ALocal` and internal markers `AInternal` as internal operations. An uninstantiated formal root `AFormal` cannot serve as an authorized external location.

**Definition 27 (Local effects).** For a procedure $p$, let $\mathsf{Local}(p)$ be the set of local effects obtained by scanning its body and return expression, and let $\mathsf{Sites}(p)$ be the corresponding sequence of call sites. The scan also generates validity constraints. In the initial scope, the classical local names are the parameter names, and the global names come from the owning module. Write $\mathsf{formal}(i)$, $\mathsf{global}(m,x)$, and $\mathsf{local}(i)$ for the three kinds of quantum roots. Each local quantum declaration receives a fresh symbol. Views retain the ordered pair structure and the types of the individual components. The scan proceeds as follows.

(i) Reading a local variable has no external effect. Reading a global variable produces a read effect on the corresponding field. Constants have no read effects, function applications inherit the read effects of their arguments, and pairs take the union of the effects of their components. Writes to patterns behave analogously, with no write effect for a discard pattern. A declaration scans its initializer before introducing the local variable. Assignment and sampling read the source expression and write to the destination pattern. The scan processes the return expression before leaving the procedure scope.

(ii) Skip and abort have no effects. The scan processes the second command of a sequence in the exit scope of the first. Both conditionals and loops collect the read effects of their guards. A conditional also takes the union of the effects of both branches. The scan visits a loop body only once. A block, each branch of a conditional, a loop body, and a procedure each close their own scope on exit.

(iii) A quantum declaration produces allocation and reset effects. Closing the scope produces release effects for the corresponding local roots. Initialization, gate application, and measurement each read their classical expression and produce a reset, gate, and measurement effect, respectively, on the operand view. Measurement also writes to its destination pattern. The scan recursively distributes the effects of an ordered pair of views over its two components.

(iv) For a call to $q$, the scan reads the classical arguments, writes to the destination pattern, produces a borrow effect for each quantum argument, and appends $(q,\vec v)$ to the sequence of call sites, where $\vec v$ is the list of argument views. The scan does not descend into the body of $q$ at this point. Failure to resolve a view violates the corresponding validity constraint.

The function [`scan_access_cmd`](permission.v#L1481) implements this scan. `LocalUses` corresponds to $\mathsf{Local}$. Authorization may ignore the multiplicity of an effect, whereas the sequence of call sites retains each occurrence in order.

### 7.3 Access Effects of Recursive Procedures

When a callee acts on a subsystem of a quantum parameter, the effect in the caller depends on the corresponding argument view. In particular, the two components of this view may come from different roots.

**Definition 28 (Effect substitution).** Let $\vec v$ be the list of argument views at a call. Write $\sigma_{\vec v}(e)$ for the set of effects to which the following substitution maps an effect $e=(k,a)$.

(i) If $a$ is a region of the $i$th formal root with path $w$ and type $t$, project $v_i$ along $w$. The projection must have type $t$. Decompose the resulting view as in Definition 27, retaining the kind $k$ on each region.

(ii) If $a$ is a location local to the callee and $k$ is allocation or release, the result is $\{(k,\mathsf{AInternal})\}$. All other effects on this location map to the empty set.

(iii) In all other cases, the result is $\{e\}$.

The original root of the atom determines which substitution clause applies. In particular, if (i) yields a location local to the caller, the same substitution does not apply (ii) to that location again. A missing argument, an undefined projection, or a type mismatch violates the validity constraint of the substitution. For a set $S$ of effects, let
$$
 \sigma_{\vec v}(S)=\bigcup_{e\in S}\sigma_{\vec v}(e).
$$
This definition corresponds to [`access_substitute_effect`](permission.v#L1554).

**Definition 29 (Full effects).** For a procedure $p$, the following rules inductively define its set of full effects $F(p)$.
$$
 \frac{e\in\mathsf{Local}(p)}{e\in F(p)}
 \quad(\mathrm{Loc})\qquad
 \frac{(q,\vec v)\in\mathsf{Sites}(p)\quad
       e\in F(q)\quad e'\in\sigma_{\vec v}(e)}
      {e'\in F(p)}
 \quad(\mathrm{Call})
$$
Even when the call graph contains cycles, $e\in F(p)$ requires a finite derivation. This relation is `FullUses`. For a module $M$ with visible member set $V$, take all $p\in V$ satisfying $\mathsf{Own}(M,p)$. The union of their sets $F(p)$ gives the full effects of the module. The arguments of each entry point instantiate its own parameters separately.

Let $\vec v$ be the list of quantum argument views of entry procedure $p$. Assume that the views are compatible with the actual layout, have the required types, and are pairwise disjoint. Write $B(\vec v)$ for the set of borrow effects produced by passing these views, and define
$$
 \mathcal E(p,\vec v)=B(\vec v)\cup \sigma_{\vec v}(F(p)).
$$
Borrowed local roots of enclosing scopes remain internal locations. Protecting these roots requires restrictions on borrowing and on the actual views. Prohibitions on named global resources alone do not rule out operations on borrowed roots.

**Definition 30 (Strict summary certificates).** Let $(p_i,S_i)_{i=1}^{n}$ be a finite table of procedures and their effect summaries. We call this table together with its assignment of rows to call sites a strict summary certificate for entry $(p,\vec v)$ if the following conditions hold.

(i) For every transparent row $i$, the local scan is valid and
$$
 \mathsf{Local}(p_i)\subseteq S_i .
$$
In $\mathsf{Sites}(p_i)$, for each occurrence of $(q,\vec u)$, specify a row $j$ such that
$$
 p_j=q,\qquad \sigma_{\vec u}(S_j)\subseteq S_i
$$
and the substitution is valid. We do not require $j<i$.

(ii) Each abstract row $i$ carries a contract $\mathsf{FullUsesCovered}(p_i,S_i)$, meaning $F(p_i)\subseteq S_i$.

(iii) A designated row $i$ satisfies $p_i=p$. The entry arguments and the substitution are valid, and Definition 26 authorizes every effect in $B(\vec v)\cup\sigma_{\vec v}(S_i)$.

All inclusions here require inclusion of the individual effects. Positive coverage as defined in Definition 26 applies only to the final authorization judgment. The corresponding check is [`check_full_uses_root`](permission.v#L2073). The contracts of abstract rows must be supplied separately.

**Definition 31 (Access effects of a computation).** For each finite prefix $\pi$ of Definition 12, let $\mathsf{Use}(\pi)$ be the set of the following effects.

(i) Reads and writes of named fields. An attempt to read an unassigned field also counts as a read.

(ii) Resets, gates, and measurements actually performed, and borrow effects of passing quantum views, including borrowing at the outermost entry point.

(iii) Allocations and releases of local roots in the current procedure frame.

The actual keys and projected regions determine all locations. Pairs of views decompose as in Definition 27. Checking layouts and types, changing local frames, restoring references, and evaluating pure functions have no external access effects in themselves. Write $\operatorname{ext}$ for the operation that retains only named external resources and expands quantum regions into elementary factors according to their actual types.

An entry is **compatible** with the scan if the local scan of every procedure reachable by calls is valid, the entry views agree with the actual layout, and every substitution needed to propagate external effects along call sites is defined and preserves types. This condition also applies to actual procedures described by abstract rows.

**Theorem 11 (Soundness of resource policies).** Let $(p_i,S_i)_{i=1}^n$ be a strict summary certificate. Then for every $i$ we have $F(p_i)\subseteq S_i$. If $(p,S)$ is its entry row and the well-typed entry $(p,\vec v)$ is compatible with the scan, then for every finite prefix $\pi$ of any computation starting at that entry,
$$
 \operatorname{ext}\mathsf{Use}(\pi)
 \ \subseteq\ \operatorname{ext}\mathcal E(p,\vec v)
 \ \subseteq\ \operatorname{ext}\bigl(B(\vec v)\cup\sigma_{\vec v}(S)\bigr).
$$
Every $(k,a)$ in the rightmost set satisfies $\mathsf{Allow}_k(a)$.

**Remark 4.** The first inclusion relates actual accesses to the inductively defined full effects. The second gives an upper bound determined by the finite table. The theorem also applies to finite prefixes of nonterminating computations. It concerns only access kinds and locations, irrespective of the number or order of accesses. For a service given solely by a semantic contract as in Definition 23, the resources it may access must be determined separately from that contract.

## 8 Locality and Indistinguishability

We now study how access permissions constrain a program's denotation. For classical variables, we can consider reads and writes separately. For quantum variables, an operation confined to one subsystem may still yield measurement outcomes correlated with another subsystem.

### 8.1 Classical Variables

Let $C$ be a set of classical field keys. Write $x\equiv_C y$ if the two configuration indices have the same interpretation environment and private blocks and their classical stores agree outside $C$. Let $J_C$ erase these fields and merge equal indices. For any well-typed assignment $d$ to $C$, let $U_d$ replace the contents of $C$ by $d$. Both operations preserve the return value.

**Theorem 12 (Preservation and noninterference for classical variables).** Let $p$ be a closed procedure and $K$ its kernel for fixed arguments. The conditions below range over all computation prefixes on the inputs under consideration, including all calls made in those prefixes.

(i) If $p$ never writes to $C$, every terminating computation preserves the initial contents of each field in $C$, including the unassigned marker.

(ii) If $p$ never reads $C$, then for any $x\equiv_C y$, corresponding paths from $x$ and $y$ either both succeed or both fail. On success they yield the same return value and quantum branch map, and the output indices are still related by $\equiv_C$. In particular, for every quantum input $\rho$,
$$
 J_C\bigl(K(x,\rho)\bigr)=J_C\bigl(K(y,\rho)\bigr).
$$
Thus every return event has the same probability on the two inputs. This case allows writes to fields in $C$ without reading their previous values.

(iii) If $p$ neither reads nor writes $C$, then for every $d$,
$$
 K\circ U_d=U_d\circ K .
$$
This commutation holds path by path. Replacement also preserves failure.

The corresponding negative selectors in Theorem 11 suffice to enforce these restrictions. In particular, if for every $p\to^*q$ the owner of $q$ has a declaration name distinct from $m$, then (i)–(iii) hold for all named classical fields of $m$. Since distinct module objects may share a declaration name, we identify aliases by their storage keys.

### 8.2 Quantum Variables

**Theorem 13 (Locality of quantum subsystems).** Let $H$ be a set of quantum factors that persist throughout the computation and let $V$ consist of the remaining factors. Fix the program, declarations, layout, classical input, references and arguments. Include newly allocated local roots in $V$. Suppose that no reset, gate or measurement acts on $H$ and that no service exempt from these restrictions borrows any factor of $H$. The following statements hold.

(i) For each terminating path $r$ there exists a completely positive map $T_r$ acting only on the visible part $V$ such that, up to a permutation of tensor factors, the branch map of $r$ is $I_H^{\rm map}\otimes T_r$.

(ii) For any joint input states $\rho,\sigma$ satisfying $\operatorname{Tr}_H\rho=\operatorname{Tr}_H\sigma$, the kernel block $K_{xy}$ for each output index $y$ satisfies
$$
 \operatorname{Tr}_H K_{xy}(\rho)
   =\operatorname{Tr}_H K_{xy}(\sigma).
$$
In particular, all return events have equal probabilities on the two inputs. The systems $H$ and $V$ may be arbitrarily entangled.

(iii) If the overall visible operation is trace preserving after the outcome is discarded, the unconditional reduced state of the hidden system remains unchanged. The conclusion need not hold for the conditional state given a particular measurement outcome.

Sufficient conditions for Theorem 13 are that the entry arguments contain no factors of $H$ and that all calls prohibit borrowing, resetting, applying gates to or measuring these factors.

**Remark 5.** This factorization uses the tensor product structure determined by the types in Definitions 7 and 8. For layouts filtered by root, [`LayoutProjection.projection`](semantics/Locality.v#L1860) proves `CoordinateProjectionLaw keep` for every filter `keep : Root -> bool`.

### 8.3 Module Interactions

Let $J$ hide selected classical cells and persistent quantum factors simultaneously. It takes the partial trace over the hidden quantum factors and merges classical outputs that agree on the visible part. The observer's workspace and reference system are visible.

**Theorem 14 (Indistinguishability under adaptive interaction).** Suppose that for every legal completion $\theta$ of the interface, each permitted entry point and each step of the observer satisfy the following conditions.

(i) The visible classical behavior and the corresponding local quantum maps are independent of the hidden classical data.

(ii) The quantum action factors as in Theorem 13(i).

(iii) Service availability and the choice of calls depend only on visible information. Layout and capacity are public.

Then for any initial CQ states satisfying $J(\sigma)=J(\tau)$ and any permitted adaptive strategy $\alpha$, the visible outputs and return records of every finite interaction have the same distribution under the same completion. That is,
$$
 \operatorname{Obs}_{\theta,\alpha}(\sigma)
    =\operatorname{Obs}_{\theta,\alpha}(\tau).
$$
Events defined by countable unions of finite stopping records also have equal probabilities. If the observer has full access to a module whose private space contains hidden data, the conditions must hold for its additional services as well.

**Example 3 (Indirect access).** Consider the [call chain across three modules](module_types.v#L447)
$$
 A.a\ \longrightarrow\ C.c\ \longrightarrow\ B.b .
$$
Both $A.a$ and $C.c$ discard the callee's result and return `unit`. The body of $B.b$ is `CSkip` and its return expression reads its own module's field `secret`. This read belongs to $F(A.a)$ but lies outside $\mathsf{Local}(A.a)$. Consider two normalized inputs. If the field is assigned in the first and unassigned in the second, $A.a$ returns with probability $1$ and $0$, respectively.

## Notation in the Front End

[`reg_type`](typing.v#L242) computes a register type from the quantum declarations and a register expression. [`resolve`](typing.v#L148) computes a view given a `QEnv`, and [`bind_qargs`](typing.v#L213) binds actual views to formal parameters. [`QArgumentsTyped`](typing.v#L554) checks the types of the two argument lists. [`CheckedInstance`](permission.v#L108) also takes explicit root types, argument views and a fresh identifier to check the actual binding. The static access analysis may use [`AFormal`](permission.v#L1520) to represent a formal parameter until the actual view is known at a call site.

In the [syntax](syntax.v), `Proc` and `ModuleObj` represent procedures and modules. A `CoFixpoint` can define mutually recursive objects. The relations $\to^*,\to^+$ correspond to `CallReach` and `CallChain`, respectively. In the [type system](typing.v), `CmdTyped`, `ProcWF`, `ModuleWF` and [`LocalCmdTyped`](typing.v#L561) express the above well-typedness conditions. [Module types](module_types.v) are HB interfaces. Recursive programs have a semantics independently of the finite-budget check in `CheckedInstance` of the [permission system](permission.v).

The [four front-end files](README.md) define the language studied here. In the order of Definition 1, expressions are `EVar`, `ENative`, `EApply`, `EPair`, patterns are `PIgnore`, `PVar`, `PPair`, and registers are `QVar`, `QPair`, `QFst`, `QSnd`. The command constructors in grammar order are `CSkip`, `CAbort`, `CSeq`, `CBlock`, `CDeclare`, `CAssign`, `CSample`, `CIf`, `CWhile`, `CCall`, `CQuantumDeclare`, `CQuantumInit`, `CQuantumApply` and `CMeasure`.

Extending and hiding private storage use the [default private memory model](semantics/Semantics.v#L385). The assumptions on additional services in Definitions 22–24 characterize observability for open interfaces. The [implementation guide](semantics/README.md) identifies the Rocq proofs of the theorems.

## References

[1] G. Barthe, J. Hsu, M. Ying, N. Yu, and L. Zhou. *Relational Proofs for Quantum Programs*. Proc. ACM Program. Lang. 4 (POPL), Article 21, 2020. Section 4.

[2] G. Barthe, M. Gao, T. Wang, and L. Zhou. *Complete Quantum Relational Hoare Logics from Optimal Transport Duality*. LICS, 2025, pp. 884–925. Definition V.2.

[3] G. Barthe, M. Gao, J. K. A. Khan, M. Muis, I. Renison, K. Sakabe, M. Walter, Y. Xu, T. Yu, and L. Zhou. *Complete Relational Logic for Infinite-Dimensional Quantum Programs with Unbounded Assertions*. LICS, 2026, Article 43. Appendix D, Definition 61.

[4] Y. Feng and M. Ying. [Quantum Hoare Logic with Classical Variables](https://arxiv.org/pdf/2008.06812v2#page=8). ACM Transactions on Quantum Computing 2(4), 2021. arXiv:2008.06812v2, Definitions 3.1 and 4.3.

## 9 Proofs

We write $I_H$ for the identity operator on $H$ and $I_H^{\rm map}$ for the identity map on $\mathcal L(H)$. We identify tensor products in different orders by the corresponding permutations of factors.

### 9.1 Proof of Theorem 1

(i) Proceed by induction on the derivation of $\Gamma\vdash e:A$. For a variable, uniqueness of declarations and compatibility of the state with $\Gamma$ imply that $E_x(e)$ belongs to $A$ whenever it is defined. The constant case is immediate. For application, use the induction hypothesis and the type of the native function. For pairing, apply the induction hypothesis to each component. A similar induction applies to patterns. The ignore pattern leaves $x$ unchanged. A variable pattern updates only the slot of the corresponding type. In a pair pattern the target variables are distinct, so writing the first component preserves the location of the second. We may therefore apply the induction hypotheses in sequence. A freshly declared name is absent from the original environment, so all other bindings persist.

Next induct on register expressions. The variable case follows from compatibility of the reference environment. Two subtrees of one root share a leaf exactly when one path is a prefix of the other. Thus the separation condition for pairing is equivalent to disjointness of the elementary factors selected by its components. A projection selects a component of a pair of views or extends the path by one bit. In either case the resulting view has the corresponding component type. Apply this argument to every intermediate view and to the entire list of quantum arguments. On successful resolution, the ordered factors and their complement form a permutation of all factors. The resulting change of computational basis $U_v$ is therefore unitary.

(ii) Let $\mathcal T(X)=\sum_i B_iXB_i^\dagger$. For every reference system $R$, the map $I_R^{\rm map}\otimes\mathcal T$ has operator-sum representation $(I_R\otimes B_i)_i$. Hence $\mathcal T$ is completely positive. Moreover,
$$
 \operatorname{tr}\mathcal T(X)
 =\operatorname{tr}\Bigl(X\sum_i B_i^\dagger B_i\Bigr).
$$
Unitary transformations and the family of all measurement branches satisfy the completeness condition. For initialization, $\langle\psi|\psi\rangle=1$ gives
$$
 \sum_a |a\rangle\langle\psi|\psi\rangle\langle a|=I_{H_t}.
$$
Tensoring with the identity and conjugating by $U_v$ preserve completeness. Allocation uses the isometry $\xi\mapsto |0_t\rangle\otimes\xi$. Release uses the family $(\langle a|\otimes I)_a$ as $a$ ranges over an orthonormal basis of the released system. Thus all these operations preserve the trace.

(iii) For any finite $u,v$, extension prepends one block belonging to $m$ to each of the two lists. Delete the new classical block and use
$$
 \operatorname{Tr}_{\rm new}(|0^v\rangle\langle 0^v|\otimes\rho)=\rho
$$
to recover the original joint state, including all correlations among its subsystems. $\square$

**Reduced states of the two roots in Section 2.4.** In $|\Phi^\pm\rangle\langle\Phi^\pm|$, the partial trace over either qubit sends the cross term $|00\rangle\langle11|$ and its adjoint to zero. Each diagonal term contributes weight $1/2$. Hence each qubit has reduced state $I_2/2$ for either input. Let $H_{\rm ad}$ denote the Hadamard gate. On the joint system we have
$$
 |\Phi^\pm\rangle
 \ \xrightarrow{\mathsf{CNOT}}\
 \frac{|0\rangle\pm|1\rangle}{\sqrt2}\otimes |0\rangle
 \ \xrightarrow{H_{\rm ad}\otimes I}\
 \begin{cases}|00\rangle&(+),\\ |10\rangle&(-).\end{cases}
$$
Thus a measurement of the first qubit distinguishes the two inputs perfectly. $\square$

**Evaluation of the call in Section 2.9.** By Definitions 6 and 9 the argument for $k$ has value 5. The inner updates first set $k$ in the current frame to 6 and then write 6 to $(B,n)$. The view $(r,0)$ refers to $q_0$. In the order $a,q_0,q_1$, the state vectors immediately after allocating $a$ and after applying the gate are, respectively,
$$
 |0\rangle_a|\Phi^+\rangle_{q_0q_1}
   =\frac{|000\rangle+|011\rangle}{\sqrt2}
 \ \xrightarrow{\mathsf{CNOT}_{q_0\to a}}\
 \frac{|000\rangle+|111\rangle}{\sqrt2}.
$$
All these operations act as the identity on the private qubit. In measurement branch $i$, the projection on $a$ is $|i\rangle\langle i|$, giving the joint operator $\rho_{3,i}$. Tracing out $a$ yields $\rho_{4,i}$. Each branch has trace $1/2$ since $\operatorname{tr}\omega=1$. Definition 9(iii) restores the outer $k$, $\eta$ and $L$ while retaining $g'$ and $j_2=1$. Writing the value $i$ of $y$ into the outer $z$ gives $x_{4,i}$. Discarding the private qubit and summing the two branches gives the stated reduced state. $\square$

### 9.2 Proof of Theorem 2

(i) Use simultaneous induction on terminating derivations for commands and procedures. Fix the input and path. The command and outcome index determine the basic rule uniquely. For sequencing, the path constructor determines both subpaths, and the output of the first subderivation is the input of the second. Block exit is a partial function, and the guard determines the conditional branch. The two loop rules are mutually exclusive. Both premises of the continuation rule have strictly smaller derivations. The call target and arguments are unique, and entry, return and assignment of the result are partial functions. Although the premise of the procedure rule has the same path as its conclusion, its derivation has strictly smaller height, so the induction hypothesis applies.

(ii) Fix the input and induct on a bound on the derivation height. At height zero there is no terminating derivation. Among the basic rules, only sampling may yield infinitely many outcomes. For each $l\ge1$,
$$
 \#\{a:\mu(a)\ge 1/l\}\le l,\qquad
 \operatorname{supp}\mu=\bigcup_{l\ge1}\{a:\mu(a)\ge 1/l\}.
$$
Thus sampling has at most countably many outcomes. Each premise of any other rule admits at most countably many continuations, so there are at most countably many paths at each height. Take the union over all heights.

(iii) Strengthen the induction statement for commands as follows. Let $x,y$ denote the entry and exit indices. Then $y$ is compatible with $\Gamma[c]$ and $L_y=L'\mathbin{+\!+}L_x$, where $L'$ contains only roots newly allocated in this frame. All original local slots remain present, $j_y\ge j_x$, and $j_y$ exceeds the identifiers of all live local roots. Theorem 1 and the choice of a fresh root give the basic cases. Sequencing concatenates the prefixes introduced by the two extensions. Exiting a block or a conditional removes exactly the newly introduced roots and slots, retains the latest values of the old slots and preserves the validity of the original references. Each continuing iteration restores the entry typing environment on exit, so the induction hypothesis applies to the remaining loop.

For a procedure $p$, parameter binding produces a state compatible with $\Gamma_p$. The roots referenced by the arguments belong to the entry layout and, by the strengthened induction statement, remain present throughout execution of $c_p$. By $\Gamma_p[c_p]\vdash e_p:A_p$ and Theorem 1, the return value has type $A_p$. Return removes the newly allocated roots and restores the caller's frame and references. Modules with the same name have identical field declarations, so the updated global state is compatible with the caller's declarations. Finally apply Theorem 1 to the receiving pattern. Every basic branch is completely positive and trace nonincreasing, and both properties are closed under composition. $\square$

### 9.3 Proof of Theorem 3

We prove (ii) first, followed by (i) and (iii). For a linear map $T:\mathcal L(H)\to\mathcal L(K)$ choose an orthonormal basis $(|i\rangle)_i$ of $H$ and put
$$
 \Omega=\sum_i |i\rangle\otimes |i\rangle,\qquad
 J(T)=(I_H^{\rm map}\otimes T)(|\Omega\rangle\langle\Omega|).
$$
Since $J(T)_{ij}=T(|i\rangle\langle j|)$, the map $J$ is a linear isomorphism. Complete positivity of $T$ implies $J(T)\ge0$. Conversely, if $J(T)=\sum_k|\xi_k\rangle\langle\xi_k|$, define $B_k:H\to K$ by $\xi_k=\sum_i|i\rangle\otimes B_k|i\rangle$. Comparing blocks yields $T(X)=\sum_k B_kXB_k^\dagger$. Thus the completely positive order coincides with the operator order on Choi matrices.

(ii) For a kernel $K$ and any finite set $F$ of output indices,
$$
 \sum_{y\in F}\|J(K_{xy})\|_1
 =\sum_{y\in F}\operatorname{tr}K_{xy}(I_x)
 =\operatorname{tr}\sum_{y\in F}K_{xy}^*(I_y)
 \le\dim H_x .
$$
Suppose $K^n\sqsubseteq K^{n+1}$. Fix $x,y$ and let $A_n=J(K^n_{xy})$. The sequence $\operatorname{tr} A_n$ is increasing and bounded. For $m\ge n$ we have $\|A_m-A_n\|_1=\operatorname{tr} A_m-\operatorname{tr} A_n$, so $A_n$ converges in trace norm. Since the positive cone is closed, the limit is the supremum. The blockwise limit satisfies every finite-sum inequality of Definition 15. The support of each row lies in the countable union of the supports of its approximants. Hence the limiting kernel is $\bigsqcup_n K^n$. Blocks required to vanish remain zero in the limit. The zero kernel is the least element. Products inherit least elements and suprema componentwise.

(i) Let $\sigma$ be a CQ state. Only indices in $\bigcup_{x\in\operatorname{supp}\sigma}\operatorname{supp} K_{x,-}$ can yield nonzero outputs, so the support is at most countable. The row inequality gives
$$
 \sum_{y\in F}\sum_x\operatorname{tr}K_{xy}(\sigma_x)
 \le\sum_x\operatorname{tr}\sigma_x .
$$
All terms are positive operators. The sums therefore converge blockwise and satisfy the required trace bound. Similarly, for composable kernels $K,L$ and arbitrary finite sets $B,F$,
$$
 \sum_{y\in B}K_{xy}^*
 \Bigl(\sum_{z\in F}L_{yz}^*(I_z)\Bigr)
 \le\sum_{y\in B}K_{xy}^*(I_y)\le I_x .
$$
For a fixed output block, the series of Choi matrices has positive terms. The estimate above uniformly bounds the traces of its finite partial sums, giving absolute convergence in trace norm. Thus $K;L$ is a kernel. The same estimate applies to a triple composition, so both groupings give the same sum. The unit laws follow from the definitions.

(iii) If $K\sqsubseteq K'$ and $L\sqsubseteq L'$, then term by term
$$
 L'_{yz}\circ K'_{xy}-L_{yz}\circ K_{xy}
 =(L'_{yz}-L_{yz})\circ K'_{xy}+L_{yz}\circ(K'_{xy}-K_{xy}) .
$$
The right-hand side is completely positive, proving monotonicity of composition. Let $K^n\uparrow K,\ L^n\uparrow L$. For any finite set $B$, continuity of composition in finite dimensions gives
$$
 \sum_{y\in B}L_{yz}\circ K_{xy}
 =\lim_n\sum_{y\in B}L^n_{yz}\circ K^n_{xy}
 \sqsubseteq\Bigl(\bigsqcup_n(K^n;L^n)\Bigr)_{xz}.
$$
Taking the supremum over $B$ proves one inequality. Monotonicity gives the other. The same argument applies row by row to selection of a fixed input row, composition with a fixed kernel, and merging indices with the same output space. $\square$

### 9.4 Proof of Theorem 4

Let $F$ be a monotone endomap of a partially ordered set with a least element. Suppose increasing countable chains have suprema and $F$ preserves them. Set $a_n=F^n(\bot)$. Monotonicity gives $a_n\sqsubseteq a_{n+1}$. Thus
$$
 F\Bigl(\bigsqcup_n a_n\Bigr)=\bigsqcup_n a_{n+1}=\bigsqcup_n a_n .
$$
If $F(b)\sqsubseteq b$, induction on $n$ gives $a_n\sqsubseteq b$. Hence $\bigsqcup_n a_n$ is the least fixed point of $F$.

We prove continuity of $P\mapsto D_P(c)$ by structural induction on $c$. The kernels of basic commands are independent of $P$. Their row inequalities follow from Theorem 1 and normalization of the sampling distributions. Theorem 3 handles sequencing and blocks. For a conditional, the guard selects at most one branch in each row. A call combines a projection of $P$ with argument evaluation and assignment of the result, both independent of $P$. Hence the call is continuous as well.

Let $W$ be a loop. By the induction hypothesis and Theorem 3, $(P,X)\mapsto\Psi_P(X)$ is jointly continuous. Since the nonzero rows of $F_e$ and $T_e$ are disjoint, $\Psi_P$ maps the kernel space into itself. Fix $P$ and apply the fixed point principle above to obtain the equations in Definition 18. For an increasing chain $P_i$, continuity of finite iteration gives
$$
 D_{\bigsqcup_iP_i}(W)
 =\bigsqcup_n\bigsqcup_i W_{P_i,n}
 =\bigsqcup_k W_{P_k,k}
 =\bigsqcup_i D_{P_i}(W).
$$
The middle equality holds because $W_{P_i,n}\sqsubseteq W_{P_k,k}$ for $k=\max\{i,n\}$.

For each $p$ the preceding result applies to $c_p$. Procedure entry, evaluation of the return expression, partial trace and frame restoration are independent of $P$. Terms that violate the boundary conditions vanish. Hence $\Phi$ preserves the boundary conditions of Definition 16 and is continuous in each component. Applying the fixed point principle again in the product space of Theorem 3 gives the equations of Definition 19 and the asserted leastness. Antisymmetry gives uniqueness of the least solution. $\square$

### 9.5 Proof of Theorem 5

(i) Induct on the unfolding depth $n$. At depth $0$ every procedure call denotes zero, so the command denotes $D_{P^0}(c)$. Suppose the claim holds for $n$. Unfolding a procedure $p$ at depth $n+1$ consists of entry, unfolding the body at depth $n$, and return. By the induction hypothesis its denotation is
$$
 [\mathsf{in}_p]\,;D_{P^n}(c_p)\,;[\mathsf{out}_{p,x}]
 =\Phi(P^n)_p=P^{n+1}_p ,
$$
Here we fix the entry index $x$ and interpret the equality row by row. Evaluating the arguments before this operation and assigning the return value afterwards gives the call clause of (3) for $P^{n+1}$. The other cases follow by structural induction on commands. Both parts of a sequence use the same depth. Blocks and conditionals retain their exit operations. For a loop, the finite approximants agree at every stage and hence have equal suprema.

(ii) Take $P_i=P^i$ in the diagonal chain equality of Section 9.4.

(iii) If $P,Q$ agree on all direct targets of calls in $c$, the call clauses agree blockwise. The same structural induction on $c$ gives $D_P(c)=D_Q(c)$. For a mutually recursive family, equality of the approximants of corresponding procedures at every stage implies equality of their denotations by taking blockwise suprema. $\square$

### 9.6 Proof of Theorem 6

Induction on derivations in Definition 11 shows that the procedure depth of a terminating computation equals the maximum number of occurrences of the procedure rule on any path from the root of its derivation tree to a leaf. The procedure rule increases the depth by one. Sequencing and loop continuation take the maximum of the depths of their two premises. We first prove (8), namely that the indicated path sums converge and
$$
 O_p^{[n]}=P^n_p,\qquad O_c^{[n]}=D_{P^n}(c).
$$
The first equality holds at $n=0$ because every terminating procedure derivation uses the procedure rule at least once. From the first equality at depth $n$ we derive the second equality at the same depth, then prove the first at depth $n+1$.

**Commands.** Proceed by structural induction on $c$. The basic cases follow from Definitions 10 and 17. Every terminating path of a sequence splits uniquely into two consecutive paths. Its procedure depth is the maximum of their depths. Conversely, every composable pair gives exactly one path of the sequence. Grouping by the intermediate index gives
$$
 \begin{aligned}
 (O_{c_1;c_2}^{[n]})_{xz}
 &=\sum_y (O_{c_2}^{[n]})_{yz}\circ (O_{c_1}^{[n]})_{xy}\\
 &=(D_{P^n}(c_1);D_{P^n}(c_2))_{xz}.
 \end{aligned}
$$
All terms are completely positive, and the right-hand side bounds their finite partial sums, so the convergence argument of Section 9.3 applies. A block path uniquely appends the exit operation to the terminating path of its body, yielding $\mathcal S(O_c^{[n]})$. A conditional retains only the branch selected by its guard and performs the same exit operation. For a call, use the first equality at depth $n$ with the evaluated arguments. Group by the configuration index after assignment to the receiving pattern to obtain exactly the call clause of Definition 17. If any partial operation is undefined, the corresponding term vanishes on both sides.

**Loops.** Let $W=\mathsf{while}\ e\ \mathsf{do}\ c\ \mathsf{od}$. Bound the number of guard tests of this occurrence of $W$ by $l$ and denote the resulting sum by $O_W^{[n,l]}$. The bound excludes tests performed inside $c$. Decomposing paths by the first test gives
$$
 \begin{aligned}
 O_W^{[n,0]}&=\mathbf 0,\\
 O_W^{[n,l+1]}&=F_e+T_e\,;\mathcal S(D_{P^n}(c))\,;O_W^{[n,l]} .
 \end{aligned}
$$
Indeed, a false guard ends the computation immediately. A true guard runs $c$ once, exits the scope of that iteration and allows at most $l$ further tests. Here we have used the structural induction hypothesis for $c$. By Definition 18, $O_W^{[n,l]}=W_{P^n,l}$. Every finite set of terminating paths has a common bound on the number of tests, so
$$
 O_W^{[n]}=\bigsqcup_l O_W^{[n,l]}=D_{P^n}(W).
$$

**Procedures.** A procedure derivation of depth at most $n+1$ consists precisely of an entry, a body derivation of depth at most $n$ and a return. Fix $a=(x,\vec a,\vec v)$. If $b=\mathsf{in}_p(a)$ is defined, grouping by the exit index of the body gives
$$
 O_p^{[n+1]}(a;z,w)
 =\sum_y [\mathsf{out}_{p,x}]_{y,(z,w)}\circ (O_{c_p}^{[n]})_{by}
 =\Phi(P^n)_p(a;z,w).
$$
If entry is undefined, both rows vanish. Thus $O_p^{[n+1]}=P^{n+1}_p$, completing the induction.

Every finite set of terminating derivations has a common bound on procedure depth. The full path sum therefore coincides with the supremum of the increasing partial sums above. Theorems 3 and 4 give (7), namely
$$
 O_p=\bigsqcup_n P^n_p=P^\star_p,\qquad
 O_c=\bigsqcup_n D_{P^n}(c)=D_{P^\star}(c).
$$
Both equalities hold blockwise and remain valid after tensoring with the identity map on any finite-dimensional reference system. Summing over input indices gives the result for mixed inputs.

**Modules.** By $\mathsf{Own}(M,p)$, a call to $M.p$ denotes the corresponding procedure component. Induct on the length of the return record. The quantum operation for the empty record is the identity map. The preceding record fixes the next entry point and arguments. Split each extended path into the path for the preceding record and the path of the final call. Group by the configuration index between the calls. Apply the induction hypothesis to the first part and the procedure equality to the last. Theorem 3 gives the composition of the two kernels. $\square$

### 9.7 Proof of Theorem 7 and Example 2

Fix an input $x,\vec a,\vec v,\rho$. By Theorem 2, all return blocks have output space $H_x$. By the row inequality, every finite partial sum of $\mathcal E_{p,E}$ is completely positive and trace-nonincreasing. The argument in Section 9.3 shows that the limit retains both properties. Let $r$ range over terminating computation paths, with $w_r,T_r$ denoting the corresponding return value and branch map, respectively. By Theorem 6,
$$
 \operatorname{tr}\mathcal E_{p,E}(\rho)
 =\sum_r\mathbf1_E(w_r)\operatorname{tr}T_r(\rho)
 \le\operatorname{tr}\rho .
$$
Mutually exclusive events correspond to disjoint sets of paths, so the probability is countably additive. By (8), the sum restricted to paths of procedure depth at most $n$ increases monotonically with $n$ to the series on the right. If $|f|\le B$, then
$$
 \sum_r|f(w_r)|\operatorname{tr}T_r(\rho)\le B\operatorname{tr}\rho .
$$
We may therefore group the terms by return value to obtain the equality for expectations. The least solution in Theorem 4 is unique. Thus once the program and its native parameters are fixed, the input state uniquely determines these probabilities.

In Example 2(i), any derivation of termination would contain a derivation of strictly smaller height for the recursive call, contradicting the well-foundedness of derivation height. The return kernel is therefore zero. For Example 2(ii), we argue by simultaneous induction on the natural number argument $k$ for both the odd and the even procedure. At $k=0$, each returns immediately. At $k+1$, each calls the other on $k$. Thus the unique terminating computation has depth $k+1$, and every step preserves the trace. For Example 2(iii), let the probability of returning at depth at most $n$ on a normalized input be $a_n$. Conditioning on the first sample gives
$$
 a_0=0,\qquad a_{n+1}=\tfrac12+\tfrac12a_n,\qquad a_n=1-2^{-n}.
$$
Hence the probability of returning at exactly depth $n+1$ is $2^{-(n+1)}$. The total return probability is $\sup_n a_n=1$, although $a_n<1$ for every finite depth bound. $\square$

### 9.8 Proof of Theorem 8

Let $x^\circ$ be the configuration index obtained by removing the private blocks from $x$. By induction on the derivations of Definition 11, we show that the terminating computations from $x$ and $x^\circ$ correspond bijectively by path. In corresponding outputs, $b,h$ remain unchanged and the quantum maps are $I_{\rm priv}^{\rm map}\otimes T_r$ and $T_r$, respectively.

Variable lookup, view resolution, guards, sampling distributions, and measurement families are all independent of $b,h$. Thus each elementary rule applies under the same conditions on both sides and yields the same outcome indices. For quantum operations, the private factors lie in the complement of the selected view. Allocation and release act only on the $H_L$ factor, establishing the elementary cases. Entering and leaving a scope preserve the private blocks. The identity
$$
 (I_{\rm priv}^{\rm map}\otimes U)\circ(I_{\rm priv}^{\rm map}\otimes T)
 =I_{\rm priv}^{\rm map}\otimes(U\circ T)
$$
together with the induction hypothesis gives the result for sequencing, blocks, conditionals, loops, and procedure calls.

Every joint operator can be written as $\sum_i A_i\otimes B_i$. Taking the partial trace for $A_i\otimes B_i$ yields $\operatorname{tr}(A_i)T(B_i)$ on both sides of the claimed equality. The general case follows by linearity. Tensoring with the identity map and taking the partial trace are continuous in finite dimensions. Summing over paths therefore gives the result for each output block and event. Applying the equality only to the newly added private blocks and then invoking Theorem 1(iii) proves the assertion for extensions. $\square$

### 9.9 Proof of Theorem 9

(i) Fix a completion $\theta$. If $A\subseteq B$, every strategy legal under $A$ remains legal under $B$. Induction on the number of calls shows that the observation is unchanged, since both the choice after each history and the corresponding call kernel remain unchanged. Thus $\sim_{\theta,B}$ is contained in $\sim_{\theta,A}$.

(ii) Consider a module with a private classical bit $b$. Suppose its only known entry point is a procedure that preserves the state and always returns the unique value of $\mathsf{unit}$. Let $\sigma_0,\sigma_1$ be normalized states that agree everywhere except at $b$, where their values are $0,1$, respectively. Every finite interaction using only the known entry point yields identical visible outputs. Choose a completion providing an additional read-only service that returns $b$ and preserves the entire store and quantum state. This service satisfies Definition 23. The only classical cell it may read is $b$, and its quantum operation is the identity map. For $i=0,1$, a single call to the service on $\sigma_i$ returns $1$ with probability exactly $i$. This distinguishes the two states perfectly. If $b$ is a named field, an actual procedure that reads it and is absent from the interface gives the same example.

(iii) Let $R=\{q:p\to^* q\}$. We prove by induction on $n$ that
$$
 P^n_{\theta,q}=P^n_{\theta',q}\qquad(q\in R).
$$
Both sides are zero for $n=0$. Since $R$ is closed under direct calls, the induction hypothesis and Theorem 5 give the same interpretation of each $c_q$ in the two environments. The entry and return operations also agree, so the claim holds for $n+1$. Taking suprema yields the desired equality. Now suppose the only specification of a procedure parameter is that it returns a Boolean. Choose two implementations, one always returning true and the other always returning false. A caller that simply returns the result of this procedure then has different return distributions in the two completions. Theorem 4 ensures uniqueness of the denotation within each completion. $\square$

### 9.10 Proof of Theorem 10

Structural induction on the finite command tree of a procedure body shows that every call node executed in procedure $u$ yields an edge $u\to v$. Indeed, elementary commands contain no calls. A call site in a sequence occurs in one of its two parts, a call site in a block or loop occurs in its body, and an executed call site in a conditional occurs in the selected branch. A call command itself specifies a unique actual procedure $v$. Thus induction on the prefix length shows that the stack of active procedures forms a path starting at $p$. Procedure entry appends an edge to the path, and return removes the last edge. All other steps leave the path unchanged.

Consequently, if $1\le i\le n$, then
$$
 p\to^+p_i,\qquad p\to^* p_{i-1}\to p_i .
$$
Applying the three conditions in Definition 25 to $p\to p_1$ and the two relations above, respectively, gives the corresponding authorizations. This argument also covers the case $p_i=p$. If $\mathsf{Audit}(p)$ holds, then every $p_i\to^*u\to v$ gives $p\to^*u\to v$, hence $R(u,v)$. Thus $\mathsf{Audit}(p_i)$ holds. If $q$ is the target of the first cross-module call, all preceding procedures have owner $o_p$. This gives precisely $\mathsf{External}(p,o_q,q)$, and $\mathsf{Covers}(p,K)$ then yields $K(o_q,q)$. $\square$

### 9.11 Proof of Theorem 11

**(i) Upper bounds from summaries.** By induction on the height of a derivation of $e\in F(q)$, we prove that whenever $p_i=q$ for a row $i$, we have $e\in S_i$. Definition 30(ii) settles the case of an abstract row. Suppose $i$ is transparent. If the last rule is (Loc), then $e\in\mathsf{Local}(p_i)\subseteq S_i$. If it is (Call), there exist $(q',\vec u)\in\mathsf{Sites}(p_i)$ and $e'\in F(q')$ such that $e\in\sigma_{\vec u}(e')$. By Definition 30(i), the corresponding row $j$ satisfies $p_j=q'$. Applying the induction hypothesis to $e'\in F(q')$ gives
$$
 e\in\sigma_{\vec u}(e')\subseteq\sigma_{\vec u}(S_j)\subseteq S_i .
$$
The derivation height decreases strictly, so this argument permits cycles in the table and multiple rows for the same procedure. Applying monotonicity of substitution to the entry row and taking the union with $B(\vec v)$ gives the second inclusion in the theorem. By Definition 30(iii), each effect in the substituted entry summary is authorized. Positive coverage extends recursively to every leaf. Any negative selector overlapping a leaf would also overlap the original region. Thus expansion into elementary factors preserves $\mathsf{Allow}_k$.

**(ii) View substitution.** For each active frame, let $\nu$ interpret the symbolic roots produced by the scan as actual views. Parameters are interpreted by position, global roots by module declaration name and field name, and each local symbol by the fresh root allocated by that instance of the declaration in the current frame. The same symbol may have different interpretations at different recursion depths or in different iterations. A classical declaration introduces a local slot after evaluation, and scope exit removes the new slots. An unassigned local slot still occupies its original position. Hence the scan and the execution assign the same local or global location to each classical variable.

For a quantum view $v$, let $\pi_w$ denote projection along path $w$. Whenever the relevant projections are defined,
$$
 \nu(\pi_w(v))=\pi_w(\nu(v)).
$$
Indeed, for a one-bit path, projection of a pair of views selects the corresponding component, and projection of a region appends the bit to the original path. By Definition 28, interpreting a formal root amounts to applying the accumulated path to the corresponding argument. Induction on the length of $w$ proves the equality. Pairing combines the components in order, and the disjointness check merely restricts the domain of resolution. Thus induction on register expressions shows that the interpreted scan view and the actual view obtained by successful resolution have the same ordered factors. If substitution yields a pair of views, apply this conclusion to each component.

If substitution makes a parameter refer to a root local to the caller, that root was disjoint from every existing root at allocation. No substitution in an enclosing frame can therefore turn it into a named global root. When substitution proceeds outward from the frame that owns this root, Definition 28(ii) hides its local effects without losing any named external factor. Formal roots still require further substitution by (i).

**(iii) Computation prefixes.** We prove the first inclusion by induction on the length of $\pi$. We maintain the correspondence in (ii) and retain the call site of each active callee frame. The entry borrow effects already belong to $B(\vec v)$. Consider one additional step.

Part (ii) determines the read effects of variable evaluation, including attempts to read unassigned fields. All reads in applications and pairs come from subterms already evaluated. Each write to a pattern comes from the corresponding subpattern. This accounts for classical accesses in declarations, assignments, sampling, initialization, unitary transformations, and measurement. Part (ii) identifies the actual regions on which quantum operations act. Allocation and release involve only local roots. Skip, abort, and continuation scheduling generate no external accesses. Sequences and blocks use the scans of their respective subcommands. For conditionals and loops, the union of the scanned effects includes the effects of each guard evaluation and each execution of the selected subtree. Exiting each loop iteration restores the original scope.

At a call, argument evaluation, quantum borrowing, and writing the return value contribute to the caller's local effects. Evaluation of the return expression precedes restoration of the caller, so its reads contribute to the callee's local effects. Thus (Loc) accounts for each new external access in the current frame. Apply (Call) successively to the saved call sites in reverse order along the active stack, then substitute the entry views. By (ii), expanding the resulting effects covers every named external factor of the access. The active stack of every finite prefix is finite. Hence the derivation is finite even when procedures are recursive or the computation fails partway through. $\square$

### 9.12 Proof of Theorem 12

(i) By Definitions 6, 9, and 10, an assignment, a sampling or measurement command, or a procedure return can change the value at a key in $C$ only if its destination pattern targets that key. Restoring a call frame preserves the latest global store. Under the prohibition on writes, induction on prefix length therefore gives $g_y|_C=g_x|_C$, where $y$ is any reachable configuration index.

(ii) Extend $\equiv_C$ to configurations by requiring the same control position and stack structure on both sides and imposing $\equiv_C$ on the configuration indices saved in corresponding frames. If $x\equiv_C y$ and execution does not read $C$, corresponding variables either have equal values or are both undefined. Thus expressions, guards, and the parameters determining sampling, unitary transformations, and measurements agree. For the same outcome index, the two sides perform the same quantum operation. Writing to $C$ requires no read of the old value. Writes to other slots store the same value on both sides. View checks, the choice of fresh roots, and entry and exit operations all preserve this relation.

Induction on prefix length now gives a unique corresponding path on the other side for every computation path, with simultaneous failure whenever failure occurs. At termination, the return expressions have the same value, the output indices still satisfy $\equiv_C$, and the quantum branch maps agree. Summing over paths that project to the same visible part gives
$$
 J_C\bigl(K(x,\rho)\bigr)=J_C\bigl(K(y,\rho)\bigr).
$$
Since $J_C$ preserves return values and traces, the probability of every return event is the same on both sides.

(iii) Take $y=U_d(x)$. By (ii), the two sides have the same terminating paths, and their outputs agree outside $C$. By (i), the output starting from $y$ agrees on $C$ with $d$. Thus $K\circ U_d=U_d\circ K$, and whether a path fails is unchanged.

Finally, classical parameters are passed by value, and the current procedure can access named fields only through the declaration name of its owning module. By Theorem 10, if no owner of any procedure reachable by calls has declaration name $m$, then no active frame can read or write the named classical fields of $m$. We can therefore apply (i)–(iii) simultaneously to this set of fields. $\square$

### 9.13 Proof of Theorem 13

(i) In each intermediate layout, place the factors of $H$ first in a fixed order, preserving the relative order of the remaining factors. Classical operations act as the identity on the quantum system. By hypothesis, each quantum operation in Definition 8 selects factors from the system visible at that point. Take any simple tensor $\xi\otimes\eta$, where $\xi$ belongs to the hidden system. Extracting the selected factors by $U_v$, applying the local operator, and undoing the permutation gives $\xi\otimes B\eta$ for some $B$ independent of $\xi$. Simple tensors span the joint space, so every extended Kraus operator has the form $I_H\otimes B$. Allocation and release affect only visible local roots. Procedure entry changes only bindings, and return releases only roots added by the procedure body. Composition along the path therefore gives $I_H^{\rm map}\otimes T_r$ with $T_r$ completely positive.

(ii) In any orthonormal basis of $H$, write $\rho=\sum_{i,j}|i\rangle\langle j|\otimes X_{ij}$. Then
$$
 \operatorname{Tr}_H\bigl[(I_H^{\rm map}\otimes T_r)(\rho)\bigr]
 =\sum_i T_r(X_{ii})=T_r(\operatorname{Tr}_H\rho).
$$
Both inputs have the same configuration index, so we may sum over the same set of paths, including those of branch probability zero. By Theorem 6, for each $y$ we have $\operatorname{Tr}_H K_{xy}(\rho)=\operatorname{Tr}_H K_{xy}(\sigma)$. Taking traces and summing over a return event gives equality of probabilities.

(iii) If the overall operation on the visible system preserves the trace after the outcome is discarded, then for every $i,j$,
$$
 \sum_r\operatorname{tr}T_r(X_{ij})=\operatorname{tr}X_{ij}.
$$
The two sides are the entries at position $i,j$ of the reduced states of the hidden system at output and input, respectively. Hence these reduced states agree. Now take the joint state $(|00\rangle+|11\rangle)/\sqrt2$ and measure the visible qubit in the computational basis. If we retain only outcome $0$, the unnormalized state of the hidden qubit is $|0\rangle\langle0|/2$ and its conditional state is $|0\rangle\langle0|$, whereas its original reduced state was $I/2$. $\square$

### 9.14 Proof of Theorem 14

Fix a valid completion $\theta$ and an authorized strategy $\alpha$. Given a visible history $s$, let $K_{s,a}$ be the branch kernel for the visible result $a$ of the next choice and its execution. Stopping also counts as a visible result. We claim that there exists a kernel $\overline K_{s,a}$ on the visible system such that
$$
 J\circ K_{s,a}=\overline K_{s,a}\circ J .
$$
Indeed, by conditions (i) and (iii), input indices with the same visible part induce the same choice rule and visible operations. By condition (ii) and the partial trace identity of Theorem 13, the equality holds for each quantum branch. Merging outputs with the same visible part and result $a$ proves the claim. This operation retains both the observer's workspace and the reference system.

Write $\sigma_s,\tau_s$ for the unnormalized CQ states obtained when the two initial states respectively yield history $s$. By hypothesis, the empty history satisfies $J(\sigma)=J(\tau)$. If $J(\sigma_s)=J(\tau_s)$, then
$$
 J(\sigma_{sa})
 =\overline K_{s,a}(J(\sigma_s))
 =\overline K_{s,a}(J(\tau_s))
 =J(\tau_{sa}).
$$
Induction on the length of the history gives $\operatorname{Obs}_{\theta,\alpha}(\sigma)=\operatorname{Obs}_{\theta,\alpha}(\tau)$. Taking traces shows that each history has the same probability in both cases, without any need to condition on histories of probability zero. Finite stopping histories are pairwise disjoint, so countable additivity gives the result for events. If overlapping prefixes describe a stopping event, it suffices to keep only the prefixes at which the stopping condition first holds. The service that reads the private bit in Theorem 9(ii) violates condition (i) of the present theorem. Thus for full module access the hypotheses must also cover the additional services. $\square$

**Verification of Example 3.** By Definition 27, the read of `secret` in the return expression of $B.b$ belongs to $\mathsf{Local}(B.b)$ and lies outside $\mathsf{Local}(A.a)$. One application of (Loc) followed by two applications of (Call) shows that this read belongs to $F(A.a)$. By Definition 9, after $B.b$ executes $\mathsf{skip}$ it must read `secret` before $C.c$ can discard the return value. If the field holds a natural number, both calls terminate and the quantum operation is the identity. Thus on a normalized input the return probability of $A.a$ is $1$. If the field is unassigned, $B.b$ has no derivation of termination, so the return probability of $A.a$ is $0$. $\square$

### 9.15 Proof of Proposition 1

(i) We first establish the property for a single transition. Given $\xi,x$, each available outcome index $i$ determines the next control position $\xi_i$, configuration index $x_i$, and quantum operation $T_i$. If execution has already terminated or failed, $\xi,x$ also determine that status. We consider the cases in turn.

For classical operations, $\Gamma$ and $\ell$ determine the address denoted by a name, and $g,\ell$ determine the value read or the marker for an unassigned slot. By Definition 6, these data and the current instruction determine the evaluation of expressions, pattern writes, guards, and sampling distributions. They therefore also determine the support of a sampling distribution. Once $i$ is selected, the map is $\mu(i)\mathsf{id}$.

For quantum operations, $\eta$ and $L$ determine the register views, types, and disjointness, and $h,L$ determine their positions in the joint space. By Definition 8, this fixes the map for a selected measurement outcome as well as the maps of gates and initializations that do not branch. Computing these maps requires no prior determination of the measurement outcome probabilities. For a given input $\rho$, the probability mass is precisely $\operatorname{tr}T_i(\rho)$. Allocation uses the current $j$ for the fresh root. The declared type determines the state added. The current layout and the entry layout saved on the stack determine the factors to release.

For calls and other control constructs, $\chi,\Gamma,\kappa$ determine the remaining commands, which procedure to enter, and how to handle its result. By Definition 9, entry, local scope exit, and procedure return use only the current configuration index, saved entry information, and evaluated values. Each step acts only on the current joint state. These program steps leave $b,h$ unchanged. When a service of Definition 23 runs at an interface, the fixed completion specifies its kernel. The state already contains the private information the service may read. In this case the visible result and output index of the service distinguish branches. For a potentially diverging service we consider only its returning branches here.

Thus two configurations sharing $\xi,x$ have the same one-step rules. We argue by induction on the number of subsequent steps. The empty path yields the identity map. Each additional step composes the corresponding $T_i$ after the previous map. Along any finite path $r$, identical input indices therefore yield the same output index and the same map $T_r$, or fail at the same point. Applying the map to the same $\rho$ gives the same output state and trace. This induction places no bound on the recursion depth that execution may reach.

(ii) Fix an input index $x$ and a continuation path $r$. By (i), for every prefix with $x_\nu=x$ the quantum operation along this path is the same linear map $T_{x,r}$. Take the zero map if there is no corresponding output along the path. Then
$$
 \sum_{\nu:\,x_\nu=x}T_{x,r}(\rho_\nu)
    =T_{x,r}\left(\sum_{\nu:\,x_\nu=x}\rho_\nu\right)
    =T_{x,r}(\sigma_x).
$$
The states on the left already incorporate the probabilities of their respective prefixes, and mutual exclusivity prevents double counting. Since the trace norm of a positive operator equals its trace, the assumed mass bound ensures convergence of the input series in trace norm. Once the configuration index is fixed, the operator space is finite-dimensional, so the map commutes with the sum. Summing over all input terms yielding the same output index gives the blockwise equality for any finite continuation path.

Finally, consider all continuation paths that terminate normally within $N$ steps of the current position. At each step the sum of the branch traces is at most the input trace, so these terminating paths have total mass at most 1. As $N$ increases, each output block forms an increasing sequence of positive operators with bounded trace. By the convergence argument of Section 9.3, its limit is precisely the sum over all finite terminating paths. The sums for the two input families agree at every level, so the limits agree as well. By Theorem 6, at command and procedure boundaries this limit is also the corresponding denotation. The argument applies equally to $\mathsf{id}_R\otimes T_{x,r}$. $\square$

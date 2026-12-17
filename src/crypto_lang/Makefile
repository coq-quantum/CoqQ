JOBS ?= 8
ROCQ ?= rocq
export PATH := $(CURDIR)/tools:$(PATH)
unexport COQPATH ROCQPATH COQ_ELPI_ATTRIBUTES

FRONT = syntax typing permission module_types
SEM = Kernels Execution Denotations Locality Semantics
UNITS = $(addprefix quantum.crypto_lang.,$(FRONT)) $(addprefix quantum.crypto_lang.semantics.,$(SEM))

.PHONY: all check
all:
	dune build --root ../.. -j $(JOBS) --cache disabled src/crypto_lang/semantics/Semantics.vo

check: all
	$(ROCQ) check -silent -R ../../_build/default/src quantum $(foreach unit,$(UNITS),-norec $(unit))

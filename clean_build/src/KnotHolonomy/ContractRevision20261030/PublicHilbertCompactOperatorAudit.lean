import EllipticPdes.Fredholm.CompactOperator

/-!
Audit of only the public Hilbert compact-operator directions needed by
the actual original whole-graph compact-difference caller.

Upstream: Alejandro Soto Franco, EllipticPDE, Apache-2.0.
Commit: 0ccb4cf910ea8f14c63247869d2f640203e03a4f.
Path: lean/EllipticPdes/Fredholm/CompactOperator.lean.
SHA256: b2e3a34d0e8d34fe93fd0772b8b2ed889103d0c43ddf58f8ce583ed8e7cf86bc.

The public source is unmodified and restored from the exact pin. This
file neither redefines its theorems nor asserts a first Fredholm theorem
for the original reference operator. SOURCE_ONLY until its matching
kernel-on receipt confirms all printed axiom dependencies.
-/
set_option autoImplicit false
set_option debug.skipKernelTC false

#print axioms IsCompactOperator.finiteDimensional_ker_one_sub
#print axioms IsCompactOperator.isClosed_range_one_sub
#print axioms IsCompactOperator.adjoint
#print axioms ContinuousLinearMap.range_eq_orthogonal_ker_adjoint
#print axioms IsCompactOperator.finrank_ker_one_sub_adjoint_eq
#print axioms IsCompactOperator.fredholm_alternative

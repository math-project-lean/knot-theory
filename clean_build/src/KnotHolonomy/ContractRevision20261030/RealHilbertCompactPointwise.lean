import KnotHolonomy.ContractRevision20261030.RealHilbertCompactDifference

/-!
SOURCE_ONLY until a matching kernel-on receipt exists.
A pointwise compact-difference wrapper for the same real Hilbert maps.
It changes no carrier, norm, Fredholm premise or index conclusion.
Its sole purpose is to avoid expanding coerced CLM subtraction in the
large dependent actual caller. No first reference Fredholm is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261030.RealHilbertCompactPointwise
open KnotHolonomy.ContractRevision20261030.RealHilbertCompactDifference
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem realHilbert_fredholm_index_of_compact_pointwise_difference
    (T T0 : X →L[ℝ] Y) (h0 : T0.IsFredholm)
    (hcompact : IsCompactOperator (fun x => T x - T0 x)) :
    T.IsFredholm ∧ T.index = T0.index :=
  realHilbert_fredholm_index_of_compact_difference T T0 h0 hcompact

#print axioms realHilbert_fredholm_index_of_compact_pointwise_difference
end KnotHolonomy.ContractRevision20261030.RealHilbertCompactPointwise
end

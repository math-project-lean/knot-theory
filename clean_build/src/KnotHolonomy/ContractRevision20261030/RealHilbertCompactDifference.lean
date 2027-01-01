import KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer

/-!
SOURCE_ONLY until a matching kernel-on receipt exists.

Keep the addition/subtraction identity in abstract Hilbert carriers before
specializing to the original dependent physical graph. This is only the
compact-difference direction used by that caller. The first Fredholm
obligation is not supplied here, and no expected index is assigned.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261030.RealHilbertCompactDifference
open KnotHolonomy.ContractRevision20261030.RealHilbertCompactFredholmTransfer

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem realHilbert_fredholm_index_of_compact_difference
    (T T0 : X →L[ℝ] Y) (h0 : T0.IsFredholm)
    (hcompact : IsCompactOperator (T-T0)) :
    T.IsFredholm ∧ T.index = T0.index := by
  have h := realHilbert_fredholm_add_compact_index T0 (T-T0) h0 hcompact
  have heq : T0+(T-T0) = T := by abel
  rwa [heq] at h

theorem realHilbert_index_relation_iff_of_compact_difference
    (T T0 : X →L[ℝ] Y) (hcompact : IsCompactOperator (T-T0)) (i : ℤ) :
    (T.IsFredholm ∧ T.index = i) ↔ (T0.IsFredholm ∧ T0.index = i) := by
  constructor
  · rintro ⟨hT, hi⟩
    have hneg : IsCompactOperator (-(T-T0) : X →L[ℝ] Y) := hcompact.neg
    have hback : IsCompactOperator (T0-T) := by simpa only [neg_sub] using hneg
    obtain ⟨h0, hindex⟩ := realHilbert_fredholm_index_of_compact_difference T0 T hT hback
    exact ⟨h0, hindex.trans hi⟩
  · rintro ⟨h0, hi⟩
    obtain ⟨hT, hindex⟩ := realHilbert_fredholm_index_of_compact_difference T T0 h0 hcompact
    exact ⟨hT, hindex.trans hi⟩

#print axioms realHilbert_fredholm_index_of_compact_difference
#print axioms realHilbert_index_relation_iff_of_compact_difference
end KnotHolonomy.ContractRevision20261030.RealHilbertCompactDifference
end

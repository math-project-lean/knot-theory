import AD031023IteratedBoundaryV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem iterated_cycle_witness (P : SubdivisionPacket K hK) (n N : ℕ)
    (c : (chains K).X (n+1)) (hc : ((chains K).d (n+1) n).hom c = 0) :
    ((chains K).d (n+1) n).hom (sdIter K hK (n+1) N c) = 0 ∧
    c - sdIter K hK (n+1) N c =
      ((chains K).d (n+2) (n+1)).hom (prismIter K hK (n+1) N c) := by
  constructor
  · rw [sdIter_boundary,hc,sdIter_zero]
  · have h := prismIter_boundary K hK P n N c
    simpa only [hc,prismIter,sdIter_zero,map_zero,Finset.sum_const_zero,add_zero] using h.symm

theorem prismIter_zero_boundary (P : SubdivisionPacket K hK) (N : ℕ)
    (c : (chains K).X 0) :
    ((chains K).d 1 0).hom (prismIter K hK 0 N c) = c - sdIter K hK 0 N c := by
  induction N with
  | zero => simp [prismIter,sdIter]
  | succ N ih =>
    have h := ConcreteCategory.congr_hom P.unaugmented (sdIter K hK 0 N c)
    change ((chains K).d 1 0).hom ((prismX K hK 0).hom (sdIter K hK 0 N c)) =
      sdIter K hK 0 N c - (subdivisionX K hK 0).hom (sdIter K hK 0 N c) at h
    have he : sdIter K hK 0 (N+1) c = (subdivisionX K hK 0).hom (sdIter K hK 0 N c) :=
      Function.iterate_succ_apply' _ _ _
    simp only [prismIter,Finset.sum_range_succ,map_add] at ih ⊢
    rw [ih,h,he]
    abel
#print axioms iterated_cycle_witness
#print axioms prismIter_zero_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023

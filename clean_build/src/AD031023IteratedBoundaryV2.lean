import AD031023IteratedSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem sdIter_boundary (p q N : ℕ) (c : (chains K).X p) :
    ((chains K).d p q).hom (sdIter K hK p N c) =
      sdIter K hK q N (((chains K).d p q).hom c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sdIter,Function.iterate_succ_apply'] at ih ⊢
    rw [← ih]
    exact ConcreteCategory.congr_hom (subdivision_comm K hK p q) _

theorem sdIter_zero (n N : ℕ) : sdIter K hK n N 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sdIter,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,map_zero]

theorem prismIter_boundary (P : SubdivisionPacket K hK) (n N : ℕ)
    (c : (chains K).X (n+1)) :
    ((chains K).d (n+2) (n+1)).hom (prismIter K hK (n+1) N c) +
      prismIter K hK n N (((chains K).d (n+1) n).hom c) =
        c - sdIter K hK (n+1) N c := by
  induction N with
  | zero => simp [prismIter,sdIter]
  | succ N ih =>
    have h := ConcreteCategory.congr_hom (P.boundary n) (sdIter K hK (n+1) N c)
    change (prismX K hK n).hom (((chains K).d (n+1) n).hom (sdIter K hK (n+1) N c)) +
      ((chains K).d (n+2) (n+1)).hom ((prismX K hK (n+1)).hom (sdIter K hK (n+1) N c)) =
        sdIter K hK (n+1) N c - (subdivisionX K hK (n+1)).hom (sdIter K hK (n+1) N c) at h
    rw [sdIter_boundary] at h
    simp only [prismIter,Finset.sum_range_succ,map_add] at ih ⊢
    have he : sdIter K hK (n+1) (N+1) c =
        (subdivisionX K hK (n+1)).hom (sdIter K hK (n+1) N c) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    calc
      _ = (((chains K).d (n+2) (n+1)).hom (∑ i ∈ Finset.range N, (prismX K hK (n+1)).hom (sdIter K hK (n+1) i c)) +
        ∑ i ∈ Finset.range N, (prismX K hK n).hom (sdIter K hK n i (((chains K).d (n+1) n).hom c))) +
        ((prismX K hK n).hom (sdIter K hK n N (((chains K).d (n+1) n).hom c)) +
        ((chains K).d (n+2) (n+1)).hom ((prismX K hK (n+1)).hom (sdIter K hK (n+1) N c))) := by abel
      _ = _ := by rw [ih,h]; abel
#print axioms sdIter_boundary
#print axioms prismIter_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023

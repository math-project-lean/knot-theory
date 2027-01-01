import PD071056SignedCohomologyRowV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

private theorem exactRowZero {S : ShortComplex (ModuleCat.{0} ℚ)} (_h : S.Exact) : S.f ≫ S.g = 0 := S.zero

theorem supportDifference_boundary_zero {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ) :
    supportCohomologyDifference K L q ≫ supportCohomologyBoundary K L cK cL q = 0 := by
  have hz := exactRowZero ((dualSupportRow_shortExact K L).homology_exact₃ q (q+1) rfl)
  calc
    _ = (dualSupportMiddleIso K L q).inv ≫
        (HomologicalComplex.homologyMap (dualSupportRow K L).g q ≫
          (dualSupportRow_shortExact K L).δ q (q+1) rfl) ≫
        (supportIntersectionComparisonIso K L cK cL (q+1)).inv := by
      unfold supportCohomologyDifference supportCohomologyBoundary
      rw [← dualSupportMiddle_second]
      simp only [Category.assoc]
    _ = 0 := by rw [hz,zero_comp,comp_zero]

theorem supportBoundary_diagonal_zero {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) (q : ℕ) :
    supportCohomologyBoundary K L cK cL q ≫ supportCohomologyDiagonal K L (q+1) = 0 := by
  let I := supportIntersectionComparisonIso K L cK cL (q+1)
  have hz := exactRowZero ((dualSupportRow_shortExact K L).homology_exact₁ q (q+1) rfl)
  calc
    _ = (dualSupportRow_shortExact K L).δ q (q+1) rfl ≫
        HomologicalComplex.homologyMap (dualSupportRow K L).f (q+1) ≫
        (dualSupportMiddleIso K L (q+1)).hom := by
      unfold supportCohomologyBoundary supportCohomologyDiagonal
      rw [← dualSupportMiddle_first]
      change (_ ≫ I.inv) ≫ I.hom ≫ _ = _
      rw [Category.assoc,← Category.assoc I.inv I.hom,Iso.inv_hom_id,Category.id_comp]
    _ = 0 := by rw [← Category.assoc,hz,zero_comp]

/-- Genuine unaugmented degree-zero endpoint: there is no incoming degree in up ℕ. -/
theorem supportCohomologyDiagonal_zero_mono {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (cK : IsClosed K) (cL : IsClosed L) :
    Mono (supportCohomologyDiagonal K L 0) := by
  let : Mono ((dualSupportRow K L).f.f 0) := (dualSupportRow_degree_shortExact K L 0).mono_f
  let : Mono (HomologicalComplex.homologyMap (dualSupportRow K L).f 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (dualSupportRow K L).f 0 (by
      intro i h
      change i+1=0 at h
      exact Nat.succ_ne_zero i h)
  let := supportIntersectionComparison_isIso K L cK cL 0
  unfold supportCohomologyDiagonal
  rw [← dualSupportMiddle_first]
  infer_instance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

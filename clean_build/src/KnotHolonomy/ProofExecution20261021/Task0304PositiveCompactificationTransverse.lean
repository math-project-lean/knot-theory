import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Geometry.OrientedSphereChart
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Transversality of the compactified physical positive vector

The physical carrier, charts and positive vector are unchanged. The injective
ambient differential preserves transversality; no metric preservation or
boundary identification is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261021.Task0304PositiveCompactificationTransverse

open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Geometry

/-- The transported physical positive vector is transverse at every carrier point. -/
theorem positive_compactification_transverse (m : ℕ) (hm : 0 < m) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    ∀ (p : PositiveCarrier m hm) (v : TangentSpace (𝓡∂ 2) p),
      fderiv ℝ OrientedSphereChart.ambientMap p.val (positiveUnitNormal m hm p) ≠
        mvfderiv (𝓡∂ 2)
          (fun q : PositiveCarrier m hm => OrientedSphereChart.ambientMap q.val) p v := by
  let := positiveChartedSpace m hm
  let := positive_isManifold m hm
  intro p v h
  let inc : PositiveCarrier m hm → OrientedSphereChart.R3 := fun q => q.val
  let A : OrientedSphereChart.R3 → OrientedSphereChart.E4 :=
    OrientedSphereChart.ambientMap
  have hinc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, OrientedSphereChart.R3) ∞ inc :=
    (positiveInclusion_isSmoothEmbedding m hm).contMDiff
  have hA : ContMDiff 𝓘(ℝ, OrientedSphereChart.R3)
      𝓘(ℝ, OrientedSphereChart.E4) ∞ A :=
    OrientedSphereChart.ambientMap_contDiff.contMDiff
  have hchain :
      mvfderiv (𝓡∂ 2) (A ∘ inc) p v =
        fderiv ℝ A p.val (mvfderiv (𝓡∂ 2) inc p v) := by
    rw [mvfderiv_comp_apply
      (I := 𝓘(ℝ, OrientedSphereChart.R3)) (I' := 𝓡∂ 2) p
      (hA.mdifferentiableAt (by simp)) (hinc.mdifferentiableAt (by simp)) v,
      mvfderiv_eq_fderiv]
    rfl
  change fderiv ℝ A p.val (positiveUnitNormal m hm p) =
    mvfderiv (𝓡∂ 2) (A ∘ inc) p v at h
  have heq : positiveUnitNormal m hm p =
      mvfderiv (𝓡∂ 2) (fun q : PositiveCarrier m hm => q.val) p v :=
    OrientedSphereChart.ambientMap_fderiv_injective p.val (h.trans hchain)
  have horth := positiveUnitNormal_native_orthogonal m hm p v
  rw [← heq] at horth
  exact one_ne_zero ((positiveUnitNormal_unit m hm p).symm.trans horth)

end KnotHolonomy.ProofExecution20261021.Task0304PositiveCompactificationTransverse

import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame

noncomputable section
open Set Filter Function Bundle Manifold Module
open scoped Topology ContDiff Manifold BigOperators Bundle Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open scoped Classical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113


namespace KnotHolonomy.ProofExecution20261113.OriginalSignedMetricVolumeDetectsTheActualOrientation

universe u

theorem signed_metric_volume_detects_the_actual_orientation :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p),
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    ASDGeometry.orientationForm S.completion p w =
      ASDGeometry.orientationForm S.completion p (ASDGeometry.tangentFrame S.completion p) * M.det ∧
    (0 < V * M.det ↔ 0 < ASDGeometry.orientationForm S.completion p w) ∧
    (0 < V * M.det → M.det ≠ 0) := by
  intro K d ν omega S p w M V
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates S.completion p).symm.toLinearEquiv
  let o := ASDGeometry.orientationForm S.completion p
  let v := ASDGeometry.tangentFrame S.completion p
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) p) = v := rfl
  have hm : b.det w = M.det := by
    rw [Basis.det_apply]
    congr 1
  have he : o w = o v * M.det := by
    have h := congrArg (fun t : TangentSpace (𝓡 4) p [⋀^Fin 4]→ₗ[ℝ] ℝ => t w)
      (o.toAlternatingMap.eq_smul_basis_det b)
    change o w = o b * b.det w at h
    rw [hb, hm] at h
    exact h
  refine ⟨he, ?_, fun h => (mul_ne_zero_iff.mp h.ne').2⟩
  have hn : o v ≠ 0 := by
    have hv : v = fun i : Fin 4 =>
        (ASDGeometry.tangentCoordinates S.completion p).symm (EuclideanSpace.single i 1) := by
      funext i
      exact congrArg (ASDGeometry.tangentCoordinates S.completion p).symm
        (EuclideanSpace.basisFun_apply (Fin 4) ℝ i)
    rw [hv]
    exact
      OriginalASDRegularSourcePRO002HigherHodgeFrame.same_physical_orientation_nonzero_in_any_axes
        S.completion p (ASDGeometry.tangentCoordinates S.completion p).symm
  have hg : (ASDGeometry.metricGram S.completion S.metricData.metric p).PosDef :=
    @CFCMetricReadout.metricGram_posDef 4 (ASDGeometry.Complement S.completion) _
      (ASDGeometry.complementCharts S.completion) (ASDGeometry.complementManifold S.completion)
      S.metricData.metric p
  let r := Real.sqrt (ASDGeometry.metricGram S.completion S.metricData.metric p).det
  have hr : 0 < r := Real.sqrt_pos.mpr hg.det_pos
  change 0 < ((if 0 < o v then (1 : ℝ) else -1) * r) * M.det ↔ 0 < o w
  rw [he]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [ite_eq_right h.not_gt, neg_one_mul, mul_pos_iff, mul_pos_iff]
    have hr' : -r < 0 := neg_neg_of_pos hr
    simp only [hr'.not_gt, hr', h.not_gt, h, false_and, true_and, false_or]
  · rw [ite_eq_left h, one_mul, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left h]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p),
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    ASDGeometry.orientationForm S.completion p w =
      ASDGeometry.orientationForm S.completion p (ASDGeometry.tangentFrame S.completion p) * M.det ∧
    (0 < V * M.det ↔ 0 < ASDGeometry.orientationForm S.completion p w) ∧
    (0 < V * M.det → M.det ≠ 0) := signed_metric_volume_detects_the_actual_orientation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedMetricVolumeDetectsTheActualOrientation

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14FourStage

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance clockBoxFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance clockBoxFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance clockBoxFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance clockBoxFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- A fixed, explicitly positive size constant of the ACTUAL native basis.
No preferred-frame regularity or unknown basis bound is assumed. -/
def nativeClockSize : ℝ := 1 + ∑ i : Fin 4, ‖EuclideanSpace.basisFun (Fin 4) ℝ i‖

theorem nativeClockSize_one_le : 1 ≤ nativeClockSize := by
  unfold nativeClockSize
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi => norm_nonneg _))

theorem nativeClockSize_pos : 0 < nativeClockSize := lt_of_lt_of_le zero_lt_one nativeClockSize_one_le

theorem coordinateVertex_dist_le (z : Model 4) (a : Fin 4 → ℝ) (m : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i : Fin 4, |a i| ≤ δ) :
    dist (coordinateVertex z a m) z ≤ δ*nativeClockSize := by
  have hterm (i : Fin 4) :
      ‖if i.val < m then a i • EuclideanSpace.basisFun (Fin 4) ℝ i else (0 : Model 4)‖ ≤
        δ*‖EuclideanSpace.basisFun (Fin 4) ℝ i‖ := by
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg hδ (norm_nonneg _)
  calc
    dist (coordinateVertex z a m) z =
        ‖∑ i : Fin 4, if i.val < m then a i • EuclideanSpace.basisFun (Fin 4) ℝ i else 0‖ := by
      simp only [dist_eq_norm, coordinateVertex, add_sub_cancel_left]
    _ ≤ ∑ i : Fin 4, ‖if i.val < m then a i • EuclideanSpace.basisFun (Fin 4) ℝ i else (0 : Model 4)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, δ*‖EuclideanSpace.basisFun (Fin 4) ℝ i‖ :=
      Finset.sum_le_sum (fun i hi => hterm i)
    _ = δ*(∑ i : Fin 4, ‖EuclideanSpace.basisFun (Fin 4) ℝ i‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ*nativeClockSize := by unfold nativeClockSize; nlinarith

theorem coordinate_rescaled_parameter_dist_le (z : Model 4) (a : Fin 4 → ℝ)
    (k : Fin 4) {δ s : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i : Fin 4, |a i| ≤ δ)
    (hs : |s| ≤ 2) :
    dist (coordinateVertex z a k.val,a k*s) (z,(0 : ℝ)) ≤ 2*δ*nativeClockSize := by
  rw [Prod.dist_eq]
  apply max_le
  · exact (coordinateVertex_dist_le z a k.val hδ ha).trans (by nlinarith [mul_nonneg hδ nativeClockSize_pos.le])
  · rw [Real.dist_eq, sub_zero, abs_mul]
    have hmul := mul_le_mul (ha k) hs (abs_nonneg s) hδ
    have hscale : δ ≤ δ*nativeClockSize := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left nativeClockSize_one_le hδ
    nlinarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.nativeClockSize_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateVertex_dist_le
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinate_rescaled_parameter_dist_le

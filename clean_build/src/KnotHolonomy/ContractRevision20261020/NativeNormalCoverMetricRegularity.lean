import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetric
import KnotHolonomy.ContractRevision20261020.NativeEuclideanMetricTensor

/-! Smoothness and positivity on the WHOLE original uniformizing model,
including its axis, of the pairing already proved to be the exact
pullback of the original coneTensor off the axis. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open NativeNormalCoverMetricCoordinates NativeNormalCoverMetric NativeEuclideanMetricTensor

def actualCoverNormalShear (nu : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] Model 2 :=
  ASDGeometry.normalProjection +
    ((a (actualBaseProjection z)).comp actualBaseProjection).smulRight
      ((nu : ℝ)⁻¹ • quarterTurn (ASDGeometry.normalProjection z))

theorem actualCoverNormalShear_apply (nu : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u : Model 4) :
    actualCoverNormalShear nu a z u = ASDGeometry.normalProjection u +
      (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) / (nu : ℝ)) •
        quarterTurn (ASDGeometry.normalProjection z) := by
  simp only [actualCoverNormalShear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    actualBaseProjection_apply, smul_smul, div_eq_mul_inv]

def actualNormalRealInner : Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ := innerSL ℝ

theorem actualNormalRealInner_apply (u v : Model 2) :
    actualNormalRealInner u v = ⟪u,v⟫_ℝ := rfl

def actualCoverMetricTensor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  (actualEuclideanMetricTensor b (actualBaseProjection z)).bilinearComp
      actualBaseProjection actualBaseProjection +
    actualNormalRealInner.bilinearComp
      (actualCoverNormalShear nu a z) (actualCoverNormalShear nu a z)

theorem actualCoverMetricTensor_apply (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    actualCoverMetricTensor nu b a z u v = actualCoverMetricExtension nu b a z u v := by
  simp only [actualCoverMetricTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.bilinearComp_apply, actualEuclideanMetricTensor_apply,
    actualBaseProjection_apply, actualCoverNormalShear_apply, actualNormalRealInner_apply,
    actualCoverMetricExtension]

theorem actualCoverNormalShear_contDiff (nu : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (actualCoverNormalShear nu a) := by
  have hA : ContDiff ℝ ∞ (fun z : Model 4 =>
      (a (actualBaseProjection z)).comp actualBaseProjection) :=
    (ha.comp actualBaseProjection.contDiff).clm_comp
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => actualBaseProjection))
  have hR : ContDiff ℝ ∞ (fun z : Model 4 =>
      (nu : ℝ)⁻¹ • quarterTurn (ASDGeometry.normalProjection z)) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => (nu : ℝ)⁻¹)).smul
      (quarterTurn.contDiff.comp ASDGeometry.normalProjection.contDiff)
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => ASDGeometry.normalProjection)).add
    (hA.smulRight hR)

theorem actualCoverMetricTensor_contDiff (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (actualCoverMetricTensor nu b a) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  have hB := (actualEuclideanMetricTensor_contDiff b).comp actualBaseProjection.contDiff
  have hS := actualCoverNormalShear_contDiff nu a ha
  have hfirst : ContDiff ℝ ∞ (fun z : Model 4 =>
      actualEuclideanMetricTensor b (actualBaseProjection z)
        (actualBaseProjection u) (actualBaseProjection v)) :=
    (hB.clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => actualBaseProjection u))).clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => actualBaseProjection v))
  have hsecond : ContDiff ℝ ∞ (fun z : Model 4 =>
      ⟪actualCoverNormalShear nu a z u,actualCoverNormalShear nu a z v⟫_ℝ) :=
    (hS.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => u))).inner ℝ
      (hS.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => v)))
  simpa only [actualCoverMetricTensor, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.bilinearComp_apply, actualNormalRealInner_apply] using hfirst.add hsecond

theorem actualBaseNormal_joint_zero (u : Model 4)
    (hb : ASDGeometry.baseCoordinates u = 0) (hn : ASDGeometry.normalProjection u = 0) : u = 0 := by
  have hb0 : u 0 = 0 := by
    simpa [ASDGeometry.baseCoordinates] using congrArg (fun z : Model 2 => z 0) hb
  have hb1 : u 1 = 0 := by
    simpa [ASDGeometry.baseCoordinates] using congrArg (fun z : Model 2 => z 1) hb
  have hn0 : u 2 = 0 := by
    simpa [actualNormalProjection_coordinates] using congrArg (fun z : Model 2 => z 0) hn
  have hn1 : u 3 = 0 := by
    simpa [actualNormalProjection_coordinates] using congrArg (fun z : Model 2 => z 1) hn
  ext i
  fin_cases i <;> simp [hb0,hb1,hn0,hn1]

/-- Positivity is valid at the actual axis as well as off it. The
surface term controls the original base projection; when it vanishes,
the same shear reduces to the original normal projection. -/
theorem actualCoverMetricTensor_positive (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) (hu : u ≠ 0) :
    0 < actualCoverMetricTensor nu b a z u u := by
  change 0 < actualEuclideanMetricTensor b (actualBaseProjection z)
      (actualBaseProjection u) (actualBaseProjection u) +
    ⟪actualCoverNormalShear nu a z u, actualCoverNormalShear nu a z u⟫_ℝ
  by_cases hb : ASDGeometry.baseCoordinates u = 0
  · have hn : ASDGeometry.normalProjection u ≠ 0 := by
      intro hn
      exact hu (actualBaseNormal_joint_zero u hb hn)
    have hbase : actualBaseProjection u = 0 := (actualBaseProjection_apply u).trans hb
    have hshear : actualCoverNormalShear nu a z u = ASDGeometry.normalProjection u := by
      rw [actualCoverNormalShear_apply, hb, map_zero, zero_div, zero_smul, add_zero]
    rw [hbase, hshear, map_zero, zero_add,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  · exact add_pos_of_pos_of_nonneg
      (actualEuclideanMetricTensor_positive b _ _ (by rwa [actualBaseProjection_apply]))
      real_inner_self_nonneg

theorem actualCoverMetricTensor_symmetric (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    actualCoverMetricTensor nu b a z u v = actualCoverMetricTensor nu b a z v u := by
  rw [actualCoverMetricTensor_apply, actualCoverMetricTensor_apply]
  unfold actualCoverMetricExtension
  rw [b.symmetric]
  congr 1
  exact real_inner_comm _ _

#print axioms actualCoverMetricTensor_contDiff
#print axioms actualCoverMetricTensor_positive

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity

import KnotHolonomy.Dots.Development.SphereIntegration.ConeInnerVolumeJacobian
import Mathlib.Topology.Order.IntermediateValue

/-! Fresh proof of the signed actual tube Jacobian on the fixed inner tube.
The absolute measure Jacobian alone does not determine this sign. Positivity
is transported from the literal zero section along a nondegenerate radial segment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood

def nativeTubeSignedJacobian (K : Representative) (x : Source) : ℝ :=
  (tubeAmbientRows (tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x))).det

theorem nativeTubeSignedJacobian_abs (K : Representative) (x : Source) :
    |nativeTubeSignedJacobian K x| = tubeCartesianJacobian K x := rfl

theorem nativeTubeSignedJacobian_zero (K : Representative) (s : Circle) :
    nativeTubeSignedJacobian K (s, 0) = tubeLongitudinalSpeed K s := by
  unfold nativeTubeSignedJacobian
  rw [tubeOrientedVectors_det, tubeAngularTangent_zero, angularTangent_eq_norm_smul_unitTangent,
    real_inner_smul_right, unitTangent_inner_self]
  simp [scale, denominator, tubeLongitudinalSpeed]

theorem nativeTubeSignedJacobian_continuous (K : Representative) :
    Continuous (nativeTubeSignedJacobian K) := by
  unfold nativeTubeSignedJacobian
  simp_rw [tubeOrientedVectors_det]
  have hs : Continuous (fun x : Source => scale x.2) := scale_contDiff.continuous.comp continuous_snd
  have ht : Continuous (fun x : Source => unitTangent K x.1) :=
    (unitTangent_contMDiff K).continuous.comp continuous_fst
  exact (hs.pow 3).mul (ht.inner (tubeAngularTangent_contMDiff K).continuous)

theorem nativeTubeSignedJacobian_ne_zero_inner (K : Representative) {x : Source}
    (hx : ‖x.2‖ ≤ innerRadius K) : nativeTubeSignedJacobian K x ≠ 0 := by
  by_cases hz : x.2 = 0
  · have he : x = (x.1, 0) := Prod.ext rfl hz
    rw [he, nativeTubeSignedJacobian_zero]
    exact (tubeLongitudinalSpeed_pos K _).ne'
  · let y : nativeTubeSourceOpen K := ⟨x,
      lt_of_le_of_lt hx ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)), hz⟩
    have hd := patchedConeGram_inner_det K 1 1 y hx
    intro he
    have habs : tubeCartesianJacobian K x = 0 := by
      rw [← nativeTubeSignedJacobian_abs, he, abs_zero]
    change tubeCartesianJacobian K x ^ 2 * _ = tubeLongitudinalSpeed K x.1 ^ 2 * (1 : ℝ)⁻¹ ^ 2 at hd
    rw [habs] at hd
    have hs := tubeLongitudinalSpeed_pos K x.1
    norm_num at hd
    nlinarith

/-- Positivity of the signed determinant, separately proved from its absolute density. -/
theorem nativeTubeSignedJacobian_pos_inner (K : Representative) {x : Source}
    (hx : ‖x.2‖ ≤ innerRadius K) : 0 < nativeTubeSignedJacobian K x := by
  let f : ℝ → ℝ := fun t => nativeTubeSignedJacobian K (x.1, t • x.2)
  have hc : Continuous f := (nativeTubeSignedJacobian_continuous K).comp
    (continuous_const.prodMk (continuous_id.smul continuous_const))
  have h0 : f 0 = tubeLongitudinalSpeed K x.1 := by
    simp only [f, zero_smul, nativeTubeSignedJacobian_zero]
  have h1 : f 1 = nativeTubeSignedJacobian K x := by simp only [f, one_smul]
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≠ 0 := by
    apply nativeTubeSignedJacobian_ne_zero_inner K
    change ‖t • x.2‖ ≤ innerRadius K
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
  by_contra h
  have hz : 0 ∈ Icc (f 1) (f 0) := by
    constructor
    · rw [h1]; exact not_lt.mp h
    · rw [h0]; exact (tubeLongitudinalSpeed_pos K _).le
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hz
  exact hn t ht he

theorem tubeCartesianJacobian_eq_signed_inner (K : Representative) {x : Source}
    (hx : ‖x.2‖ ≤ innerRadius K) :
    tubeCartesianJacobian K x = nativeTubeSignedJacobian K x := by
  rw [← nativeTubeSignedJacobian_abs, abs_of_pos (nativeTubeSignedJacobian_pos_inner K hx)]

end KnotHolonomy.Dots.Development.SphereIntegration

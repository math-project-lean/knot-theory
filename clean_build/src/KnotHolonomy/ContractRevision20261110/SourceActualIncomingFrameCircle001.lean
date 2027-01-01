import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001

/-!
The actual original unknot frame at arbitrary longitude is read in the
fixed original frame at longitude one. Its change is a genuine smooth
circle coefficient, obtained from the literal unknot tangent and the
original cofactor second normal. No constant-framing assumption is used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold Metric
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameCircle001

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V2" => KnotHolonomy.Dots.SharedGeometry.E2

theorem unknot_circle_norm_sq (s : Circle) : (s : ℂ).re^2 + (s : ℂ).im^2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (s : ℂ)
  simpa only [Complex.normSq_apply, Circle.norm_coe, one_pow, pow_two, one_mul] using h

theorem unknot_angularTangent (s : Circle) :
    angularTangent unknotRepresentative s =
      (-(s : ℂ).im) • EuclideanSpace.single 0 1 +
        (s : ℂ).re • EuclideanSpace.single 1 1 := by
  have hf : (fun t : ℝ => ambientPosition unknotRepresentative (s * Circle.exp t)) =
      (fun t : ℝ => ((s : ℂ).re * Real.cos t - (s : ℂ).im * Real.sin t) •
        EuclideanSpace.single 0 1 +
        ((s : ℂ).re * Real.sin t + (s : ℂ).im * Real.cos t) •
          EuclideanSpace.single 1 1) := by
    funext t
    simp [unknot_position, Circle.coe_mul, Circle.coe_exp, Complex.exp_mul_I,
      Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  unfold angularTangent
  rw [hf]
  have h := (((Real.hasDerivAt_cos 0).const_mul (s : ℂ).re).sub
      ((Real.hasDerivAt_sin 0).const_mul (s : ℂ).im)).smul_const
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  have h' := (((Real.hasDerivAt_sin 0).const_mul (s : ℂ).re).add
      ((Real.hasDerivAt_cos 0).const_mul (s : ℂ).im)).smul_const
        (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  have hd := (h.add h').deriv
  change deriv (fun t : ℝ =>
    ((s : ℂ).re * Real.cos t - (s : ℂ).im * Real.sin t) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      ((s : ℂ).re * Real.sin t + (s : ℂ).im * Real.cos t) •
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 0 = _ at hd
  simpa using hd

theorem unknot_angularTangent_norm (s : Circle) :
    ‖angularTangent unknotRepresentative s‖ = 1 := by
  have hs := unknot_circle_norm_sq s
  have h : ‖angularTangent unknotRepresentative s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [unknot_angularTangent, Fin.sum_univ_succ, add_comm] using hs
  nlinarith [norm_nonneg (angularTangent unknotRepresentative s)]

theorem unknot_unitTangent (s : Circle) :
    unitTangent unknotRepresentative s =
      (-(s : ℂ).im) • EuclideanSpace.single 0 1 +
        (s : ℂ).re • EuclideanSpace.single 1 1 := by
  rw [unitTangent, unknot_angularTangent_norm, inv_one, one_smul, unknot_angularTangent]

theorem unknot_normal_first_coordinates (s : Circle) (w : V2) :
    (normalDirections unknotRepresentative s w) 0 = 0 ∧
      (normalDirections unknotRepresentative s w) 1 = 0 := by
  let v := normalDirections unknotRepresentative s w
  obtain ⟨hp, ht⟩ := (normalPlane_mem_iff unknotRepresentative s v).mp
    (normalDirections_mem unknotRepresentative s w)
  rw [unknot_position] at hp
  rw [unknot_angularTangent] at ht
  simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul] at hp ht
  have hs := unknot_circle_norm_sq s
  constructor
  · change v 0 = 0
    linear_combination (s : ℂ).re * hp - (s : ℂ).im * ht - v 0 * hs
  · change v 1 = 0
    linear_combination (s : ℂ).im * hp + (s : ℂ).re * ht - v 1 * hs

theorem unknot_firstNormal_first_coordinates (s : Circle) :
    (unitNormal unknotRepresentative s) 0 = 0 ∧
      (unitNormal unknotRepresentative s) 1 = 0 := by
  simpa [normalDirections_apply] using
    unknot_normal_first_coordinates s (EuclideanSpace.single 0 1)

theorem incoming_embedding_coordinate_of_normal (v : V4)
    (hv : v 0 = 0 ∧ v 1 = 0) : incomingNormalEmbedding (incomingNormalCoordinate v) = v := by
  have hm : v ∈ normalPlane unknotRepresentative 1 := by
    rw [normalPlane_mem_iff, unknot_position_one, unknot_angularTangent_one]
    simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using hv
  obtain ⟨w, hw⟩ := normalDirections_surjective_normal unknotRepresentative 1 v hm
  rw [← hw]
  change normalDirections unknotRepresentative 1
    (Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm
        (unknotNormalReadout (normalDirections unknotRepresentative 1 w)))) = _
  rw [unknotNormalReadout_normal, Complex.orthonormalBasisOneI.repr.apply_symm_apply]

def incomingNormalQuarterTurn : V4 →L[ℝ] V4 :=
  -(EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.single 3 1)

theorem incomingNormalQuarterTurn_apply (v : V4) :
    incomingNormalQuarterTurn v =
      (-v 3) • EuclideanSpace.single 2 1 + v 2 • EuclideanSpace.single 3 1 := by
  simp [incomingNormalQuarterTurn]

theorem incomingNormalQuarterTurn_sq (v : V4) (hv : v 0 = 0 ∧ v 1 = 0) :
    incomingNormalQuarterTurn (incomingNormalQuarterTurn v) = -v := by
  ext i
  fin_cases i <;> simp [incomingNormalQuarterTurn_apply, hv.1, hv.2]

theorem unknot_secondNormal_quarterTurn (s : Circle) :
    secondNormal unknotRepresentative s = incomingNormalQuarterTurn (unitNormal unknotRepresentative s) := by
  let a := (s : ℂ).re
  let b := (s : ℂ).im
  let v := unitNormal unknotRepresentative s
  have hs : a^2 + b^2 = 1 := unknot_circle_norm_sq s
  have h2 : (a^2+b^2) * v 2 = v 2 := by rw [hs, one_mul]
  have h3 : (a^2+b^2) * v 3 = v 3 := by rw [hs, one_mul]
  rw [secondNormal, unknot_position, unknot_unitTangent, incomingNormalQuarterTurn_apply]
  change cofactorCross
    (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1)
    ((-b) • EuclideanSpace.single 0 1 + a • EuclideanSpace.single 1 1) v =
      (-v 3) • EuclideanSpace.single 2 1 + v 2 • EuclideanSpace.single 3 1
  ext i
  fin_cases i <;> simp [cofactorCross, minor3]
  all_goals nlinarith

theorem incomingNormalEmbedding_apply (w : ℂ) :
    incomingNormalEmbedding w =
      w.re • unitNormal unknotRepresentative 1 + w.im • secondNormal unknotRepresentative 1 := by
  change normalDirections unknotRepresentative 1 (Complex.orthonormalBasisOneI.repr w) = _
  simp [normalDirections_apply, Complex.orthonormalBasisOneI_repr_apply]

theorem incomingNormalQuarterTurn_embedding (w : ℂ) :
    incomingNormalQuarterTurn (incomingNormalEmbedding w) = incomingNormalEmbedding (Complex.I * w) := by
  have h1 : incomingNormalQuarterTurn (unitNormal unknotRepresentative 1) =
      secondNormal unknotRepresentative 1 := (unknot_secondNormal_quarterTurn 1).symm
  have hI : incomingNormalQuarterTurn (secondNormal unknotRepresentative 1) =
      -unitNormal unknotRepresentative 1 := by
    rw [unknot_secondNormal_quarterTurn]
    exact incomingNormalQuarterTurn_sq _ (unknot_firstNormal_first_coordinates 1)
  rw [incomingNormalEmbedding_apply, map_add, map_smul, map_smul, h1, hI,
    incomingNormalEmbedding_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add]
  module

theorem incomingNormalCoordinate_quarterTurn (v : V4) (hv : v 0 = 0 ∧ v 1 = 0) :
    incomingNormalCoordinate (incomingNormalQuarterTurn v) = Complex.I * incomingNormalCoordinate v := by
  calc
    _ = incomingNormalCoordinate (incomingNormalQuarterTurn
        (incomingNormalEmbedding (incomingNormalCoordinate v))) := by
      rw [incoming_embedding_coordinate_of_normal v hv]
    _ = _ := by rw [incomingNormalQuarterTurn_embedding, incomingNormalCoordinate_embedding]

def incomingFrameCoefficient (s : Circle) : ℂ :=
  incomingNormalCoordinate (unitNormal unknotRepresentative s)

theorem incomingFrameCoefficient_smooth :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ incomingFrameCoefficient :=
  incomingNormalCoordinate.contMDiff.comp (unitNormal_contMDiff unknotRepresentative)

theorem incomingFrameCoefficient_norm (s : Circle) : ‖incomingFrameCoefficient s‖ = 1 := by
  rw [← incomingNormalEmbedding.norm_map, incomingFrameCoefficient,
    incoming_embedding_coordinate_of_normal _ (unknot_firstNormal_first_coordinates s), unitNormal_norm]

theorem incomingFrameCoefficient_one : incomingFrameCoefficient 1 = 1 := by
  have h : incomingNormalEmbedding (1 : ℂ) = unitNormal unknotRepresentative 1 := by
    simp [incomingNormalEmbedding_apply]
  change incomingNormalCoordinate (unitNormal unknotRepresentative 1) = 1
  rw [← h, incomingNormalCoordinate_embedding]

theorem incoming_original_frame_readback (s : Circle) (w : ℂ) :
    incomingNormalCoordinate (normalDirections unknotRepresentative s
      (Complex.orthonormalBasisOneI.repr w)) = incomingFrameCoefficient s * w := by
  have hs : incomingNormalCoordinate (secondNormal unknotRepresentative s) =
      Complex.I * incomingFrameCoefficient s := by
    rw [unknot_secondNormal_quarterTurn]
    exact incomingNormalCoordinate_quarterTurn _ (unknot_firstNormal_first_coordinates s)
  rw [normalDirections_apply, map_add, map_smul, map_smul, hs]
  change (Complex.orthonormalBasisOneI.repr w) 0 • incomingFrameCoefficient s +
    (Complex.orthonormalBasisOneI.repr w) 1 • (Complex.I * incomingFrameCoefficient s) = _
  simp only [Complex.orthonormalBasisOneI_repr_apply, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem incoming_original_frame_embedding (s : Circle) (w : ℂ) :
    normalDirections unknotRepresentative s (Complex.orthonormalBasisOneI.repr w) =
      incomingNormalEmbedding (incomingFrameCoefficient s * w) := by
  rw [← incoming_original_frame_readback]
  exact (incoming_embedding_coordinate_of_normal _
    (unknot_normal_first_coordinates s (Complex.orthonormalBasisOneI.repr w))).symm

def incomingFrameCircle (s : Circle) : Circle :=
  ⟨incomingFrameCoefficient s, mem_sphere_zero_iff_norm.mpr (incomingFrameCoefficient_norm s)⟩

#print axioms incoming_original_frame_embedding
#print axioms incomingFrameCoefficient_smooth
#print axioms incomingFrameCoefficient_one

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingFrameCircle001
end

import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramRealization
import KnotHolonomy.Unknotting.DiagramEquivalence.SphereMotions

/-!
# Geometry of the independent round diagram

The image of the round diagram is a latitude circle in the plane selected
by the stereographic chart. The chosen chart basis is kept explicit.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.DiagramEquivalence

open SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

namespace Diagram

@[simp] theorem round_diagramHeight (z : Circle) : round.diagramHeight z = 0 := by
  simp [diagramHeight, crossingNodes, HeightInterpolation.height]

@[simp] theorem round_spaceCurve (z : Circle) :
    round.spaceCurve z = EndpointEmbedding.standardCircle z := by
  ext i
  fin_cases i <;>
    simp [spaceCurve, PlanarLift.lift, roundCurve, EndpointEmbedding.standardCircle]

end Diagram

namespace RoundUnknot

/-- The coordinate complex plane in the Euclidean chart model. -/
def complexToThree : ℂ →ₗᵢ[ℝ] E3 where
  toLinearMap := Complex.reLm.smulRight (EuclideanSpace.single 0 1) +
    Complex.imLm.smulRight (EuclideanSpace.single 1 1)
  norm_map' z := by
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, Complex.reLm_coe, Complex.imLm_coe]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    ring

/-- The orthonormal coordinate choice used by Mathlib's actual stereographic chart. -/
def poleCoordinates : (ℝ ∙ (northPole : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere northPole)).repr

/-- The complex two-plane inside the pole's orthogonal complement. -/
def equatorialPlane : ℂ →ₗᵢ[ℝ] E4 :=
  (ℝ ∙ (northPole : E4))ᗮ.subtypeₗᵢ.comp
    (poleCoordinates.symm.toLinearIsometry.comp complexToThree)

theorem equatorialPlane_orthogonal (z : ℂ) :
    inner ℝ (northPole : E4) (equatorialPlane z) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (poleCoordinates.symm (complexToThree z)).2

/-- The actual great circle in the coordinate-selected equatorial plane. -/
def equator : KnotType.Representative :=
  TauCeti.SmoothCircleEmbedding.greatCircle equatorialPlane

theorem coordinates_standardCircle (z : Circle) :
    euclideanCoordinates (EndpointEmbedding.standardCircle z) = complexToThree (z : ℂ) := by
  ext i
  fin_cases i <;> simp [euclideanCoordinates, EndpointEmbedding.standardCircle, complexToThree]

/-- The independent round diagram maps to radius `4/5`, latitude `-3/5`. -/
theorem round_realization_coe (z : Circle) :
    (Diagram.round.realization z : E4) =
      (4 / 5 : ℝ) • equatorialPlane (z : ℂ) - (3 / 5 : ℝ) • (northPole : E4) := by
  rw [Diagram.realization_apply, Diagram.round_spaceCurve]
  change ((stereographic' 3 northPole).symm
    (euclideanCoordinates (EndpointEmbedding.standardCircle z)) : E4) = _
  rw [coordinates_standardCircle, stereographic'_symm_apply]
  change (‖(poleCoordinates.symm (complexToThree (z : ℂ)) : E4)‖ ^ 2 + 4)⁻¹ •
      (4 : ℝ) • equatorialPlane (z : ℂ) +
      (‖(poleCoordinates.symm (complexToThree (z : ℂ)) : E4)‖ ^ 2 + 4)⁻¹ •
      (‖(poleCoordinates.symm (complexToThree (z : ℂ)) : E4)‖ ^ 2 - 4) • (northPole : E4) = _
  simp only [Submodule.norm_coe, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
    Circle.norm_coe]
  norm_num
  module


/-- The explicit parameter `1/3` boost straightens the realized latitude circle. -/
theorem boost_round (z : Circle) :
    SphereMotions.boost northPole (1 / 3) (by norm_num) (Diagram.round.realization z) = equator z := by
  apply Subtype.ext
  rw [SphereMotions.boost_coe]
  unfold SphereMotions.boostVector SphereMotions.boostDen
  rw [round_realization_coe]
  have hp : inner ℝ (northPole : E4) (northPole : E4) = 1 := by
    simp [norm_eq_of_mem_sphere northPole]
  simp only [inner_sub_right, inner_smul_right, equatorialPlane_orthogonal, hp]
  change _ = equatorialPlane (z : ℂ)
  norm_num
  module

/-- The round diagram is ambient-isotopic to its chart's actual equatorial great circle. -/
theorem round_ambient_equiv_equator : KnotType.AmbientEquiv Diagram.round.realization equator := by
  apply KnotType.AmbientEquiv.of_diffeotopy
    (SphereMotions.boostDiffeotopy northPole (1 / 3) (by norm_num))
  intro z
  rw [SphereMotions.boostDiffeotopy_final]
  exact boost_round z

/-- The first unit vector of the chart-selected complex plane. -/
def firstAxis : S3 := ⟨equatorialPlane 1, by simp⟩

/-- The second unit vector of the chart-selected complex plane. -/
def secondAxis : S3 := ⟨equatorialPlane Complex.I, by simp⟩

/-- The second standard coordinate vector in ambient four-space. -/
def eastPole : S3 := ⟨EuclideanSpace.single 1 1, by simp⟩

theorem firstAxis_orthogonal_secondAxis :
    inner ℝ (firstAxis : E4) (secondAxis : E4) = 0 := by
  change inner ℝ (equatorialPlane 1) (equatorialPlane Complex.I) = 0
  rw [equatorialPlane.inner_map_map]
  simp [Complex.inner]

theorem northPole_orthogonal_firstAxis :
    inner ℝ (northPole : E4) (firstAxis : E4) = 0 :=
  equatorialPlane_orthogonal 1

theorem northPole_orthogonal_secondAxis :
    inner ℝ (northPole : E4) (secondAxis : E4) = 0 :=
  equatorialPlane_orthogonal Complex.I

theorem northPole_orthogonal_eastPole :
    inner ℝ (northPole : E4) (eastPole : E4) = 0 := by
  simp [northPole, eastPole, EuclideanSpace.inner_single_left]

theorem equatorialPlane_decompose (z : ℂ) :
    equatorialPlane z = z.re • (firstAxis : E4) + z.im • (secondAxis : E4) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_smul]
  rfl


/-- First rotate the equatorial real axis to the first standard ambient axis. -/
def firstAxisMotion : TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  SphereMotions.reflectionDiffeotopy firstAxis northPole (by
    rw [real_inner_comm (northPole : E4) (firstAxis : E4), northPole_orthogonal_firstAxis])

/-- Two explicit reflection motions align the complex frame with a chosen target frame. -/
def frameMotion (v : S3) (hv : 0 ≤ inner ℝ (secondAxis : E4) (v : E4)) :
    TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  firstAxisMotion.trans (SphereMotions.reflectionDiffeotopy secondAxis v hv)

theorem frameMotion_equator (v : S3)
    (hv : 0 ≤ inner ℝ (secondAxis : E4) (v : E4))
    (hpv : inner ℝ (northPole : E4) (v : E4) = 0) (z : Circle) :
    ((frameMotion v hv).final (equator z) : E4) =
      (z : ℂ).re • (northPole : E4) + (z : ℂ).im • (v : E4) := by
  change ((SphereMotions.reflectionDiffeotopy secondAxis v hv).final
    (firstAxisMotion.final (equator z)) : E4) = _
  rw [SphereMotions.reflectionDiffeotopy_final_coe]
  unfold firstAxisMotion
  rw [SphereMotions.reflectionDiffeotopy_final_coe]
  change SphereMotions.reflectionEndpoint secondAxis v
    (SphereMotions.reflectionEndpoint firstAxis northPole (equatorialPlane (z : ℂ))) = _
  rw [equatorialPlane_decompose]
  simp only [map_add, map_smul, SphereMotions.reflectionEndpoint_apply]
  rw [SphereMotions.reflectionEndpoint_fix firstAxis northPole (secondAxis : E4)
    firstAxis_orthogonal_secondAxis northPole_orthogonal_secondAxis]
  rw [SphereMotions.reflectionEndpoint_apply]
  rw [SphereMotions.reflectionEndpoint_fix secondAxis v (northPole : E4)
    ((real_inner_comm (northPole : E4) (secondAxis : E4)).trans northPole_orthogonal_secondAxis)
    ((real_inner_comm (northPole : E4) (v : E4)).trans hpv)]

/-- Every coordinate choice used by the stereographic chart gives the standard unknot type. -/
theorem equator_mk_eq_unknot : KnotType.mk equator = KnotType.unknot := by
  by_cases h : 0 ≤ inner ℝ (secondAxis : E4) (eastPole : E4)
  · apply (KnotType.mk_eq_mk_iff _ _).2
    apply KnotType.AmbientEquiv.of_diffeotopy (frameMotion eastPole h)
    intro z
    apply Subtype.ext
    rw [frameMotion_equator eastPole h northPole_orthogonal_eastPole,
      TauCeti.coe_unknot_apply]
    rfl
  · have hneg : 0 ≤ inner ℝ (secondAxis : E4) ((-eastPole : S3) : E4) := by
      change 0 ≤ inner ℝ (secondAxis : E4) (-(eastPole : E4))
      rw [inner_neg_right]
      exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))
    have hpneg : inner ℝ (northPole : E4) ((-eastPole : S3) : E4) = 0 := by
      change inner ℝ (northPole : E4) (-(eastPole : E4)) = 0
      rw [inner_neg_right, northPole_orthogonal_eastPole, neg_zero]
    have heq : KnotType.mk equator = KnotType.mk KnotType.unknotRepresentative.reverse := by
      apply (KnotType.mk_eq_mk_iff _ _).2
      apply KnotType.AmbientEquiv.of_diffeotopy (frameMotion (-eastPole) hneg)
      intro z
      apply Subtype.ext
      rw [frameMotion_equator (-eastPole) hneg hpneg]
      simp only [TauCeti.SmoothCircleEmbedding.reverse_apply, TauCeti.coe_unknot_apply,
        Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
      change (z : ℂ).re • (northPole : E4) + (z : ℂ).im • (-(eastPole : E4)) =
        (z : ℂ).re • (northPole : E4) + (-(z : ℂ).im) • (eastPole : E4)
      module
    exact heq.trans (KnotType.mk_reverse KnotType.unknotRepresentative)

end RoundUnknot

namespace Diagram

/-- Genuine basepoint normalization: the independent round diagram realizes the existing unknot. -/
theorem round_realize_eq_unknot : round.realize = KnotType.unknot := by
  exact ((KnotType.mk_eq_mk_iff _ _).2 RoundUnknot.round_ambient_equiv_equator).trans
    RoundUnknot.equator_mk_eq_unknot

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence





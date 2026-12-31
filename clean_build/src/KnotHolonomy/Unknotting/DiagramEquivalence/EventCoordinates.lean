import KnotHolonomy.Unknotting.Crossing
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Actual crossing-event directions in stereographic coordinates

The four ambient derivatives in `CrossingHomotopy` determine derivatives of
its actual coordinate curves. The inverse stereographic map sends those
coordinate vectors back to the given ambient vectors, so the three crossing
directions remain independent. This is a prerequisite for, not a proof of,
a local crossing normal form or equivalence with diagrammatic moves.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace KnotHolonomy.Unknotting.SphereChart

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The actual stereographic chart in ordinary three-dimensional coordinates. -/
def coordinates (pole : S3) (p : S3) : R3 :=
  euclideanCoordinates.symm (stereographic' 3 pole p)

/-- The ambient formula extending the forward stereographic chart. -/
def ambientCoordinates (pole : S3) (x : E4) : R3 :=
  euclideanCoordinates.symm
    ((OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere pole)).repr (stereoToFun (pole : E4) x))

@[simp] theorem ambientCoordinates_coe (pole p : S3) :
    ambientCoordinates pole (p : E4) = coordinates pole p := rfl

/-- The forward ambient formula is differentiable at every point of its sphere chart. -/
theorem ambientCoordinates_differentiableAt (pole p : S3) (hp : p ≠ pole) :
    DifferentiableAt ℝ (ambientCoordinates pole) (p : E4) := by
  have hi : innerSL ℝ (pole : E4) (p : E4) ≠ (1 : ℝ) := by
    intro he
    exact hp ((sphere_ext_iff pole p).mpr he).symm
  have hs : DifferentiableAt ℝ (stereoToFun (pole : E4)) (p : E4) := by
    apply ((contDiffOn_stereoToFun (n := ∞)).contDiffAt ?_).differentiableAt (by simp)
    exact (isOpen_ne_fun (innerSL ℝ (pole : E4)).continuous continuous_const).mem_nhds hi
  let U : (ℝ ∙ (pole : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere pole)).repr
  change DifferentiableAt ℝ (fun x => euclideanCoordinates.symm (U (stereoToFun (pole : E4) x))) _
  exact euclideanCoordinates.symm.differentiableAt.comp _ (U.differentiableAt.comp _ hs)

/-- The inverse chart recovers the ambient sphere point throughout the chart source. -/
theorem ambientMap_coordinates (pole p : S3) (hp : p ≠ pole) :
    ambientMap pole (coordinates pole p) = (p : E4) := by
  change ((stereographic' 3 pole).symm
    (euclideanCoordinates (euclideanCoordinates.symm (stereographic' 3 pole p))) : E4) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val ((stereographic' 3 pole).left_inv (by simpa using hp))

/-- Applying the ambient differential of the forward chart gives the actual curve derivative. -/
theorem hasDerivAt_coordinates {c : ℝ → S3} {v : E4} {t : ℝ} (pole : S3)
    (hp : c t ≠ pole) (hc : HasDerivAt (fun s => (c s : E4)) v t) :
    HasDerivAt (fun s => coordinates pole (c s))
      (fderiv ℝ (ambientCoordinates pole) (c t : E4) v) t := by
  exact (ambientCoordinates_differentiableAt pole (c t) hp).hasFDerivAt.comp_hasDerivAt t hc

/-- The inverse-chart differential recovers every derivative of an actual sphere curve. -/
theorem ambientMap_fderiv_coordinates {c : ℝ → S3} {v : E4} {t : ℝ} (pole : S3)
    (hp : c t ≠ pole) (hc : HasDerivAt (fun s => (c s : E4)) v t) :
    fderiv ℝ (ambientMap pole) (coordinates pole (c t))
      (fderiv ℝ (ambientCoordinates pole) (c t : E4) v) = v := by
  have hcoord := hasDerivAt_coordinates pole hp hc
  have hinv := ((ambientMap_contDiff pole).differentiable (by simp)
    (coordinates pole (c t))).hasFDerivAt.comp_hasDerivAt t hcoord
  have he : (fun s => (c s : E4)) =ᶠ[𝓝 t]
      (fun s => ambientMap pole (coordinates pole (c s))) := by
    have hn : (c t : E4) ≠ (pole : E4) := fun he => hp (Subtype.ext he)
    filter_upwards [hc.continuousAt.eventually_ne hn] with s hs
    exact (ambientMap_coordinates pole (c s) (fun he => hs (congrArg Subtype.val he))).symm
  exact (hinv.congr_of_eventuallyEq he).unique hc

end KnotHolonomy.Unknotting.SphereChart

namespace KnotHolonomy.Unknotting.CrossingHomotopy

open KnotType SphereChart

variable {K L : Representative} (h : CrossingHomotopy K L)

/-- The antipode of the common crossing point is a valid omitted pole. -/
def coordinatePole : KnotType.S3 := -h.family 0 h.first

theorem event_ne_coordinatePole : h.family 0 h.first ≠ h.coordinatePole := by
  exact ne_neg_of_mem_unit_sphere ℝ (h.family 0 h.first)

/-- The common event point in the chosen stereographic coordinates. -/
def coordinatePoint : R3 := coordinates h.coordinatePole (h.family 0 h.first)

/-- One fixed linear map transports all four ambient derivatives at the common point. -/
def coordinateDifferential : AmbientFour →L[ℝ] R3 :=
  fderiv ℝ (ambientCoordinates h.coordinatePole) (h.family 0 h.first : AmbientFour)

def coordinateFirstTangent : R3 := h.coordinateDifferential h.firstTangent

def coordinateSecondTangent : R3 := h.coordinateDifferential h.secondTangent

def coordinateFirstVelocity : R3 := h.coordinateDifferential h.firstVelocity

def coordinateSecondVelocity : R3 := h.coordinateDifferential h.secondVelocity

/-- The first branch's actual coordinate curve has the stated derivative. -/
theorem coordinateFirstTangent_deriv :
    HasDerivAt (fun s => coordinates h.coordinatePole (h.family 0 (h.firstCurve s)))
      h.coordinateFirstTangent 0 := by
  have hp : h.family 0 (h.firstCurve 0) ≠ h.coordinatePole := by
    simpa only [h.firstCurve_zero] using h.event_ne_coordinatePole
  simpa only [h.firstCurve_zero, coordinateFirstTangent, coordinateDifferential] using
    hasDerivAt_coordinates h.coordinatePole hp h.firstTangent_deriv

/-- The second branch's actual coordinate curve has the stated derivative. -/
theorem coordinateSecondTangent_deriv :
    HasDerivAt (fun s => coordinates h.coordinatePole (h.family 0 (h.secondCurve s)))
      h.coordinateSecondTangent 0 := by
  have hp : h.family 0 (h.secondCurve 0) ≠ h.coordinatePole := by
    simpa only [h.secondCurve_zero, ← h.double_point] using h.event_ne_coordinatePole
  simpa only [h.secondCurve_zero, ← h.double_point,
    coordinateSecondTangent, coordinateDifferential] using
    hasDerivAt_coordinates h.coordinatePole hp h.secondTangent_deriv

/-- The first branch's actual time curve has the stated derivative. -/
theorem coordinateFirstVelocity_deriv :
    HasDerivAt (fun t => coordinates h.coordinatePole (h.family t h.first))
      h.coordinateFirstVelocity 0 := by
  exact hasDerivAt_coordinates h.coordinatePole h.event_ne_coordinatePole h.firstVelocity_deriv

/-- The second branch's actual time curve has the stated derivative. -/
theorem coordinateSecondVelocity_deriv :
    HasDerivAt (fun t => coordinates h.coordinatePole (h.family t h.second))
      h.coordinateSecondVelocity 0 := by
  have hp : h.family 0 h.second ≠ h.coordinatePole := by
    rw [← h.double_point]
    exact h.event_ne_coordinatePole
  simpa only [← h.double_point, coordinateSecondVelocity, coordinateDifferential] using
    hasDerivAt_coordinates h.coordinatePole hp h.secondVelocity_deriv

/-- The third direction is the derivative of the actual difference of the two
coordinate time curves, not an independently chosen coordinate vector. -/
theorem coordinateRelativeVelocity_deriv :
    HasDerivAt (fun t => coordinates h.coordinatePole (h.family t h.first) -
      coordinates h.coordinatePole (h.family t h.second))
      (h.coordinateFirstVelocity - h.coordinateSecondVelocity) 0 :=
  h.coordinateFirstVelocity_deriv.sub h.coordinateSecondVelocity_deriv

theorem ambientMap_coordinateFirstTangent :
    fderiv ℝ (ambientMap h.coordinatePole) h.coordinatePoint h.coordinateFirstTangent =
      h.firstTangent := by
  have hp : h.family 0 (h.firstCurve 0) ≠ h.coordinatePole := by
    simpa only [h.firstCurve_zero] using h.event_ne_coordinatePole
  simpa only [h.firstCurve_zero, coordinatePoint, coordinateFirstTangent,
    coordinateDifferential] using
    ambientMap_fderiv_coordinates h.coordinatePole hp h.firstTangent_deriv

theorem ambientMap_coordinateSecondTangent :
    fderiv ℝ (ambientMap h.coordinatePole) h.coordinatePoint h.coordinateSecondTangent =
      h.secondTangent := by
  have hp : h.family 0 (h.secondCurve 0) ≠ h.coordinatePole := by
    simpa only [h.secondCurve_zero, ← h.double_point] using h.event_ne_coordinatePole
  simpa only [h.secondCurve_zero, ← h.double_point, coordinatePoint,
    coordinateSecondTangent, coordinateDifferential] using
    ambientMap_fderiv_coordinates h.coordinatePole hp h.secondTangent_deriv

theorem ambientMap_coordinateFirstVelocity :
    fderiv ℝ (ambientMap h.coordinatePole) h.coordinatePoint h.coordinateFirstVelocity =
      h.firstVelocity := by
  simpa only [coordinatePoint, coordinateFirstVelocity, coordinateDifferential] using
    ambientMap_fderiv_coordinates h.coordinatePole h.event_ne_coordinatePole h.firstVelocity_deriv

theorem ambientMap_coordinateSecondVelocity :
    fderiv ℝ (ambientMap h.coordinatePole) h.coordinatePoint h.coordinateSecondVelocity =
      h.secondVelocity := by
  have hp : h.family 0 h.second ≠ h.coordinatePole := by
    rw [← h.double_point]
    exact h.event_ne_coordinatePole
  simpa only [← h.double_point, coordinatePoint, coordinateSecondVelocity,
    coordinateDifferential] using
    ambientMap_fderiv_coordinates h.coordinatePole hp h.secondVelocity_deriv

/-- Event transversality in ambient four-space implies transversality of the actual
three coordinate directions. No coordinate-independence hypothesis is added. -/
theorem coordinate_transverse : LinearIndependent ℝ
    ![h.coordinateFirstTangent, h.coordinateSecondTangent,
      h.coordinateFirstVelocity - h.coordinateSecondVelocity] := by
  apply LinearIndependent.of_comp
    (fderiv ℝ (ambientMap h.coordinatePole) h.coordinatePoint).toLinearMap
  convert h.transverse using 1
  ext i
  fin_cases i <;> simp [h.ambientMap_coordinateFirstTangent,
    h.ambientMap_coordinateSecondTangent, h.ambientMap_coordinateFirstVelocity,
    h.ambientMap_coordinateSecondVelocity]

end KnotHolonomy.Unknotting.CrossingHomotopy




import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
import KnotHolonomy.ProofExecution20261018.Task0302TorusLocalChart
import KnotHolonomy.ProofExecution20261018.Task0302TorusTranslation

/-! Localize the actual B-A class at B4336's unique preimage. Source positivity
is computed in the translated ordered chart, not inferred from the Gauss map.
Naturality keeps the same global sphere class; no target unit is assumed. -/
noncomputable section
open Set CategoryTheory
open scoped Topology unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open DifferentialGeometry.Topology
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.SmoothTwistBox (Space)
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open KnotHolonomy.ProofExecution20261018.Task0302.TorusLocalChart
open KnotHolonomy.ProofExecution20261018.Task0302.TorusTranslation
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussSourceLocalClass

private def point (s t : ℝ) : Torus := ((s : LoopCircle), (t : LoopCircle))

private def translation (s t : ℝ) : C(Torus, Torus) :=
  torusTranslation (3/4 - s) (1/4 - t)

private def homeo (s t : ℝ) : Torus ≃ₜ Torus :=
  Homeomorph.addRight ((((3/4 - s) : ℝ) : LoopCircle), (((1/4 - t) : ℝ) : LoopCircle))

private theorem center_eq (s t : ℝ) : translation s t (point s t) = torusSamplePoint :=
  torusTranslation_lifts_to_sample s t

private theorem moved_puncture (s t : ℝ) :
    MapsTo (translation s t) ({point s t}ᶜ : Set Torus) ({torusSamplePoint}ᶜ : Set Torus) := by
  intro x hx h
  apply hx
  apply (homeo s t).injective
  exact h.trans (center_eq s t).symm

private theorem inverse_moved_puncture (s t : ℝ) :
    MapsTo (homeo s t).symm ({torusSamplePoint}ᶜ : Set Torus) ({point s t}ᶜ : Set Torus) := by
  intro x hx h
  apply hx
  calc
    x = homeo s t ((homeo s t).symm x) := ((homeo s t).apply_symm_apply x).symm
    _ = homeo s t (point s t) := congrArg _ h
    _ = torusSamplePoint := center_eq s t

private def translationIso (s t : ℝ) :
    integralLocalHomology 2 (point s t) ≅ integralLocalHomology 2 torusSamplePoint :=
  integralRelativeHomologyHomeomorphIso 2 (homeo s t)
    ({point s t}ᶜ : Set Torus) ({torusSamplePoint}ᶜ : Set Torus)
    (moved_puncture s t) (inverse_moved_puncture s t)

private theorem class_under_translation (s t : ℝ) :
    (translationIso s t).hom.hom
      (integralAbsoluteToRelative 2 ({point s t}ᶜ : Set Torus) torus2ClassZ) =
      integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus) torus2ClassZ := by
  have hc : integralSingularHomologyMap 2 (translation s t) torus2ClassZ = torus2ClassZ :=
    torus2ClassZ_translation (3/4 - s) (1/4 - t)
  have hn := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (translation s t) (moved_puncture s t)) torus2ClassZ
  change integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus)
    (integralSingularHomologyMap 2 (translation s t) torus2ClassZ) = _ at hn
  rw [hc] at hn
  exact hn.symm

private def sourceIso (s t : ℝ) :
    integralLocalHomology 2 (point s t) ≅ integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  translationIso s t ≪≫ orderedTorusLocalH2Iso

private theorem source_positive (s t : ℝ) :
    (sourceIso s t).hom.hom
      (integralAbsoluteToRelative 2 ({point s t}ᶜ : Set Torus) torus2ClassZ) =
      northPlanePositiveLocalZ := by
  change orderedTorusLocalH2Iso.hom.hom
    ((translationIso s t).hom.hom
      (integralAbsoluteToRelative 2 ({point s t}ᶜ : Set Torus) torus2ClassZ)) = _
  rw [class_under_translation]
  exact torus2ClassZ_relative_to_positiveLocal

theorem original_based_meridian_negative_ray_localizes_same_positive_class :
  ∀ (m : ℕ),
    let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
    let r : Torus :=
      ((((cutClock m 0 / period m : ℝ)) : LoopCircle), (((11/16 : ℝ)) : LoopCircle))
    let F := orderedGauss m γ
    ∃ hF : MapsTo F ({r}ᶜ : Set Torus) ({F r}ᶜ : Set Sphere2),
    ∃ J : integralLocalHomology 2 r ≅ integralLocalHomology 2 (0 : NorthEquatorPlaneZ),
      J.hom.hom (integralAbsoluteToRelative 2 ({r}ᶜ : Set Torus) torus2ClassZ) =
        northPlanePositiveLocalZ ∧
      northPlaneLocalCoordinatesZ
        (J.hom.hom (integralAbsoluteToRelative 2 ({r}ᶜ : Set Torus) torus2ClassZ)) = 1 ∧
      integralRelativeHomologyMap 2 F hF
        (integralAbsoluteToRelative 2 ({r}ᶜ : Set Torus) torus2ClassZ) =
        integralAbsoluteToRelative 2 ({F r}ᶜ : Set Sphere2) (mappedTorus2ClassZ F) := by
  intro m
  let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
  let s := cutClock m 0 / period m
  let t : ℝ := 11/16
  let r := point s t
  let F := orderedGauss m γ
  let v : E3 := versionCoordinates .positive (![0, 0, -1] : Space)
  have hroot : ∀ p : Torus, ((F p : E3) = ‖v‖⁻¹ • v) ↔ p = r :=
    (original_based_meridian_negative_ray_unique m).2.1
  have hF : MapsTo F ({r}ᶜ : Set Torus) ({F r}ᶜ : Set Sphere2) := by
    intro p hp he
    apply hp
    exact (hroot p).mp ((congrArg (fun x : Sphere2 => (x : E3)) he).trans ((hroot r).mpr rfl))
  refine ⟨hF, sourceIso s t, source_positive s t, ?_, ?_⟩
  · change northPlaneLocalCoordinatesZ
      ((sourceIso s t).hom.hom (integralAbsoluteToRelative 2 ({point s t}ᶜ : Set Torus) torus2ClassZ)) = 1
    rw [source_positive]
    exact northPlaneLocalCoordinatesZ_positive
  · change integralRelativeHomologyMap 2 F hF
      (integralAbsoluteToRelative 2 ({r}ᶜ : Set Torus) torus2ClassZ) =
      integralAbsoluteToRelative 2 ({F r}ᶜ : Set Sphere2) (mappedTorus2ClassZ F)
    rw [← torus2ClassZ_naturality]
    exact (LinearMap.congr_fun (integralAbsoluteToRelative_natural 2 F hF) torus2ClassZ).symm

end KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussSourceLocalClass

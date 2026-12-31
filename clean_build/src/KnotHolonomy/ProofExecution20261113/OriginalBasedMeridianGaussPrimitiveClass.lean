import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussActualGerm
import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussSourceLocalClass
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization

/-! Independent comparison on the original ordered integral B−A class. The
actual neighborhood homeomorphism induces exactly the puncture-pair map;
the source calibration and the target global localization are both retained.
The output is primitivity, not a choice of target orientation sign. -/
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
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open IntegralHurewiczSphereLocalization
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussActualGerm
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussSourceLocalClass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussPrimitiveClass

private theorem local_map_is_actual (F : C(Torus, Sphere2)) (r : Torus) (y : Sphere2)
    (e : OpenPartialHomeomorph Torus Sphere2) (hr : r ∈ e.source)
    (hy : y = e r) (he : ∀ p : Torus, e p = F p)
    (hF : MapsTo F ({r}ᶜ : Set Torus) ({y}ᶜ : Set Sphere2)) :
    ∃ localIso : integralLocalHomology 2 r ≅ integralLocalHomology 2 y,
      localIso.hom.hom = integralRelativeHomologyMap 2 F hF := by
  cases hy
  let U := e.source
  let K := integralLocalHomologyNeighborhoodIso 2 r U e.open_source hr
  let localIso := integralLocalHomologyOpenPartialHomeomorphIso 2 e r hr
  let inclusion : C(U, Torus) := singularSubspaceInclusion U
  have hi : MapsTo inclusion ({(⟨r, hr⟩ : U)}ᶜ : Set U) ({r}ᶜ : Set Torus) :=
    neighborhoodPointComplement_mapsTo r U hr
  let G : C(U, Sphere2) := ⟨fun x => e x, e.continuousOn.domRestrict⟩
  have hG : MapsTo G ({(⟨r, hr⟩ : U)}ᶜ : Set U) ({e r}ᶜ : Set Sphere2) :=
    fun x hx h => hx (Subtype.ext (e.injOn x.property hr h))
  have heq : G = F.comp inclusion := by
    apply ContinuousMap.ext
    intro x
    exact he x
  have h1 : localIso.hom.hom.comp K.hom.hom = integralRelativeHomologyMap 2 G hG :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      2 e r U e.open_source hr Subset.rfl
  have hm (g₁ g₂ : C(U, Sphere2)) (h₁ : MapsTo g₁ ({(⟨r, hr⟩ : U)}ᶜ : Set U)
      ({e r}ᶜ : Set Sphere2)) (h₂ : MapsTo g₂ ({(⟨r, hr⟩ : U)}ᶜ : Set U)
      ({e r}ᶜ : Set Sphere2)) (hh : g₁ = g₂) :
      integralRelativeHomologyMap 2 g₁ h₁ = integralRelativeHomologyMap 2 g₂ h₂ := by
    cases hh
    rfl
  have h2 : integralRelativeHomologyMap 2 G hG =
      (integralRelativeHomologyMap 2 F hF).comp K.hom.hom := by
    calc
      integralRelativeHomologyMap 2 G hG =
          integralRelativeHomologyMap 2 (F.comp inclusion) (hF.comp hi) :=
        hm G _ hG _ heq
      _ = _ := integralRelativeHomologyMap_comp 2 inclusion F hi hF
  refine ⟨localIso, LinearMap.ext fun z => ?_⟩
  obtain ⟨w, hw⟩ := K.toLinearEquiv.surjective z
  change K.hom.hom w = z at hw
  have hx := LinearMap.congr_fun (h1.trans h2) w
  change localIso.hom.hom (K.hom.hom w) =
    integralRelativeHomologyMap 2 F hF (K.hom.hom w) at hx
  rwa [hw] at hx

theorem original_based_meridian_same_class_primitive :
  ∀ (m : ℕ),
    let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
    let F := orderedGauss m γ
    (gaussCoordinate F = 1 ∨ gaussCoordinate F = -1) ∧
      mappedTorus2ClassZ F ≠ 0 := by
  intro m
  let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
  let r : Torus :=
    ((((cutClock m 0 / period m : ℝ)) : LoopCircle), (((11/16 : ℝ)) : LoopCircle))
  let F : C(Torus, Sphere2) := orderedGauss m γ
  change (gaussCoordinate F = 1 ∨ gaussCoordinate F = -1) ∧
    mappedTorus2ClassZ F ≠ 0
  obtain ⟨e, hr, he⟩ := original_based_meridian_actual_germ m
  have he' : ∀ p : Torus, e p = F p := he
  obtain ⟨hF, J, _, hcal, hnat⟩ :=
    original_based_meridian_negative_ray_localizes_same_positive_class m
  obtain ⟨localIso, hI⟩ := local_map_is_actual F r (F r) e hr (he' r).symm he' hF
  let z := integralAbsoluteToRelative 2 ({r}ᶜ : Set Torus) torus2ClassZ
  let Q := J.toLinearEquiv.trans northPlaneLocalCoordinatesZ
  have hQ : Q z = 1 := hcal
  have hIz : localIso.toLinearEquiv z = spherePointGlobalToLocalZ (F r) (mappedTorus2ClassZ F) := by
    change localIso.hom.hom z = spherePointGlobalToLocalZ (F r) (mappedTorus2ClassZ F)
    rw [hI, spherePointGlobalToLocalZ_apply]
    exact hnat
  let D : ℤ ≃ₗ[ℤ] ℤ :=
    (Q.symm.trans localIso.toLinearEquiv).trans (spherePointCoordinatesZ (F r))
  have hD : D 1 = gaussCoordinate F := by
    have hz : Q.symm (1 : ℤ) = z := by
      rw [← hQ, LinearEquiv.symm_apply_apply]
    change spherePointCoordinatesZ (F r) (localIso.toLinearEquiv (Q.symm 1)) = gaussCoordinate F
    rw [hz, hIz, spherePointCoordinatesZ_global, gaussCoordinate, torus2ClassZ_naturality]
  obtain ⟨k, hk⟩ := D.surjective (1 : ℤ)
  have hmul : D k = k * D 1 := by
    calc
      D k = D (k • (1 : ℤ)) := by simp
      _ = k • D (1 : ℤ) := map_smul D k 1
      _ = k * D 1 := by simp
  have hunit : k * gaussCoordinate F = 1 := by
    rwa [← hD, ← hmul]
  refine ⟨?_, ?_⟩
  · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · intro h
    have hz : gaussCoordinate F = 0 := by
      rw [gaussCoordinate, torus2ClassZ_naturality, h, map_zero]
    rw [hz, mul_zero] at hunit
    exact zero_ne_one hunit

end KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussPrimitiveClass

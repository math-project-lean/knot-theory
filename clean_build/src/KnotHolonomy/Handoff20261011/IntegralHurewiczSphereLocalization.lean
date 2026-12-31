import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter

/-!
# The same sphere class at every original point and relative subset

Every punctured sphere is the actual contractible stereographic domain. Thus
the original absolute-to-relative map is an isomorphism at every point. The
fixed equatorial global class yields a primitive local class everywhere, and
these classes are restrictions of one class on every original relative pair.
The north-pole chart normalization remains the explicit previously proved one.
No orientation, generator, degree value or local-system certificate is an input.
-/
noncomputable section
open CategoryTheory ContinuousMap Module Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation IntegralHurewiczGaussParameter
open TargetLinkingGaussMap (Sphere2 Torus)

/-- The actual global-to-local map is an isomorphism at every original sphere point. -/
def spherePointGlobalToLocalZ (x : Sphere2) :
    HnZ 2 Sphere2 ≃ₗ[ℤ] integralLocalHomology 2 x := by
  letI : ContractibleSpace ({x}ᶜ : Set Sphere2) := spherePuncture_contractible x
  exact (integralAbsoluteToRelativeIsoOfContractible 0 ({x}ᶜ : Set Sphere2)).toLinearEquiv

theorem spherePointGlobalToLocalZ_apply (x : Sphere2) (h : HnZ 2 Sphere2) :
    spherePointGlobalToLocalZ x h = integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere2) h := rfl

/-- Local coordinates use the same fixed global equatorial normalization. -/
def spherePointCoordinatesZ (x : Sphere2) : integralLocalHomology 2 x ≃ₗ[ℤ] ℤ :=
  (spherePointGlobalToLocalZ x).symm.trans sphere2EquatorCoordinatesZ

/-- The original localization of the constructed global class, with no supplied local generator. -/
def spherePointClassZ (x : Sphere2) : integralLocalHomology 2 x :=
  spherePointGlobalToLocalZ x sphere2EquatorGeneratorZ

theorem spherePointClassZ_eq_absoluteToRelative (x : Sphere2) :
    spherePointClassZ x = integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere2) sphere2EquatorGeneratorZ := rfl

@[simp] theorem spherePointCoordinatesZ_global (x : Sphere2) (h : HnZ 2 Sphere2) :
    spherePointCoordinatesZ x (spherePointGlobalToLocalZ x h) = sphere2EquatorCoordinatesZ h := by
  change sphere2EquatorCoordinatesZ
    ((spherePointGlobalToLocalZ x).symm (spherePointGlobalToLocalZ x h)) = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem spherePointCoordinatesZ_class (x : Sphere2) :
    spherePointCoordinatesZ x (spherePointClassZ x) = 1 := by
  rw [spherePointClassZ, spherePointCoordinatesZ_global, sphere2EquatorCoordinatesZ_generator]

/-- The actual local class is nonzero at every point of the original sphere. -/
theorem spherePointClassZ_ne_zero (x : Sphere2) : spherePointClassZ x ≠ 0 := by
  intro h
  have hc := spherePointCoordinatesZ_class x
  rw [h, map_zero] at hc
  exact zero_ne_one hc

/-- Every original local class is an integer multiple of this actual localization. -/
theorem spherePointClassZ_spans (x : Sphere2) (h : integralLocalHomology 2 x) :
    spherePointCoordinatesZ x h • spherePointClassZ x = h := by
  apply (spherePointCoordinatesZ x).injective
  rw [map_zsmul, spherePointCoordinatesZ_class]
  exact mul_one _

/-- Each point-complement group has precisely these native integer coordinates. -/
theorem spherePointClassZ_multiples_bijective (x : Sphere2) :
    Function.Bijective (fun n : ℤ => n • spherePointClassZ x) := by
  constructor
  · intro n k h
    have he := congrArg (spherePointCoordinatesZ x) h
    rw [map_zsmul, map_zsmul, spherePointCoordinatesZ_class] at he
    change n * 1 = k * 1 at he
    simpa only [mul_one] using he
  · intro h
    exact ⟨spherePointCoordinatesZ x h, spherePointClassZ_spans x h⟩

/-- A single local value determines the original global class, at every actual point. -/
theorem spherePointClassZ_unique_global (x : Sphere2) (h : HnZ 2 Sphere2) :
    integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere2) h = spherePointClassZ x ↔
      h = sphere2EquatorGeneratorZ := by
  change spherePointGlobalToLocalZ x h =
    spherePointGlobalToLocalZ x sphere2EquatorGeneratorZ ↔ _
  exact (spherePointGlobalToLocalZ x).injective.eq_iff

/-- The same global class on every actual subset-complement pair. -/
def sphereSubsetClassZ (K : Set Sphere2) : integralRelativeHomology 2 Kᶜ :=
  integralAbsoluteToRelative 2 Kᶜ sphere2EquatorGeneratorZ

theorem sphereSubsetComplement_mapsTo (K : Set Sphere2) (x : Sphere2) (hx : x ∈ K) :
    MapsTo (ContinuousMap.id Sphere2) Kᶜ ({x}ᶜ : Set Sphere2) := by
  intro z hz he
  change z = x at he
  exact hz (he.symm ▸ hx)

/-- Literal coherence: all point values are restrictions of the same original relative class. -/
theorem sphereSubsetClassZ_restrict (K : Set Sphere2) (x : Sphere2) (hx : x ∈ K) :
    integralRelativeHomologyMap 2 (ContinuousMap.id Sphere2)
      (sphereSubsetComplement_mapsTo K x hx) (sphereSubsetClassZ K) = spherePointClassZ x := by
  have h := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (ContinuousMap.id Sphere2)
      (sphereSubsetComplement_mapsTo K x hx)) sphere2EquatorGeneratorZ
  rw [integralSingularHomologyMap_id] at h
  exact h.symm

/-- At north this coherent actual localization is the independently positive plane-boundary class. -/
theorem spherePointClassZ_north_positive :
    sphereNorthLocalToPlaneZ (spherePointClassZ standardNorthPoleZ) = northPlanePositiveLocalZ :=
  sphere2EquatorGeneratorZ_local_positive

/-- Every actual Gauss pushforward has the same integer coefficient in every native local sphere group. -/
theorem actualGauss2ClassZ_localization (m : ℕ) (hm : 0 < m) (i j : Fin 2) (x : Sphere2) :
    integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere2) (actualGauss2ClassZ m hm i j) =
      actualGauss2EquatorCoordinateZ m hm i j • spherePointClassZ x := by
  rw [actualGauss2ClassZ_eq_equatorCoordinate, map_zsmul]
  rfl

/-- Original normal-size invariance now uses the explicit positive-equatorial sphere normalization. -/
theorem actualGauss2EquatorCoordinateZ_size (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    sphere2EquatorCoordinatesZ
      (mappedTorus2ClassZ (TargetLinkingGaussMap.actualTargetGaussMap m hm ε hε i j)) =
      actualGauss2EquatorCoordinateZ m hm i j := by
  rw [actualTargetGaussMap_class_eq_canonical]
  rfl

/-- Literal consumer for every original allowed size, original torus cycle, and original sphere point. -/
theorem actualGauss2_pushforward_all_point_localization (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) (x : Sphere2) :
    integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere2)
      (((HnFunctorZ 2).map (TopCat.ofHom
        (TargetLinkingGaussMap.actualTargetGaussMap m hm ε hε i j))).hom torus2ClassZ) =
      actualGauss2EquatorCoordinateZ m hm i j • spherePointClassZ x := by
  rw [torus2ClassZ_naturality, actualTargetGaussMap_class_eq_canonical]
  exact actualGauss2ClassZ_localization m hm i j x

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization

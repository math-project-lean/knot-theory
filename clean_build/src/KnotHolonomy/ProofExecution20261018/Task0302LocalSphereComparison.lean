import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation

/-!
# The exact local target square for the original north-sphere chart

The source, its distinguished subspace, and a local map are arbitrary.
The global map sends only its indicated subspace into the north complement;
the local image is required to avoid the south pole.  These actual pair maps
define the local chart map directly.  The original north/south open-excision
map and the original stereographic chart give the exact relative H₂ square.

No degree, coefficient, finite sum, source embedding, or geometric supplier
is assumed.  This is the target-square part of finite relative localization.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory

namespace KnotHolonomy.ProofExecution20261018.Task0302.LocalSphereComparison

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (Sphere2)

variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U]

/-- The literal local composite, with its supplied actual south avoidance,
viewed in the original south-complement subspace. -/
def southLift (f : C(X, Sphere2)) (Q : C(U, X))
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) : C(U, SouthComplementZ) :=
  ⟨fun u => ⟨f (Q u), hSouth u⟩, (f.continuous.comp Q.continuous).subtype_mk _⟩

theorem southLift_apply (f : C(X, Sphere2)) (Q : C(U, X))
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) (u : U) :
    (southLift f Q hSouth u : Sphere2) = f (Q u) := rfl

/-- The requested local chart map is defined by the exact original
stereographic chart, not supplied as an independent comparison map. -/
def localChartMap (f : C(X, Sphere2)) (Q : C(U, X))
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) : C(U, NorthEquatorPlaneZ) :=
  (⟨spherePunctureHomeomorph (-standardNorthPoleZ),
    (spherePunctureHomeomorph (-standardNorthPoleZ)).continuous⟩ :
      C(SouthComplementZ, NorthEquatorPlaneZ)).comp (southLift f Q hSouth)

theorem localChartMap_apply (f : C(X, Sphere2)) (Q : C(U, X))
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) (u : U) :
    localChartMap f Q hSouth u = spherePunctureHomeomorph (-standardNorthPoleZ)
      ⟨f (Q u), hSouth u⟩ := rfl

theorem southLift_mapsTo (A : Set X) (B : Set U)
    (f : C(X, Sphere2)) (h : MapsTo f A NorthComplementZ)
    (Q : C(U, X)) (hQ : MapsTo Q B A)
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) :
    MapsTo (southLift f Q hSouth) B NorthSouthIntersectionZ := by
  intro u hu
  exact h (hQ hu)

/-- Nonzero chart values on the local distinguished subspace follow from
the actual global pair map and the actual local pair map. -/
theorem localChartMap_mapsTo (A : Set X) (B : Set U)
    (f : C(X, Sphere2)) (h : MapsTo f A NorthComplementZ)
    (Q : C(U, X)) (hQ : MapsTo Q B A)
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) :
    MapsTo (localChartMap f Q hSouth) B ({0}ᶜ : Set NorthEquatorPlaneZ) :=
  northChart_mapsTo.comp (southLift_mapsTo A B f h Q hQ hSouth)

/-- Cancel the original forward open-excision map against the original
sphere-to-plane local identification. -/
theorem north_excision_chart_cancellation :
    sphereNorthLocalToPlaneZ.toLinearMap.comp
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion SouthComplementZ)
        (subspaceIntersection_mapsTo NorthComplementZ SouthComplementZ)) =
      northRelativeChartZ.toLinearMap := by
  let Eexc : integralRelativeHomology 2 NorthSouthIntersectionZ ≅
      integralRelativeHomology 2 NorthComplementZ :=
    integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
      isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)
  have hEforward : Eexc.toLinearEquiv.toLinearMap =
      integralRelativeHomologyMap 2 (singularSubspaceInclusion SouthComplementZ)
        (subspaceIntersection_mapsTo NorthComplementZ SouthComplementZ) :=
    integralRelativeOpenExcisionIso_hom 2 NorthComplementZ SouthComplementZ
      isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)
  apply LinearMap.ext
  intro z
  change sphereNorthLocalToPlaneZ
    (integralRelativeHomologyMap 2 (singularSubspaceInclusion SouthComplementZ)
      (subspaceIntersection_mapsTo NorthComplementZ SouthComplementZ) z) = northRelativeChartZ z
  rw [← LinearMap.congr_fun hEforward z]
  change northRelativeChartZ (Eexc.toLinearEquiv.symm (Eexc.toLinearEquiv z)) = northRelativeChartZ z
  rw [Eexc.toLinearEquiv.symm_apply_apply]

/-- The exact original target square for arbitrary actual global/local pair
maps.  All homology maps on the two sides are induced by the displayed maps. -/
theorem local_target_comparison_relative_h2 (A : Set X) (B : Set U)
    (f : C(X, Sphere2)) (h : MapsTo f A NorthComplementZ)
    (Q : C(U, X)) (hQ : MapsTo Q B A)
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ) :
    sphereNorthLocalToPlaneZ.toLinearMap.comp
      ((integralRelativeHomologyMap 2 f h).comp (integralRelativeHomologyMap 2 Q hQ)) =
        integralRelativeHomologyMap 2 (localChartMap f Q hSouth)
          (localChartMap_mapsTo A B f h Q hQ hSouth) := by
  let g := southLift f Q hSouth
  have hg : MapsTo g B NorthSouthIntersectionZ := southLift_mapsTo A B f h Q hQ hSouth
  let iSouth : C(SouthComplementZ, Sphere2) := singularSubspaceInclusion SouthComplementZ
  have hInc : MapsTo iSouth NorthSouthIntersectionZ NorthComplementZ :=
    subspaceIntersection_mapsTo NorthComplementZ SouthComplementZ
  let χ : C(SouthComplementZ, NorthEquatorPlaneZ) :=
    ⟨spherePunctureHomeomorph (-standardNorthPoleZ),
      (spherePunctureHomeomorph (-standardNorthPoleZ)).continuous⟩
  have hχmap : northRelativeChartZ.toLinearMap =
      integralRelativeHomologyMap 2 χ northChart_mapsTo :=
    integralRelativeHomologyHomeomorphIso_hom 2
      (spherePunctureHomeomorph (-standardNorthPoleZ)) NorthSouthIntersectionZ
      ({0}ᶜ : Set NorthEquatorPlaneZ) northChart_mapsTo northChart_symm_mapsTo
  have hsquare : (integralRelativeHomologyMap 2 iSouth hInc).comp
      (integralRelativeHomologyMap 2 g hg) =
        (integralRelativeHomologyMap 2 f h).comp (integralRelativeHomologyMap 2 Q hQ) := by
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  calc
    sphereNorthLocalToPlaneZ.toLinearMap.comp
        ((integralRelativeHomologyMap 2 f h).comp (integralRelativeHomologyMap 2 Q hQ)) =
      sphereNorthLocalToPlaneZ.toLinearMap.comp
        ((integralRelativeHomologyMap 2 iSouth hInc).comp
          (integralRelativeHomologyMap 2 g hg)) :=
      congrArg (fun L => sphereNorthLocalToPlaneZ.toLinearMap.comp L) hsquare.symm
    _ = (sphereNorthLocalToPlaneZ.toLinearMap.comp
        (integralRelativeHomologyMap 2 iSouth hInc)).comp
          (integralRelativeHomologyMap 2 g hg) := rfl
    _ = northRelativeChartZ.toLinearMap.comp (integralRelativeHomologyMap 2 g hg) := by
      rw [north_excision_chart_cancellation]
    _ = (integralRelativeHomologyMap 2 χ northChart_mapsTo).comp
        (integralRelativeHomologyMap 2 g hg) := by rw [hχmap]
    _ = integralRelativeHomologyMap 2 (χ.comp g) (northChart_mapsTo.comp hg) :=
      (integralRelativeHomologyMap_comp 2 g χ hg northChart_mapsTo).symm
    _ = integralRelativeHomologyMap 2 (localChartMap f Q hSouth)
        (localChartMap_mapsTo A B f h Q hQ hSouth) := rfl

/-- Elementwise form of the same exact target square. -/
theorem local_target_comparison_apply (A : Set X) (B : Set U)
    (f : C(X, Sphere2)) (h : MapsTo f A NorthComplementZ)
    (Q : C(U, X)) (hQ : MapsTo Q B A)
    (hSouth : ∀ u : U, f (Q u) ∈ SouthComplementZ)
    (z : integralRelativeHomology 2 B) :
    sphereNorthLocalToPlaneZ
      (integralRelativeHomologyMap 2 f h (integralRelativeHomologyMap 2 Q hQ z)) =
        integralRelativeHomologyMap 2 (localChartMap f Q hSouth)
          (localChartMap_mapsTo A B f h Q hQ hSouth) z :=
  LinearMap.congr_fun (local_target_comparison_relative_h2 A B f h Q hQ hSouth) z

end KnotHolonomy.ProofExecution20261018.Task0302.LocalSphereComparison

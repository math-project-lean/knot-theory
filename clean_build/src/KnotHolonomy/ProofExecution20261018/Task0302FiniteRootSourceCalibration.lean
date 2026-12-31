import KnotHolonomy.ProofExecution20261018.Task0302FiniteGaussLocalization

/-!
# The original finite local source components in their actual ordered charts

Every chart is the restriction of the SAME orderedPointChart that calibrates
the fixed original B-A torus class.  Disjoint neighborhoods identify the literal
finite puncture subspace with the local point complement.  Canonical chart
composition and original open excision then give coefficient +1 internally;
no source coefficient or degree is an input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory

namespace KnotHolonomy.ProofExecution20261018.Task0302.FiniteRootSourceCalibration
open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap (Torus)
open IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TorusPointCalibration FiniteLocalizationNaturality FiniteSourceComponents
open FiniteGaussLocalization

local notation "P" => NorthEquatorPlaneZ
variable {k : ℕ}

/-- Restrict the literal original ordered chart to the supplied neighborhood. -/
def actualChart (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hUs : ∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) (i : Fin k) : C(U i, P) :=
  ⟨fun q => orderedPointChart (s i) (t i) q,
    ((orderedPointChart (s i) (t i)).continuousOn.mono (hUs i)).domRestrict⟩

/-- The restricted chart uses exactly the original point-chart value. -/
theorem actualChart_apply (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hUs : ∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) (i : Fin k) (q : U i) :
    actualChart s t U hUs i q = orderedPointChart (s i) (t i) (q : Torus) := rfl

/-- Actual chart injectivity supplies the same finite puncture-to-zero map. -/
theorem actualChart_mapsTo (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hUs : ∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) (i : Fin k) :
    MapsTo (actualChart s t U hUs i)
      (subspaceIntersection (Set.range (fun j => orderedPoint (s j) (t j)))ᶜ (U i))
      ({0}ᶜ : Set P) := by
  intro q hq he
  change (q : Torus) ∉ Set.range (fun j => orderedPoint (s j) (t j)) at hq
  change orderedPointChart (s i) (t i) (q : Torus) = 0 at he
  have hval : (q : Torus) = orderedPoint (s i) (t i) :=
    (orderedPointChart (s i) (t i)).injOn (hUs i q.property)
      (orderedPoint_mem_chart_source (s i) (t i))
      (he.trans (orderedPointChart_center (s i) (t i)).symm)
  exact hq ⟨i, hval.symm⟩

private theorem pointCastMap {X : Type} [TopologicalSpace X] (A : Set X)
    (y : P) (h : y = 0) (f : C(X, P))
    (hf : MapsTo f A ({y}ᶜ : Set P)) (hf0 : MapsTo f A ({0}ᶜ : Set P)) :
    (eqToIso (congrArg (fun z : P => integralLocalHomology 2 z) h)).hom.hom.comp
      (integralRelativeHomologyMap 2 f hf) = integralRelativeHomologyMap 2 f hf0 := by
  subst y
  rfl

private theorem chart_comp_point_neighborhood (s t : ℝ) (U : Set Torus)
    (hU : IsOpen U) (hpU : orderedPoint s t ∈ U)
    (hUs : U ⊆ (orderedPointChart s t).source)
    (hp0 : MapsTo
      (⟨fun q : U => orderedPointChart s t q,
        ((orderedPointChart s t).continuousOn.mono hUs).domRestrict⟩ : C(U, P))
      ({(⟨orderedPoint s t, hpU⟩ : U)}ᶜ : Set U) ({0}ᶜ : Set P)) :
    (orderedPointLocalH2Iso s t).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 2 (orderedPoint s t) U hU hpU).hom.hom =
      integralRelativeHomologyMap 2
        (⟨fun q : U => orderedPointChart s t q,
          ((orderedPointChart s t).continuousOn.mono hUs).domRestrict⟩ : C(U, P)) hp0 := by
  let e := orderedPointChart s t
  let a := orderedPoint s t
  let c : C(U, P) := ⟨fun q => e q, (e.continuousOn.mono hUs).domRestrict⟩
  have hc : MapsTo c ({(⟨a, hpU⟩ : U)}ᶜ : Set U) ({e a}ᶜ : Set P) := by
    intro q hq he
    exact hq (Subtype.ext (e.injOn (hUs q.property) (hUs hpU) he))
  have h := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
    2 e a U hU hpU hUs
  change (integralLocalHomologyOpenPartialHomeomorphIso 2 e a (hUs hpU)).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 2 a U hU hpU).hom.hom =
      integralRelativeHomologyMap 2 c hc at h
  rw [orderedPointLocalH2Iso_eq_actualChart]
  change ((eqToIso (congrArg (fun z : P => integralLocalHomology 2 z)
      (orderedPointChart_center s t))).hom.hom.comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 e a (hUs hpU)).hom.hom).comp _ = _
  rw [LinearMap.comp_assoc, h]
  exact pointCastMap _ _ (orderedPointChart_center s t) c hc hp0

/-- The actual finite-neighborhood chart map is the canonical point-chart
map after the original neighborhood-to-point inclusion. -/
theorem actualChart_comp_localPoint
    (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, orderedPoint (s i) (t i) ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hUs : ∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) (i : Fin k) :
    (orderedPointLocalH2Iso (s i) (t i)).hom.hom.comp
      (localPointMap 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
        (orderedPoint (s i) (t i)) ⟨i, rfl⟩) =
      integralRelativeHomologyMap 2 (actualChart s t U hUs i)
        (actualChart_mapsTo s t U hUs i) := by
  let a := orderedPoint (s i) (t i)
  let c := actualChart s t U hUs i
  have hc0 : MapsTo c ({(⟨a, hmem i⟩ : U i)}ᶜ : Set (U i)) ({0}ᶜ : Set P) := by
    intro q hq he
    apply hq
    apply Subtype.ext
    exact (orderedPointChart (s i) (t i)).injOn (hUs i q.property) (hUs i (hmem i))
      (he.trans (orderedPointChart_center (s i) (t i)).symm)
  have h := chart_comp_point_neighborhood (s i) (t i) (U i) (hU i) (hmem i) (hUs i) hc0
  change (orderedPointLocalH2Iso (s i) (t i)).hom.hom.comp
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion (U i))
        (neighborhoodPointComplement_mapsTo a (U i) (hmem i))) =
      integralRelativeHomologyMap 2 c hc0 at h
  have H : ∀ hi : MapsTo (singularSubspaceInclusion (U i))
        ({(⟨a, hmem i⟩ : U i)}ᶜ : Set (U i)) ({a}ᶜ : Set Torus),
      ∀ hc : MapsTo c ({(⟨a, hmem i⟩ : U i)}ᶜ : Set (U i)) ({0}ᶜ : Set P),
      (orderedPointLocalH2Iso (s i) (t i)).hom.hom.comp
        (integralRelativeHomologyMap 2 (singularSubspaceInclusion (U i)) hi) =
        integralRelativeHomologyMap 2 c hc := by
    intro hi hc
    exact h
  have hA := local_subspace_eq_pointComplement
    (Set.range (fun j => orderedPoint (s j) (t j))) (U i) a (hmem i)
    (neighborhood_puncture_unique (fun j => orderedPoint (s j) (t j)) U hmem hdisj i)
  rw [← hA] at H
  exact H _ _

/-- Each actual chart sends the original finite local torus component to
its independently fixed positive plane generator. -/
theorem actualChart_component_positive
    (s t : Fin k → ℝ) (U : Fin k → Set Torus)
    (hU : ∀ i, IsOpen (U i)) (hmem : ∀ i, orderedPoint (s i) (t i) ∈ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hUs : ∀ i, U i ⊆ (orderedPointChart (s i) (t i)).source) (i : Fin k) :
    integralRelativeHomologyMap 2 (actualChart s t U hUs i)
      (actualChart_mapsTo s t U hUs i)
      (originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i) =
      northPlanePositiveLocalZ := by
  let E := localPointEquiv 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
    (orderedPoint (s i) (t i)) ⟨i, rfl⟩ (hU i) (hmem i)
    (neighborhood_puncture_unique (fun j => orderedPoint (s j) (t j)) U hmem hdisj i)
  have hlocal : localPointMap 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
      (orderedPoint (s i) (t i)) ⟨i, rfl⟩
      (originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i) =
      integralAbsoluteToRelative 2 ({orderedPoint (s i) (t i)}ᶜ : Set Torus) torus2ClassZ := by
    change E (E.symm _) = _
    exact E.apply_symm_apply _
  have h := LinearMap.congr_fun (actualChart_comp_localPoint s t U hU hmem hdisj hUs i)
    (originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i)
  change (orderedPointLocalH2Iso (s i) (t i)).hom.hom
      (localPointMap 2 (Set.range (fun j => orderedPoint (s j) (t j))) (U i)
        (orderedPoint (s i) (t i)) ⟨i, rfl⟩
        (originalLocalTorusComponent (fun j => orderedPoint (s j) (t j)) U hU hmem hdisj i)) = _ at h
  rw [hlocal] at h
  exact h.symm.trans (original_class_orderedPoint_positive (s i) (t i))

end KnotHolonomy.ProofExecution20261018.Task0302.FiniteRootSourceCalibration

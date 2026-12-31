import KnotHolonomy.ProofExecution20261018.Task0302TorusLocalChart

/-!
# The original B-minus-A local coefficient at every ordered torus point

Translate any two real lifts of the original period-one clocks to the already
calibrated sample.  The same literal integral class is translation invariant.
The resulting isomorphism is then identified with the canonical local homology
map of the actual translated ordered chart.  The positive local generator is
the independently fixed original sphere-plane generator, never its preimage
under the class to be calibrated.  No Gauss fibre or numerical degree is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory

namespace KnotHolonomy.ProofExecution20261018.Task0302.TorusPointCalibration

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (Torus LoopCircle)
open TorusTranslation TorusLocalChart

/-- The point retains the original FIRST, SECOND clock order. -/
def orderedPoint (s t : ℝ) : Torus := ((s : LoopCircle), (t : LoopCircle))

def pointTranslation (s t : ℝ) : C(Torus, Torus) :=
  torusTranslation (3 / 4 - s) (1 / 4 - t)

def pointTranslationHomeomorph (s t : ℝ) : Torus ≃ₜ Torus :=
  Homeomorph.addRight
    ((((3 / 4 - s) : ℝ) : LoopCircle), (((1 / 4 - t) : ℝ) : LoopCircle))

theorem pointTranslation_center (s t : ℝ) :
    pointTranslation s t (orderedPoint s t) = torusSamplePoint :=
  torusTranslation_lifts_to_sample s t

theorem pointTranslation_punctures (s t : ℝ) :
    MapsTo (pointTranslation s t) ({orderedPoint s t}ᶜ : Set Torus)
      ({torusSamplePoint}ᶜ : Set Torus) := by
  intro q hq h
  apply hq
  apply (pointTranslationHomeomorph s t).injective
  exact h.trans (pointTranslation_center s t).symm

private theorem pointTranslation_symm_punctures (s t : ℝ) :
    MapsTo (pointTranslationHomeomorph s t).symm ({torusSamplePoint}ᶜ : Set Torus)
      ({orderedPoint s t}ᶜ : Set Torus) := by
  intro q hq h
  apply hq
  calc
    q = pointTranslationHomeomorph s t ((pointTranslationHomeomorph s t).symm q) :=
      ((pointTranslationHomeomorph s t).apply_symm_apply q).symm
    _ = pointTranslationHomeomorph s t (orderedPoint s t) := congrArg _ h
    _ = torusSamplePoint := pointTranslation_center s t

def pointTranslationLocalH2Iso (s t : ℝ) :
    integralLocalHomology 2 (orderedPoint s t) ≅ integralLocalHomology 2 torusSamplePoint :=
  integralRelativeHomologyHomeomorphIso 2 (pointTranslationHomeomorph s t)
    ({orderedPoint s t}ᶜ : Set Torus) ({torusSamplePoint}ᶜ : Set Torus)
    (pointTranslation_punctures s t) (pointTranslation_symm_punctures s t)

def orderedPointLocalH2Iso (s t : ℝ) :
    integralLocalHomology 2 (orderedPoint s t) ≅
      integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  pointTranslationLocalH2Iso s t ≪≫ orderedTorusLocalH2Iso

theorem pointTranslation_absoluteToRelative (s t : ℝ) :
    integralRelativeHomologyMap 2 (pointTranslation s t) (pointTranslation_punctures s t)
      (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ) =
      integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus) torus2ClassZ := by
  have hc : integralSingularHomologyMap 2 (pointTranslation s t) torus2ClassZ = torus2ClassZ :=
    torus2ClassZ_translation (3 / 4 - s) (1 / 4 - t)
  have hn := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (pointTranslation s t)
      (pointTranslation_punctures s t)) torus2ClassZ
  change integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus)
      (integralSingularHomologyMap 2 (pointTranslation s t) torus2ClassZ) = _ at hn
  rw [hc] at hn
  exact hn.symm

/-- The original literal integral B-A class has positive local image at every point. -/
theorem original_class_orderedPoint_positive (s t : ℝ) :
    (orderedPointLocalH2Iso s t).hom.hom
      (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ) =
      northPlanePositiveLocalZ := by
  change orderedTorusLocalH2Iso.hom.hom
    (integralRelativeHomologyMap 2 (pointTranslation s t) (pointTranslation_punctures s t)
      (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ)) = _
  rw [pointTranslation_absoluteToRelative]
  exact torus2ClassZ_relative_to_positiveLocal

theorem original_class_orderedPoint_coefficient_one (s t : ℝ) :
    northPlaneLocalCoordinatesZ ((orderedPointLocalH2Iso s t).hom.hom
      (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ)) = 1 := by
  rw [original_class_orderedPoint_positive]
  exact northPlaneLocalCoordinatesZ_positive

def orderedPointChart (s t : ℝ) : OpenPartialHomeomorph Torus NorthEquatorPlaneZ :=
  (pointTranslationHomeomorph s t).toOpenPartialHomeomorph.trans orderedTorusChart

theorem orderedPoint_mem_chart_source (s t : ℝ) :
    orderedPoint s t ∈ (orderedPointChart s t).source := by
  refine ⟨mem_univ _, ?_⟩
  change pointTranslation s t (orderedPoint s t) ∈ orderedTorusChart.source
  rw [pointTranslation_center]
  exact sample_mem_orderedTorusChart_source

theorem orderedPointChart_center (s t : ℝ) : orderedPointChart s t (orderedPoint s t) = 0 := by
  change orderedTorusChart (pointTranslation s t (orderedPoint s t)) = 0
  rw [pointTranslation_center, orderedTorusChart_sample]

private theorem pointCastMap {X : Type} [TopologicalSpace X] (A : Set X)
    (y : NorthEquatorPlaneZ) (h : y = 0) (f : C(X, NorthEquatorPlaneZ))
    (hf : MapsTo f A ({y}ᶜ : Set NorthEquatorPlaneZ))
    (hf0 : MapsTo f A ({0}ᶜ : Set NorthEquatorPlaneZ)) :
    (eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z) h)).hom.hom.comp
      (integralRelativeHomologyMap 2 f hf) = integralRelativeHomologyMap 2 f hf0 := by
  subst y
  rfl

private theorem chartIso_comp_neighborhood {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X NorthEquatorPlaneZ) (x : X) (hx : x ∈ e.source)
    (hzero : e x = 0)
    (hp : MapsTo
      (⟨fun q : e.source => e q, e.continuousOn.domRestrict⟩ : C(e.source, NorthEquatorPlaneZ))
      ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ({0}ᶜ : Set NorthEquatorPlaneZ)) :
    (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx ≪≫
      eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z) hzero)).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 2 x e.source e.open_source hx).hom.hom =
      integralRelativeHomologyMap 2
        (⟨fun q : e.source => e q, e.continuousOn.domRestrict⟩ : C(e.source, NorthEquatorPlaneZ)) hp := by
  let r : C(e.source, NorthEquatorPlaneZ) := ⟨fun q => e q, e.continuousOn.domRestrict⟩
  have hr : MapsTo r ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source)
      ({e x}ᶜ : Set NorthEquatorPlaneZ) := by
    intro q hq he
    exact hq (Subtype.ext (e.injOn q.property hx he))
  have h := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood 2 e x e.source
    e.open_source hx (Subset.refl e.source)
  change (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso 2 x e.source e.open_source hx).hom.hom =
      integralRelativeHomologyMap 2 r hr at h
  change ((eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z) hzero)).hom.hom.comp
    (integralLocalHomologyOpenPartialHomeomorphIso 2 e x hx).hom.hom).comp _ = _
  rw [LinearMap.comp_assoc, h]
  exact pointCastMap _ _ hzero r hr hp

/-- The calibration uses precisely the canonical map of the actual ordered chart. -/
theorem orderedPointLocalH2Iso_eq_actualChart (s t : ℝ) :
    orderedPointLocalH2Iso s t =
      integralLocalHomologyOpenPartialHomeomorphIso 2 (orderedPointChart s t)
        (orderedPoint s t) (orderedPoint_mem_chart_source s t) ≪≫
      eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z)
        (orderedPointChart_center s t)) := by
  let V : Set Torus := (orderedPointChart s t).source
  let vp : V := ⟨orderedPoint s t, orderedPoint_mem_chart_source s t⟩
  let A : Set V := {vp}ᶜ
  let W : Set Torus := orderedTorusChart.source
  let wp : W := ⟨torusSamplePoint, sample_mem_orderedTorusChart_source⟩
  let B : Set W := {wp}ᶜ
  let C : Set NorthEquatorPlaneZ := {0}ᶜ
  let Jv := integralLocalHomologyNeighborhoodIso 2 (orderedPoint s t) V
    (orderedPointChart s t).open_source (orderedPoint_mem_chart_source s t)
  let Jw := integralLocalHomologyNeighborhoodIso 2 torusSamplePoint W
    orderedTorusChart.open_source sample_mem_orderedTorusChart_source
  let iV : C(V, Torus) := singularSubspaceInclusion V
  let iW : C(W, Torus) := singularSubspaceInclusion W
  have hiV : MapsTo iV A ({orderedPoint s t}ᶜ : Set Torus) :=
    neighborhoodPointComplement_mapsTo (orderedPoint s t) V (orderedPoint_mem_chart_source s t)
  have hiW : MapsTo iW B ({torusSamplePoint}ᶜ : Set Torus) :=
    neighborhoodPointComplement_mapsTo torusSamplePoint W sample_mem_orderedTorusChart_source
  have hJv : Jv.hom.hom = integralRelativeHomologyMap 2 iV hiV := rfl
  have hJw : Jw.hom.hom = integralRelativeHomologyMap 2 iW hiW := rfl
  let g : C(V, W) := ⟨fun q => ⟨pointTranslation s t q, q.property.2⟩,
    ((pointTranslation s t).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g A B := by
    intro q hq he
    apply hq
    apply Subtype.ext
    apply (pointTranslationHomeomorph s t).injective
    have hv : pointTranslation s t q = torusSamplePoint :=
      congrArg (fun z : W => (z : Torus)) he
    exact hv.trans (pointTranslation_center s t).symm
  let r : C(W, NorthEquatorPlaneZ) :=
    ⟨fun q => orderedTorusChart q, orderedTorusChart.continuousOn.domRestrict⟩
  have hr : MapsTo r B C := by
    intro q hq he
    exact hq (Subtype.ext (orderedTorusChart.injOn q.property sample_mem_orderedTorusChart_source
      (he.trans orderedTorusChart_sample.symm)))
  have hsample : orderedTorusLocalH2Iso.hom.hom.comp Jw.hom.hom =
      integralRelativeHomologyMap 2 r hr :=
    chartIso_comp_neighborhood orderedTorusChart torusSamplePoint
      sample_mem_orderedTorusChart_source orderedTorusChart_sample hr
  have htransport :
      (integralRelativeHomologyMap 2 (pointTranslation s t) (pointTranslation_punctures s t)).comp
        Jv.hom.hom = Jw.hom.hom.comp (integralRelativeHomologyMap 2 g hg) := by
    rw [hJv, hJw, ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  let F : C(V, NorthEquatorPlaneZ) :=
    ⟨fun q => orderedPointChart s t q, (orderedPointChart s t).continuousOn.domRestrict⟩
  have hF : MapsTo F A C := by
    intro q hq he
    exact hq (Subtype.ext ((orderedPointChart s t).injOn q.property
      (orderedPoint_mem_chart_source s t) (he.trans (orderedPointChart_center s t).symm)))
  have hsource : (orderedPointLocalH2Iso s t).hom.hom.comp Jv.hom.hom =
      integralRelativeHomologyMap 2 F hF := by
    change (orderedTorusLocalH2Iso.hom.hom.comp
      (integralRelativeHomologyMap 2 (pointTranslation s t) (pointTranslation_punctures s t))).comp
      Jv.hom.hom = _
    rw [LinearMap.comp_assoc, htransport, ← LinearMap.comp_assoc, hsample,
      ← integralRelativeHomologyMap_comp]
    rfl
  have hcanonical :
      (integralLocalHomologyOpenPartialHomeomorphIso 2 (orderedPointChart s t)
        (orderedPoint s t) (orderedPoint_mem_chart_source s t) ≪≫
        eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z)
          (orderedPointChart_center s t))).hom.hom.comp Jv.hom.hom =
      integralRelativeHomologyMap 2 F hF :=
    chartIso_comp_neighborhood (orderedPointChart s t) (orderedPoint s t)
      (orderedPoint_mem_chart_source s t) (orderedPointChart_center s t) hF
  apply CategoryTheory.Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz : Jv.hom.hom (Jv.inv.hom z) = z :=
    congrArg (fun k => k.hom z) Jv.inv_hom_id
  have h := (LinearMap.congr_fun hsource (Jv.inv.hom z)).trans
    (LinearMap.congr_fun hcanonical (Jv.inv.hom z)).symm
  simpa only [LinearMap.comp_apply, hz] using h

theorem original_class_actual_orderedPointChart_positive (s t : ℝ) :
    (integralLocalHomologyOpenPartialHomeomorphIso 2 (orderedPointChart s t)
      (orderedPoint s t) (orderedPoint_mem_chart_source s t) ≪≫
      eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z)
        (orderedPointChart_center s t))).hom.hom
      (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ) =
      northPlanePositiveLocalZ := by
  rw [← orderedPointLocalH2Iso_eq_actualChart]
  exact original_class_orderedPoint_positive s t

theorem original_class_actual_orderedPointChart_coefficient_one (s t : ℝ) :
    northPlaneLocalCoordinatesZ
      ((integralLocalHomologyOpenPartialHomeomorphIso 2 (orderedPointChart s t)
        (orderedPoint s t) (orderedPoint_mem_chart_source s t) ≪≫
        eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z)
          (orderedPointChart_center s t))).hom.hom
        (integralAbsoluteToRelative 2 ({orderedPoint s t}ᶜ : Set Torus) torus2ClassZ)) = 1 := by
  rw [original_class_actual_orderedPointChart_positive]
  exact northPlaneLocalCoordinatesZ_positive

end KnotHolonomy.ProofExecution20261018.Task0302.TorusPointCalibration

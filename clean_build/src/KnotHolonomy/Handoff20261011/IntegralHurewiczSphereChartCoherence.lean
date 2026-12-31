import KnotHolonomy.Handoff20261011.IntegralHurewiczChartCoherence
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartOrientation

/-!
# The same global sphere class is positive in every point of its actual north chart

The original neighborhood, pair-excision and stereographic maps are compared
as literal relative homology maps. Normalized chart coordinates of the same
global class are then constant by the original closed-ball translation proof.
The independent positive local class is fixed by the positive complex circle;
the determinant is that of the original inverse chart in the literal e0,e1 order.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartCoherence
open DifferentialGeometry.Topology
open IntegralHurewiczChartCoherence IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereChartOrientation
open TargetLinkingGaussMap (E3 Sphere2)

universe u
variable {X E : Type u} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The literal original chart, translated by its value at the specified point. -/
def centeredChartOnSourceZ (e : OpenPartialHomeomorph X E) (x : X) : C(e.source, E) :=
  ⟨fun z => e z - e x, e.continuousOn.domRestrict.sub continuous_const⟩

theorem centeredChartOnSourceZ_mapsTo (e : OpenPartialHomeomorph X E) (x : X)
    (hx : x ∈ e.source) :
    MapsTo (centeredChartOnSourceZ e x) ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source)
      ({0}ᶜ : Set E) := by
  intro z hz h
  apply hz
  apply Subtype.ext
  exact e.injOn z.property hx (sub_eq_zero.mp h)

/-- Normalized local chart transport commutes with the actual source inclusion. -/
theorem chartLocalNormalization_on_sourceZ (n : ℕ) (e : OpenPartialHomeomorph X E)
    (x : X) (hx : x ∈ e.source)
    (c : integralLocalHomology n (⟨x, hx⟩ : e.source)) :
    integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e x)))
      (chartZeroTranslation_mapsToZ (e x))
      ((integralLocalHomologyOpenPartialHomeomorphIso n e x hx).hom.hom
        ((integralLocalHomologyNeighborhoodIso n x e.source e.open_source hx).hom.hom c)) =
      integralRelativeHomologyMap n (centeredChartOnSourceZ e x)
        (centeredChartOnSourceZ_mapsTo e x hx) c := by
  have h := LinearMap.congr_fun
    (integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n e x e.source e.open_source hx Subset.rfl) c
  have hh := congrArg
    (integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e x)))
      (chartZeroTranslation_mapsToZ (e x))) h
  have hc :
      (integralRelativeHomologyMap n (toContinuousMap (Homeomorph.subRight (e x)))
        (chartZeroTranslation_mapsToZ (e x))).comp
        (integralRelativeHomologyMap n
          (⟨fun z : e.source => e z, e.continuousOn.domRestrict⟩ : C(e.source, E))
          (show MapsTo (fun z : e.source => e z) ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source)
            ({e x}ᶜ : Set E) from fun z hz he => hz (Subtype.ext (e.injOn z.property hx he)))) =
        integralRelativeHomologyMap n (centeredChartOnSourceZ e x)
          (centeredChartOnSourceZ_mapsTo e x hx) := by
    rw [← integralRelativeHomologyMap_comp]
    rfl
  exact hh.trans (LinearMap.congr_fun hc c)

/-- The actual south-pole stereographic map, with no chart selected by choice. -/
def northStereographicZ : OpenPartialHomeomorph Sphere2 NorthEquatorPlaneZ :=
  stereographic (norm_eq_of_mem_sphere (-standardNorthPoleZ))

@[simp] theorem northStereographicZ_source : northStereographicZ.source = SouthComplementZ := rfl
@[simp] theorem northStereographicZ_target : northStereographicZ.target = univ := rfl

theorem northStereographicZ_mem : standardNorthPoleZ ∈ northStereographicZ.source :=
  unitSphere_ne_antipode standardNorthPoleZ

@[simp] theorem northStereographicZ_north : northStereographicZ standardNorthPoleZ = 0 :=
  stereographic_neg_apply standardNorthPoleZ

theorem centeredNorthChartZ_eq_original :
    centeredChartOnSourceZ northStereographicZ standardNorthPoleZ =
      toContinuousMap (spherePunctureHomeomorph (-standardNorthPoleZ)) := by
  apply ContinuousMap.ext
  intro z
  change northStereographicZ (z : Sphere2) - northStereographicZ standardNorthPoleZ = _
  rw [northStereographicZ_north, sub_zero]
  rfl

/-- The two literal descriptions of deleting the same point are related by the identity map. -/
def northIntersectionLocalZ :
    integralRelativeHomology 2 NorthSouthIntersectionZ →ₗ[ℤ]
      integralLocalHomology 2 (⟨standardNorthPoleZ, northStereographicZ_mem⟩ : SouthComplementZ) :=
  integralRelativeHomologyMap 2 (ContinuousMap.id SouthComplementZ)
    (show MapsTo (ContinuousMap.id SouthComplementZ) NorthSouthIntersectionZ
      ({(⟨standardNorthPoleZ, northStereographicZ_mem⟩ : SouthComplementZ)}ᶜ : Set SouthComplementZ)
      from fun z hz he => hz (congrArg Subtype.val he))

/-- Actual neighborhood transport of that identity map is exactly the original open-excision map. -/
theorem northIntersectionLocalZ_excision :
    (integralLocalHomologyNeighborhoodIso 2 standardNorthPoleZ SouthComplementZ
      isOpen_compl_singleton northStereographicZ_mem).hom.hom.comp northIntersectionLocalZ =
      (integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
        isOpen_compl_singleton isOpen_compl_singleton
        (spherePunctures_cover standardNorthPoleZ)).hom.hom := by
  change (integralRelativeHomologyMap 2 (singularSubspaceInclusion SouthComplementZ) _).comp
      (integralRelativeHomologyMap 2 (ContinuousMap.id SouthComplementZ) _) =
    integralRelativeHomologyMap 2 (singularSubspaceInclusion SouthComplementZ) _
  rw [← integralRelativeHomologyMap_comp]
  rfl

/-- Equal actual pair maps induce equal native relative maps, with the pair witnesses retained. -/
theorem nativeRelativeMap_congrZ {V W : Type u} [TopologicalSpace V] [TopologicalSpace W]
    (n : ℕ) {A : Set V} {B : Set W} (f g : C(V, W))
    (hf : MapsTo f A B) (hg : MapsTo g A B) (h : f = g) :
    integralRelativeHomologyMap n f hf = integralRelativeHomologyMap n g hg := by
  cases h
  rfl

/-- Native functoriality identifies the literal centered chart followed by the original identity pair map. -/
theorem centeredNorthRelativeMap_comp_identityZ :
    (integralRelativeHomologyMap 2 (centeredChartOnSourceZ northStereographicZ standardNorthPoleZ)
      (centeredChartOnSourceZ_mapsTo northStereographicZ standardNorthPoleZ northStereographicZ_mem)).comp
      northIntersectionLocalZ = northRelativeChartZ.toLinearMap := by
  let f := centeredChartOnSourceZ northStereographicZ standardNorthPoleZ
  let g := toContinuousMap (spherePunctureHomeomorph (-standardNorthPoleZ))
  let hi : MapsTo (ContinuousMap.id SouthComplementZ) NorthSouthIntersectionZ
      ({(⟨standardNorthPoleZ, northStereographicZ_mem⟩ : SouthComplementZ)}ᶜ : Set SouthComplementZ) :=
    fun z hz he => hz (congrArg Subtype.val he)
  let hf := centeredChartOnSourceZ_mapsTo northStereographicZ standardNorthPoleZ northStereographicZ_mem
  have hc := integralRelativeHomologyMap_comp 2 (ContinuousMap.id SouthComplementZ) f hi hf
  have he : f.comp (ContinuousMap.id SouthComplementZ) = g :=
    (ContinuousMap.comp_id f).trans centeredNorthChartZ_eq_original
  have hm := nativeRelativeMap_congrZ 2 (f.comp (ContinuousMap.id SouthComplementZ)) g
    (hf.comp hi) northChart_mapsTo he
  exact hc.symm.trans hm

/-- The same original chart local map agrees with the independently constructed pair chart. -/
theorem northNormalizedLocalZ_eq_relativeChart (c : integralRelativeHomology 2 NorthSouthIntersectionZ) :
    integralRelativeHomologyMap 2
      (toContinuousMap (Homeomorph.subRight (northStereographicZ standardNorthPoleZ)))
      (chartZeroTranslation_mapsToZ (northStereographicZ standardNorthPoleZ))
      ((integralLocalHomologyOpenPartialHomeomorphIso 2 northStereographicZ standardNorthPoleZ
          northStereographicZ_mem).hom.hom
        ((integralLocalHomologyNeighborhoodIso 2 standardNorthPoleZ SouthComplementZ
          isOpen_compl_singleton northStereographicZ_mem).hom.hom (northIntersectionLocalZ c))) =
      northRelativeChartZ c := by
  have h := chartLocalNormalization_on_sourceZ 2 northStereographicZ standardNorthPoleZ
    northStereographicZ_mem (northIntersectionLocalZ c)
  exact h.trans (LinearMap.congr_fun centeredNorthRelativeMap_comp_identityZ c)

/-- The generic actual chart normalization agrees with the original north-pole calibration. -/
theorem northChartZeroImageZ_eq_local (a : integralSingularHomology 2 Sphere2) :
    chartZeroImageZ 2 northStereographicZ standardNorthPoleZ northStereographicZ_mem a =
      sphereNorthLocalToPlaneZ (integralAbsoluteToRelative 2 NorthComplementZ a) := by
  let J := integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover standardNorthPoleZ)
  let c := J.inv.hom (integralAbsoluteToRelative 2 NorthComplementZ a)
  have hJ :
      (integralLocalHomologyNeighborhoodIso 2 standardNorthPoleZ SouthComplementZ
        isOpen_compl_singleton northStereographicZ_mem).hom.hom (northIntersectionLocalZ c) =
      integralAbsoluteToRelative 2 NorthComplementZ a := by
    have h := LinearMap.congr_fun northIntersectionLocalZ_excision c
    exact h.trans (congrArg (fun f => f.hom (integralAbsoluteToRelative 2 NorthComplementZ a))
      J.inv_hom_id)
  have h := northNormalizedLocalZ_eq_relativeChart c
  rw [hJ] at h
  exact h

/-- Every point of the same actual chart carries the independently positive local class. -/
theorem northChartZeroImageZ_generator_positive (x : Sphere2) (hx : x ∈ northStereographicZ.source) :
    chartZeroImageZ 2 northStereographicZ x hx sphere2EquatorGeneratorZ = northPlanePositiveLocalZ := by
  have h := chartZeroImageZ_constant 2 northStereographicZ northStereographicZ_target
    standardNorthPoleZ x northStereographicZ_mem hx sphere2EquatorGeneratorZ
  rw [northChartZeroImageZ_eq_local, sphere2EquatorGeneratorZ_local_positive] at h
  exact h

/-- Actual inverse coordinates return the identical original sphere point. -/
theorem northChartInverseE3Z_at_chart (x : Sphere2) (hx : x ∈ northStereographicZ.source) :
    northChartInverseE3Z (northStereographicZ x) = (x : E3) :=
  congrArg (fun z : SouthComplementZ => ((z : Sphere2) : E3))
    ((spherePunctureHomeomorph (-standardNorthPoleZ)).symm_apply_apply (⟨x, hx⟩ : SouthComplementZ))

/-- Literal local class and actual outward-positive derivative frame, on the same chart and point. -/
theorem northChart_generator_and_outward_frame (x : Sphere2) (hx : x ∈ northStereographicZ.source) :
    chartZeroImageZ 2 northStereographicZ x hx sphere2EquatorGeneratorZ = northPlanePositiveLocalZ ∧
      northChartInverseE3Z (northStereographicZ x) = (x : E3) ∧
      0 < (northInverseOutwardFrameZ (northStereographicZ x)).det :=
  ⟨northChartZeroImageZ_generator_positive x hx, northChartInverseE3Z_at_chart x hx,
    northInverseOutwardFrameZ_det_pos (northStereographicZ x)⟩

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartCoherence

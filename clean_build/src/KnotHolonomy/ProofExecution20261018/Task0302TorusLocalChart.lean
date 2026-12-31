import KnotHolonomy.ProofExecution20261018.Task0302SquarePositiveLocal
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Complex.Basic

/-! The original ordered quotient clocks give an actual chart only near the
sample. Neighborhood isomorphisms connect its local H2 map to the original
square pair map; the whole B simplex is never assumed to lie in this chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ProofExecution20261018.Task0302.TorusLocalChart
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (LoopCircle Torus)
open DifferentialGeometry.Topology
open SquarePair TorusTranslation
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def realSample : ℝ × ℝ := (3 / 4, 1 / 4)

private def quotientChart : OpenPartialHomeomorph (ℝ × ℝ) Torus :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0)

private def centeredCoordinates : (ℝ × ℝ) ≃ₜ NorthEquatorPlaneZ :=
  ((Homeomorph.addRight (-realSample)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph).trans
      complexNorthEquatorIsometryZ.toHomeomorph

/-- The actual two ordered original period-one quotient clocks, centered by the original J. -/
def orderedTorusChart : OpenPartialHomeomorph Torus NorthEquatorPlaneZ :=
  quotientChart.symm.transHomeomorph centeredCoordinates

private theorem realSample_mem : realSample ∈ quotientChart.source := by
  change ((3 / 4 : ℝ) ∈ Ioo 0 (0 + 1)) ∧ ((1 / 4 : ℝ) ∈ Ioo 0 (0 + 1))
  norm_num

private theorem quotientChart_realSample : quotientChart realSample = torusSamplePoint := rfl

/-- The original torus sample is in this actual open chart source. -/
theorem sample_mem_orderedTorusChart_source : torusSamplePoint ∈ orderedTorusChart.source := by
  change torusSamplePoint ∈ quotientChart.target
  rw [← quotientChart_realSample]
  exact quotientChart.map_source realSample_mem

/-- The original sample, with its original ordered clocks, has chart coordinate zero. -/
theorem orderedTorusChart_sample : orderedTorusChart torusSamplePoint = 0 := by
  change centeredCoordinates (quotientChart.symm torusSamplePoint) = 0
  rw [← quotientChart_realSample, quotientChart.left_inv realSample_mem]
  simp [centeredCoordinates, realSample]

private def squareInterior : Set SquareCarrier :=
  {x | 0 < (x.1 : ℝ) ∧ (x.1 : ℝ) < 1 ∧ 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1}

private theorem squareInterior_open : IsOpen squareInterior := by
  have hx : Continuous (fun x : SquareCarrier => (x.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun x : SquareCarrier => (x.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (isOpen_lt continuous_const hx).inter
    ((isOpen_lt hx continuous_const).inter
      ((isOpen_lt continuous_const hy).inter (isOpen_lt hy continuous_const)))

private theorem squareSample_mem_interior : squareSamplePoint ∈ squareInterior := by
  change (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1
  norm_num

private theorem realPoint_mem_quotientChart (x : SquareCarrier) (hx : x ∈ squareInterior) :
    ((x.1 : ℝ), (x.2 : ℝ)) ∈ quotientChart.source := by
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  change ((x.1 : ℝ) ∈ Ioo 0 (0 + 1)) ∧ ((x.2 : ℝ) ∈ Ioo 0 (0 + 1))
  simp only [zero_add]
  change ((0 : ℝ) < (x.1 : ℝ) ∧ (x.1 : ℝ) < 1) ∧
    ((0 : ℝ) < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1)
  exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩

private theorem squareInterior_mapsTo_chartSource :
    MapsTo torusSquare squareInterior orderedTorusChart.source := by
  intro x hx
  change quotientChart ((x.1 : ℝ), (x.2 : ℝ)) ∈ quotientChart.target
  exact quotientChart.map_source (realPoint_mem_quotientChart x hx)

private theorem orderedTorusChart_on_squareInterior (x : SquareCarrier)
    (hx : x ∈ squareInterior) :
    orderedTorusChart (torusSquare x) = squareNorthPlaneMap x := by
  have hq : quotientChart ((x.1 : ℝ), (x.2 : ℝ)) = torusSquare x := rfl
  change centeredCoordinates (quotientChart.symm (torusSquare x)) = _
  rw [← hq, quotientChart.left_inv (realPoint_mem_quotientChart x hx)]
  simp [centeredCoordinates, realSample, squareNorthPlaneMap,
    Complex.equivRealProdCLM_symm_apply, sub_eq_add_neg, mul_comm]

private def rawChartIso : integralLocalHomology 2 torusSamplePoint ≅
    integralLocalHomology 2 (orderedTorusChart torusSamplePoint) :=
  integralLocalHomologyOpenPartialHomeomorphIso 2 orderedTorusChart torusSamplePoint
    sample_mem_orderedTorusChart_source

private def pointToZero : integralLocalHomology 2 (orderedTorusChart torusSamplePoint) ≅
    integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  eqToIso (congrArg (fun y : NorthEquatorPlaneZ => integralLocalHomology 2 y)
    orderedTorusChart_sample)

/-- The original local chart isomorphism, followed by transport of its actual sample coordinate to zero. -/
def orderedTorusLocalH2Iso : integralLocalHomology 2 torusSamplePoint ≅
    integralLocalHomology 2 (0 : NorthEquatorPlaneZ) := rawChartIso ≪≫ pointToZero

private abbrev U := squareInterior
private abbrev V := orderedTorusChart.source
private def uPoint : U := ⟨squareSamplePoint, squareSample_mem_interior⟩
private def vPoint : V := ⟨torusSamplePoint, sample_mem_orderedTorusChart_source⟩
private def restrictedTorusSquare : C(U, V) :=
  singularPairRestriction torusSquare squareInterior_mapsTo_chartSource
private def restrictedChart : C(V, NorthEquatorPlaneZ) :=
  ⟨fun x => orderedTorusChart x, orderedTorusChart.continuousOn.domRestrict⟩

private theorem restrictedTorusSquare_punctures :
    MapsTo restrictedTorusSquare ({uPoint}ᶜ : Set U) ({vPoint}ᶜ : Set V) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  apply (torusSquare_eq_sample_iff x).mp
  exact congrArg (fun y : V => (y : Torus)) h

private theorem restrictedChart_punctures_raw :
    MapsTo restrictedChart ({vPoint}ᶜ : Set V)
      ({orderedTorusChart torusSamplePoint}ᶜ : Set NorthEquatorPlaneZ) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  exact orderedTorusChart.injOn x.property sample_mem_orderedTorusChart_source h

private theorem restrictedChart_punctures_zero :
    MapsTo restrictedChart ({vPoint}ᶜ : Set V) ({0}ᶜ : Set NorthEquatorPlaneZ) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  exact orderedTorusChart.injOn x.property sample_mem_orderedTorusChart_source
    (h.trans orderedTorusChart_sample.symm)

/-- Only equality transport of the same actual target point, not a new homology map. -/
private theorem pointCast_relativeMap (y : NorthEquatorPlaneZ) (h : y = 0)
    (f : C(V, NorthEquatorPlaneZ))
    (hf : MapsTo f ({vPoint}ᶜ : Set V) ({y}ᶜ : Set NorthEquatorPlaneZ))
    (hf0 : MapsTo f ({vPoint}ᶜ : Set V) ({0}ᶜ : Set NorthEquatorPlaneZ)) :
    (eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z) h)).hom.hom.comp
      (integralRelativeHomologyMap 2 f hf) = integralRelativeHomologyMap 2 f hf0 := by
  subst y
  rfl

private theorem restricted_comp_eq_northPlane :
    restrictedChart.comp restrictedTorusSquare =
      squareNorthPlaneMap.comp (singularSubspaceInclusion U) := by
  apply ContinuousMap.ext
  intro x
  exact orderedTorusChart_on_squareInterior x x.property

/-- The actual local chart map agrees with the original square pair map, proved only on an open sample neighborhood. -/
theorem orderedTorusLocalH2Iso_comp_square :
    orderedTorusLocalH2Iso.hom.hom.comp
      (integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures) =
    integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures := by
  let Js := integralLocalHomologyNeighborhoodIso 2 squareSamplePoint U
    squareInterior_open squareSample_mem_interior
  let Jt := integralLocalHomologyNeighborhoodIso 2 torusSamplePoint V
    orderedTorusChart.open_source sample_mem_orderedTorusChart_source
  have hnat : (integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures).comp
      Js.hom.hom = Jt.hom.hom.comp
        (integralRelativeHomologyMap 2 restrictedTorusSquare restrictedTorusSquare_punctures) := by
    have h := integralLocalHomologyNeighborhoodIso_map 2 torusSquare squareSamplePoint
      torusSquare_mapsTo_punctures U V squareInterior_open orderedTorusChart.open_source
      squareInterior_mapsTo_chartSource squareSample_mem_interior
    change (integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures).comp
      Js.hom.hom = Jt.hom.hom.comp
        (integralRelativeHomologyMap 2 restrictedTorusSquare restrictedTorusSquare_punctures) at h
    exact h
  have hraw : rawChartIso.hom.hom.comp Jt.hom.hom =
      integralRelativeHomologyMap 2 restrictedChart restrictedChart_punctures_raw := by
    have h := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood 2
      orderedTorusChart torusSamplePoint V orderedTorusChart.open_source
      sample_mem_orderedTorusChart_source (Subset.refl V)
    change rawChartIso.hom.hom.comp Jt.hom.hom =
      integralRelativeHomologyMap 2 restrictedChart restrictedChart_punctures_raw at h
    exact h
  have hchart : orderedTorusLocalH2Iso.hom.hom.comp Jt.hom.hom =
      integralRelativeHomologyMap 2 restrictedChart restrictedChart_punctures_zero := by
    change (pointToZero.hom.hom.comp rawChartIso.hom.hom).comp Jt.hom.hom = _
    rw [LinearMap.comp_assoc, hraw]
    exact pointCast_relativeMap (orderedTorusChart torusSamplePoint) orderedTorusChart_sample
      restrictedChart restrictedChart_punctures_raw restrictedChart_punctures_zero
  have hpre : (orderedTorusLocalH2Iso.hom.hom.comp
      (integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures)).comp
        Js.hom.hom =
      (integralRelativeHomologyMap 2 squareNorthPlaneMap
        squareNorthPlaneMap_mapsTo_punctures).comp Js.hom.hom := by
    rw [LinearMap.comp_assoc, hnat, ← LinearMap.comp_assoc, hchart,
      ← integralRelativeHomologyMap_comp]
    have hcongr (f g : C(U, NorthEquatorPlaneZ)) (h : f = g)
        (hf : MapsTo f ({uPoint}ᶜ : Set U) ({0}ᶜ : Set NorthEquatorPlaneZ))
        (hg : MapsTo g ({uPoint}ᶜ : Set U) ({0}ᶜ : Set NorthEquatorPlaneZ)) :
        integralRelativeHomologyMap 2 f hf = integralRelativeHomologyMap 2 g hg := by
      subst g
      rfl
    refine (hcongr (restrictedChart.comp restrictedTorusSquare)
      (squareNorthPlaneMap.comp (singularSubspaceInclusion U)) restricted_comp_eq_northPlane
      (restrictedChart_punctures_zero.comp restrictedTorusSquare_punctures)
      (squareNorthPlaneMap_mapsTo_punctures.comp
        (neighborhoodPointComplement_mapsTo squareSamplePoint U squareSample_mem_interior))).trans ?_
    change integralRelativeHomologyMap 2
        (squareNorthPlaneMap.comp (singularSubspaceInclusion U))
        (squareNorthPlaneMap_mapsTo_punctures.comp
          (neighborhoodPointComplement_mapsTo squareSamplePoint U squareSample_mem_interior)) =
      (integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures).comp
        (integralRelativeHomologyMap 2 (singularSubspaceInclusion U)
          (neighborhoodPointComplement_mapsTo squareSamplePoint U squareSample_mem_interior))
    exact integralRelativeHomologyMap_comp 2 (singularSubspaceInclusion U)
      squareNorthPlaneMap (neighborhoodPointComplement_mapsTo squareSamplePoint U
        squareSample_mem_interior) squareNorthPlaneMap_mapsTo_punctures
  apply LinearMap.ext
  intro z
  have hJs : Js.hom.hom (Js.inv.hom z) = z := by
    change (Js.inv ≫ Js.hom).hom z = z
    rw [Js.inv_hom_id]
    rfl
  have hz := DFunLike.congr_fun hpre (Js.inv.hom z)
  simpa only [LinearMap.comp_apply, hJs] using hz

/-- The original torus B relative class maps to the independently fixed original north-plane positive class. -/
theorem torusTriangleBRelativeClass_to_positiveLocal :
    orderedTorusLocalH2Iso.hom.hom TorusRelativeTriangle.triangleBRelativeClass =
      northPlanePositiveLocalZ := by
  calc
    _ = orderedTorusLocalH2Iso.hom.hom
        (integralRelativeHomologyMap 2 torusSquare torusSquare_mapsTo_punctures
          squareTriangleBRelativeClass) :=
      congrArg orderedTorusLocalH2Iso.hom.hom
        torusSquare_relativeHomologyMap_squareTriangleBRelativeClass.symm
    _ = integralRelativeHomologyMap 2 squareNorthPlaneMap squareNorthPlaneMap_mapsTo_punctures
        squareTriangleBRelativeClass :=
      LinearMap.congr_fun orderedTorusLocalH2Iso_comp_square squareTriangleBRelativeClass
    _ = northPlanePositiveLocalZ := SquarePositiveLocal.squareNorthPlane_relativeImage_eq_positiveLocal

/-- The actual original B-A torus class, projected to its original point-complement relative group. -/
theorem torus2ClassZ_relative_to_positiveLocal :
    orderedTorusLocalH2Iso.hom.hom
      (integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus) torus2ClassZ) =
        northPlanePositiveLocalZ := by
  rw [TorusRelativeTriangle.torus2ClassZ_absoluteToRelative_eq_triangleBRelativeClass]
  exact torusTriangleBRelativeClass_to_positiveLocal

/-- Coordinate one in the existing original north-plane coordinates, obtained after the actual ordered chart comparison. -/
theorem torus2ClassZ_relative_coordinate_one :
    northPlaneLocalCoordinatesZ (orderedTorusLocalH2Iso.hom.hom
      (integralAbsoluteToRelative 2 ({torusSamplePoint}ᶜ : Set Torus) torus2ClassZ)) = 1 := by
  rw [torus2ClassZ_relative_to_positiveLocal]
  exact northPlaneLocalCoordinatesZ_positive

#check orderedTorusChart
#check sample_mem_orderedTorusChart_source
#check orderedTorusChart_sample
#check orderedTorusLocalH2Iso
#check orderedTorusLocalH2Iso_comp_square
#check torusTriangleBRelativeClass_to_positiveLocal
#check torus2ClassZ_relative_to_positiveLocal
#check torus2ClassZ_relative_coordinate_one
#print axioms orderedTorusChart
#print axioms sample_mem_orderedTorusChart_source
#print axioms orderedTorusChart_sample
#print axioms orderedTorusLocalH2Iso
#print axioms orderedTorusLocalH2Iso_comp_square
#print axioms torusTriangleBRelativeClass_to_positiveLocal
#print axioms torus2ClassZ_relative_to_positiveLocal
#print axioms torus2ClassZ_relative_coordinate_one

#print orderedTorusLocalH2Iso_comp_square
#print torus2ClassZ_relative_to_positiveLocal

end KnotHolonomy.ProofExecution20261018.Task0302.TorusLocalChart

import KnotHolonomy.ContractRevision20261026.NativeActualReferencePrerequisitesBundle
import KnotHolonomy.ContractRevision20261026.NativeActualFinalNormalConventionBundle
import KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeBundle

/-!
Actual B-dependent atlas prerequisite owner, proof-repair candidate002.
All 74 original public headers, guards, options, imports, signs, norms, metrics,
determinants, radii and quantifiers are unchanged from candidate001. Four proof
sites now use literal definitional changes instead of asking rw/simp to generate
equations for the external deckCircle and deckCoordinates definitions.
Candidate001 passed SOURCE and AUDIT but failed the full-owned name gate on two
already occupied external equation names; SAME_SOURCE was not executed.
This repaired candidate is UNEXECUTED and has no new qualification or adoption.
The full atlas/model union still has72 further declarations and the full atlas,
joint Raw, weighted transport and original nine obligations remain separate.
No native resource ceiling or gate is altered by this assembly.
-/


section ActualAtlasExactBody01

/-!
Explicit NEW normal charts for the joint existential construction. Their
targets are the intersections of the original final targets with the actual
B-dependent normal neighborhood. All forward and inverse chart functions,
the original ambient metric, whole-model surface metrics and normal
connections stay literal. The original fixed-D reference goal is separate.

The restriction is carried through the original cone/product/volume and
positive/angular contracts. The whole selected neighborhood is still covered,
and the literal radius-preserving cover retains its entire deck orbits.
No global F_L or original full end-tube formula is altered.

Unexecuted candidate over the pending78 owner. This file does not claim an
orbifold atlas, its killing-gauge frame, a reference connection, or Raw.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartOrientationOperations
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261026
open NativeActualFinalConeMetricData NativeActualOriginalMetricGoal
open NativeActualFinalNormalConvention NativeActualMetricVolumeMeasure
open NativeActualBoundaryRelativeReduction NativeActualSectionNormalSupport
open NativeActualSectionUnitaryFrame


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalCharts

universe u
variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Literal restriction to a target open set, using the already qualified
original source-restriction constructor. -/
def actualTargetRestrictedNormalChart (G : Geometry d) (C : AdaptedNormalChart G)
    (U : TopologicalSpace.Opens (Ambient d)) : AdaptedNormalChart G :=
  restrictNormalChart G C (C.chart.source ∩ C.chart ⁻¹' (U : Set (Ambient d)))
    (C.chart.isOpen_inter_preimage U.isOpen)

theorem actualTargetRestrictedNormalChart_apply (G : Geometry d)
    (C : AdaptedNormalChart G) (U : TopologicalSpace.Opens (Ambient d)) (z : Model 4) :
    (actualTargetRestrictedNormalChart G C U).chart z = C.chart z := rfl

theorem actualTargetRestrictedNormalChart_symm_apply (G : Geometry d)
    (C : AdaptedNormalChart G) (U : TopologicalSpace.Opens (Ambient d)) (x : Ambient d) :
    (actualTargetRestrictedNormalChart G C U).chart.symm x = C.chart.symm x := rfl

theorem actualTargetRestrictedNormalChart_source (G : Geometry d)
    (C : AdaptedNormalChart G) (U : TopologicalSpace.Opens (Ambient d)) (z : Model 4) :
    z ∈ (actualTargetRestrictedNormalChart G C U).chart.source ↔
      z ∈ C.chart.source ∧ C.chart z ∈ U := by
  change (z ∈ C.chart.source ∧ z ∈ C.chart.source ∧ C.chart z ∈ U) ↔ _
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩

theorem actualTargetRestrictedNormalChart_target (G : Geometry d)
    (C : AdaptedNormalChart G) (U : TopologicalSpace.Opens (Ambient d)) (x : Ambient d) :
    x ∈ (actualTargetRestrictedNormalChart G C U).chart.target ↔
      x ∈ C.chart.target ∧ x ∈ U := by
  change (x ∈ C.chart.target ∧ C.chart.symm x ∈ C.chart.source ∧
    C.chart (C.chart.symm x) ∈ U) ↔ _
  constructor
  · rintro ⟨hx, _, hU⟩
    exact ⟨hx, by simpa only [C.chart.right_inv hx] using hU⟩
  · rintro ⟨hx, hU⟩
    exact ⟨hx, C.chart.map_target hx, by simpa only [C.chart.right_inv hx] using hU⟩

theorem actualTargetRestrictedNormalChart_positive (G : Geometry d)
    (C : AdaptedNormalChart G) (U : TopologicalSpace.Opens (Ambient d))
    (hC : PositiveNormalChartCondition G C) :
    PositiveNormalChartCondition G (actualTargetRestrictedNormalChart G C U) :=
  restrictNormalChart_positive G C _ (C.chart.isOpen_inter_preimage U.isOpen) hC

section ActualBoundary

variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The new charts lie in the SAME actual B-dependent support neighborhood. -/
def actualBoundaryNormalChart (s : Surface d) : AdaptedNormalChart G :=
  actualTargetRestrictedNormalChart G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB)

theorem actualBoundaryNormalChart_apply (s : Surface d) (z : Model 4) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart z =
      (actualFinalNormalChart G s).chart z :=
  actualTargetRestrictedNormalChart_apply G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB) z

theorem actualBoundaryNormalChart_symm_apply (s : Surface d) (x : Ambient d) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.symm x =
      (actualFinalNormalChart G s).chart.symm x :=
  actualTargetRestrictedNormalChart_symm_apply G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB) x

theorem actualBoundaryNormalChart_source (s : Surface d) (z : Model 4) :
    z ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.source ↔
      z ∈ (actualFinalNormalChart G s).chart.source ∧
        (actualFinalNormalChart G s).chart z ∈ actualBoundaryNormalNeighborhood G E nu ell B hB :=
  actualTargetRestrictedNormalChart_source G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB) z

theorem actualBoundaryNormalChart_target (s : Surface d) (x : Ambient d) :
    x ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.target ↔
      x ∈ (actualFinalNormalChart G s).chart.target ∧
        x ∈ actualBoundaryNormalNeighborhood G E nu ell B hB :=
  actualTargetRestrictedNormalChart_target G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB) x

/-- Every original surface center is retained, using actual neighborhood
containment rather than a new covering hypothesis. -/
theorem actualBoundaryNormalChart_cover_surface (s : Surface d) :
    surfaceMap d s ∈ (actualBoundaryNormalChart G E nu ell B hB s).chart.target :=
  (actualBoundaryNormalChart_target G E nu ell B hB s (surfaceMap d s)).mpr
    ⟨actualFinalNormalChart_cover_surface G s,
      actualBoundaryNormalNeighborhood_surface G E nu ell B hB ⟨s, rfl⟩⟩

/-- The union is exactly the entire selected neighborhood, not just its
zero section. No assertion is made that a smaller support radius is the full
original tube radius. -/
theorem actualBoundaryNormalChart_union_target :
    (⋃ s : Surface d, (actualBoundaryNormalChart G E nu ell B hB s).chart.target) =
      (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact ((actualBoundaryNormalChart_target G E nu ell B hB s x).mp hs).2
  · intro x hx
    have hold : x ∈ ⋃ s : Surface d, (actualFinalNormalChart G s).chart.target :=
      (actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).2
        (subset_closure hx)
    obtain ⟨s, hs⟩ := mem_iUnion.mp hold
    exact mem_iUnion.mpr ⟨s, (actualBoundaryNormalChart_target G E nu ell B hB s x).mpr ⟨hs, hx⟩⟩

theorem actualBoundaryNormalChart_target_subset_nonzero (s : Surface d) :
    (actualBoundaryNormalChart G E nu ell B hB s).chart.target ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  intro x hx
  have hN := ((actualBoundaryNormalChart_target G E nu ell B hB s x).mp hx).2
  exact ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
    (subset_closure hN)).1

theorem actualBoundaryNormalChart_target_closure_subset_nonzero (s : Surface d) :
    closure (actualBoundaryNormalChart G E nu ell B hB s).chart.target ⊆
      (actualSectionNonzeroDomain G E : Set (Ambient d)) := by
  have hsub : (actualBoundaryNormalChart G E nu ell B hB s).chart.target ⊆
      (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) :=
    fun x hx => ((actualBoundaryNormalChart_target G E nu ell B hB s x).mp hx).2
  exact (closure_mono hsub).trans
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1.trans inter_subset_left)

theorem actualBoundaryNormalChart_positive (s : Surface d) :
    PositiveNormalChartCondition G (actualBoundaryNormalChart G E nu ell B hB s) :=
  actualTargetRestrictedNormalChart_positive G (actualFinalNormalChart G s)
    (actualBoundaryNormalNeighborhood G E nu ell B hB) (actualFinalNormalChart_positive G s)

/-- The actual selected uniform radius is retained at EVERY original end
time including zero. This is coverage of the new support neighborhood; the
original full-radius end map is not redefined by this statement. -/
theorem actualBoundaryNormalChart_cover_originalEnd (side : Bool) (c : Circle)
    (t : EndTime) (v : N2)
    (hv : ‖v‖ < actualBoundaryUniformNormalRadius G E nu ell B hB) :
    ∃ s : Surface d,
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        (actualBoundaryNormalChart G E nu ell B hB s).chart.target := by
  have hm : originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
      ⋃ s : Surface d, (actualBoundaryNormalChart G E nu ell B hB s).chart.target := by
    rw [actualBoundaryNormalChart_union_target G E nu ell B hB]
    exact actualBoundaryNormalNeighborhood_originalEnd G E nu ell B hB side c t v hv
  exact mem_iUnion.mp hm

theorem actualBoundaryNormalChart_normalTransition (s t : Surface d) :
    normalTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t) =
    normalTransition G (actualFinalNormalChart G s) (actualFinalNormalChart G t) := by
  have hmap :
      (fun z : Model 4 => (actualBoundaryNormalChart G E nu ell B hB t).chart.symm
        ((actualBoundaryNormalChart G E nu ell B hB s).chart z)) =
      (fun z : Model 4 => (actualFinalNormalChart G t).chart.symm
        ((actualFinalNormalChart G s).chart z)) := by
    funext z
    rw [actualBoundaryNormalChart_apply, actualBoundaryNormalChart_symm_apply]
  funext x
  unfold normalTransition
  rw [hmap]

theorem actualBoundaryNormalChart_baseTransition (s t : Surface d) :
    baseTransition G (actualBoundaryNormalChart G E nu ell B hB s)
      (actualBoundaryNormalChart G E nu ell B hB t) =
    baseTransition G (actualFinalNormalChart G s) (actualFinalNormalChart G t) := by
  funext x
  unfold baseTransition
  rw [actualBoundaryNormalChart_apply, actualBoundaryNormalChart_symm_apply]

/-- Explicit new MetricData allowed by the JOINT existential target. The
original metric and all coefficient functions are literally the same. -/
def actualBoundaryMetricData (hnu : 0 < nu) : MetricData G where
  metric := (actualInnerConeMetricData G nu hnu).metric
  normalCharts := actualBoundaryNormalChart G E nu ell B hB
  surfaceMetrics := (actualInnerConeMetricData G nu hnu).surfaceMetrics
  normalConnections := (actualInnerConeMetricData G nu hnu).normalConnections

theorem actualBoundaryMetricData_metric (hnu : 0 < nu) :
    (actualBoundaryMetricData G E nu ell B hB hnu).metric =
      (actualInnerConeMetricData G nu hnu).metric := rfl

/-- Original cone form on EVERY point of each new actual source, with the
unchanged original tensor, normal derivative, integer and coefficient. -/
theorem actualBoundaryMetricData_coneNormalForm (hnu : 0 < nu) :
    ConeNormalForm G nu (actualBoundaryMetricData G E nu ell B hB hnu) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := actualInnerConeMetricData_coneNormalForm G nu hnu
  refine ⟨actualBoundaryNormalChart_cover_surface G E nu ell B hB, h.2.1, ?_⟩
  intro s z hz hn u v
  have hzold := ((actualBoundaryNormalChart_source G E nu ell B hB s z).mp hz).1
  exact h.2.2 s z hzold hn u v

/-- All original product-end points and tangent vectors retain the SAME
patched native metric, including the original time>1 quantifier. -/
theorem actualBoundaryMetricData_productEndNormalForm (hnu : 0 < nu) :
    ProductEndNormalForm G nu (actualBoundaryMetricData G E nu ell B hB hnu) := by
  intro side p ht hp u v
  rw [actualBoundaryMetricData_metric]
  exact actualInnerConeMetricData_productEndNormalForm G nu hnu side p ht hp u v

theorem actualBoundaryMetricData_metricConditions (hnu : 0 < nu) :
    MetricConditions G nu (actualBoundaryMetricData G E nu ell B hB hnu) :=
  ⟨hnu, actualBoundaryMetricData_coneNormalForm G E nu ell B hB hnu,
    actualBoundaryMetricData_productEndNormalForm G E nu ell B hB hnu⟩

/-- The genuine original sqrt(det g) measure for exactly the unchanged metric. -/
theorem actualBoundaryMetricData_metricVolumeCondition (hnu : 0 < nu) :
    MetricVolumeCondition G (actualBoundaryMetricData G E nu ell B hB hnu).metric
      (actualMetricVolume G (actualInnerConeMetricData G nu hnu).metric) :=
  actualMetricVolume_metricVolumeCondition G (actualInnerConeMetricData G nu hnu).metric

theorem actualBoundaryMetricData_normalConnectionCompatibility (hnu : 0 < nu) :
    NormalConnectionCompatibility G (actualBoundaryMetricData G E nu ell B hB hnu) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s t x hx hxt
  dsimp only [actualBoundaryMetricData] at hx hxt ⊢
  have hs := ((actualBoundaryNormalChart_source G E nu ell B hB s (axisCoordinates x)).mp hx).1
  rw [actualBoundaryNormalChart_apply] at hxt
  have ht := ((actualBoundaryNormalChart_target G E nu ell B hB t
    ((actualFinalNormalChart G s).chart (axisCoordinates x))).mp hxt).1
  rw [actualBoundaryNormalChart_normalTransition, actualBoundaryNormalChart_baseTransition]
  exact actualInnerConeMetricData_normalConnectionCompatibility G nu hnu s t x hs ht

/-- Literal original angular condition for the new D_B and the SAME actual
R_B, cutoff and angular form already constructed from the boundary witnesses. -/
theorem actualBoundaryMetricData_angularModelCondition (hnu : 0 < nu) :
    ASDReference.AngularModelCondition E (actualBoundaryMetricData G E nu ell B hB hnu)
      (actualBoundaryNormalReduction G E nu ell B hB)
      (actualBoundaryAngularCutoff G E nu ell B hB)
      (actualBoundaryCutoffAngularForm G E nu ell B hB) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := actualBoundaryAngularModelCondition G E nu ell B hB hnu
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · change (actualBoundaryNormalNeighborhood G E nu ell B hB : Set (Ambient d)) ⊆
      ⋃ s : Surface d, (actualBoundaryNormalChart G E nu ell B hB s).chart.target
    rw [actualBoundaryNormalChart_union_target G E nu ell B hB]
  · intro s z hz hn v
    have hzold := ((actualBoundaryNormalChart_source G E nu ell B hB s z).mp hz).1
    exact h.2.2.2.2.2 s z hzold hn v

/-- The previously proved ACTUAL ambient support closure remains inside the
union of the new charts, with exactly the same covector and cutoff. -/
theorem actualBoundaryCutoffAngularSupport_closure_subset_newTargets :
    closure (actualBoundaryCutoffAngularAmbientSupport G E nu ell B hB) ⊆
      ⋃ s : Surface d, (actualBoundaryNormalChart G E nu ell B hB s).chart.target := by
  rw [actualBoundaryNormalChart_union_target G E nu ell B hB]
  exact (actualBoundaryCutoffAngularAmbientSupport_closure G E nu ell B hB).2

/-- Actual end comparison keeps its original positive-time and original
raw/preferred tubes; only target membership is supplied by the new cover. -/
theorem actualBoundaryEndNormalFrameComparison (frame : PreferredFraming.Output K) :
    ∀ (preferred side : Bool) (z : Model 2), 0 < z 1 →
      let tube := if preferred then preferredEndTube (d := d) frame else originalEndTube (d := d)
      let p := surfaceEndPoint (d := d) side z
      let C := actualBoundaryNormalChart G E nu ell B hB p
      tube side z 0 = surfaceMap d p ∧ tube side z 0 ∈ C.chart.target ∧
        PositiveOrthogonal (endNormalTransitionInFrame G C tube side z) := by
  intro preferred side z hz
  dsimp only
  have h := actualFinalEndNormalFrameComparison G frame preferred side z hz
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.1]
    exact actualBoundaryNormalChart_cover_surface G E nu ell B hB
      (surfaceEndPoint (d := d) side z)
  · have hmap :
        (fun v : Model 2 =>
          (actualBoundaryNormalChart G E nu ell B hB
            (surfaceEndPoint (d := d) side z)).chart.symm
            ((if preferred then preferredEndTube (d := d) frame
              else originalEndTube (d := d)) side z v)) =
        (fun v : Model 2 =>
          (actualFinalNormalChart G (surfaceEndPoint (d := d) side z)).chart.symm
            ((if preferred then preferredEndTube (d := d) frame
              else originalEndTube (d := d)) side z v)) := by
      funext v
      exact actualBoundaryNormalChart_symm_apply G E nu ell B hB
        (surfaceEndPoint (d := d) side z) _
    unfold endNormalTransitionInFrame
    rw [hmap]
    exact h.2.2

theorem actualBoundaryNormalChart_uniformizingSource (s : Surface d) (z : Model 4) :
    z ∈ uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s) ↔
      z ∈ uniformizingSource G nu (actualFinalNormalChart G s) ∧
        uniformizingMap G nu (actualFinalNormalChart G s) z ∈
          actualBoundaryNormalNeighborhood G E nu ell B hB :=
  actualBoundaryNormalChart_source G E nu ell B hB s (normalUniformizingCoordinates nu z)

theorem actualBoundaryNormalChart_uniformizingMap (s : Surface d) :
    uniformizingMap G nu (actualBoundaryNormalChart G E nu ell B hB s) =
      uniformizingMap G nu (actualFinalNormalChart G s) := rfl

theorem actualBoundaryNormalChart_uniformizingSource_isOpen (s : Surface d) :
    IsOpen (uniformizingSource G nu (actualBoundaryNormalChart G E nu ell B hB s)) :=
  uniformizingSource_isOpen G nu _

/-- Every point of the ENTIRE new off-axis source reaches the nonzero locus;
this is the concrete missing premise for the future actual gauge frame. -/
theorem actualBoundaryCoverPoint_mem_neighborhood (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val ∈
      actualBoundaryNormalNeighborhood G E nu ell B hB :=
  ((actualBoundaryNormalChart_target G E nu ell B hB s _).mp
    ((actualBoundaryNormalChart G E nu ell B hB s).chart.map_source z.property.1)).2

theorem actualBoundaryCoverPoint_mem_nonzero (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val ∈
      actualSectionNonzeroDomain G E := by
  apply actualBoundaryNormalChart_target_subset_nonzero G E nu ell B hB s
  exact (actualBoundaryNormalChart G E nu ell B hB s).chart.map_source z.property.1

end ActualBoundary

/-- The full original off-axis source is open, using the actual closed surface
and the partial chart's true source. No false global chart continuity is used. -/
theorem actualOffAxisSource_isOpen (G : Geometry d) (nu : ℕ)
    (C : AdaptedNormalChart G) : IsOpen (ASDAdjoint.OffAxisSource (G := G) nu C) := by
  have h := (C.chart.isOpen_inter_preimage G.surfaceClosed.isOpen_compl).preimage
    (normalUniformizingCoordinates_continuous nu)
  exact h

/-- The exact Circle generator in the original deck convention has order
dividing the original positive integer. -/
theorem actualOriginalDeckCircle_pow (nu : ℕ) (hnu : 0 < nu) (k : ℤ) :
    (ASDAdjoint.deckCircle nu k) ^ nu = 1 := by
  change Circle.exp (2 * Real.pi * (k : ℝ) / (nu : ℝ)) ^ nu = 1
  rw [← Circle.exp_natCast_mul]
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnu)
  calc
    Circle.exp ((nu : ℝ) * (2 * Real.pi * (k : ℝ) / (nu : ℝ))) =
        Circle.exp (2 * Real.pi * (k : ℝ)) := congrArg Circle.exp (by field_simp [hn] <;> ring)
    _ = 1 := Circle.exp_two_pi_mul_int k

/-- Exact base-cover invariance at ALL original four-coordinate points,
including the axis, from the actual radius-preserving coverMap deck law. -/
theorem actualNormalUniformizingCoordinates_deck (nu : ℕ) (hnu : 0 < nu)
    (k : ℤ) (z : Model 4) :
    normalUniformizingCoordinates nu (ASDAdjoint.deckCoordinates nu k z) =
      normalUniformizingCoordinates nu z := by
  have ht : tangentialProjection (ASDAdjoint.deckCoordinates nu k z) =
      tangentialProjection z := by
    change tangentialProjection (tangentialProjection z + normalInclusion
      (KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle nu k) (normalProjection z))) = tangentialProjection z
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [tangentialProjection,
      normalInclusion, innerSL_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply]
  have hn : normalProjection (ASDAdjoint.deckCoordinates nu k z) =
      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle nu k) (normalProjection z) := by
    change normalProjection (tangentialProjection z + normalInclusion
      (KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle nu k) (normalProjection z))) =
      KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
        (ASDAdjoint.deckCircle nu k) (normalProjection z)
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [normalProjection,
      tangentialProjection, normalInclusion, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]
  unfold normalUniformizingCoordinates
  rw [ht, hn,
    KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.coverMap_deck
      nu (ASDAdjoint.deckCircle nu k) (actualOriginalDeckCircle_pow nu hnu k)]

theorem actualUniformizingSource_deck (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (C : AdaptedNormalChart G) (k : ℤ) (z : Model 4) :
    z ∈ uniformizingSource G nu C →
      ASDAdjoint.deckCoordinates nu k z ∈ uniformizingSource G nu C := by
  intro hz
  change normalUniformizingCoordinates nu (ASDAdjoint.deckCoordinates nu k z) ∈ C.chart.source
  rw [actualNormalUniformizingCoordinates_deck nu hnu k z]
  exact hz

theorem actualUniformizingMap_deck (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (C : AdaptedNormalChart G) (k : ℤ) (z : Model 4) :
    uniformizingMap G nu C (ASDAdjoint.deckCoordinates nu k z) =
      uniformizingMap G nu C z := by
  change C.chart (normalUniformizingCoordinates nu (ASDAdjoint.deckCoordinates nu k z)) = _
  rw [actualNormalUniformizingCoordinates_deck nu hnu k z]
  rfl

theorem actualOffAxisSource_deck (G : Geometry d) (nu : ℕ) (hnu : 0 < nu)
    (C : AdaptedNormalChart G) (k : ℤ) (z : Model 4)
    (hz : z ∈ ASDAdjoint.OffAxisSource (G := G) nu C) :
    ASDAdjoint.deckCoordinates nu k z ∈ ASDAdjoint.OffAxisSource (G := G) nu C := by
  refine ⟨actualUniformizingSource_deck G nu hnu C k z hz.1, ?_⟩
  rw [actualUniformizingMap_deck G nu hnu C k z]
  exact hz.2

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalCharts
end
end ActualAtlasExactBody01

section ActualAtlasExactBody02

/-!
The actual determinant-one frame on the entire original-shaped OffAxisSource
of the joint B-dependent normal charts. Nonvanishing is supplied by the
constructed normal neighborhood, with no additional local-frame hypothesis.
The physical metric, determinant and rank-one reduction are the original ones.

This is the untwisted physical frame. The killing-gauge, its smoothness and the
complete original OrbifoldAtlas structure are separate construction steps.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualSectionNormalSupport NativeActualSectionUnitaryFrame
open NativeActualRelativeAmbientSection NativeActualRelativeNormalReduction


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOffAxisFrame

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- The genuine cover point considered in the actual nonzero neighborhood. -/
def actualBoundaryOffAxisNonzeroPoint (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    actualSectionNonzeroDomain G E :=
  ⟨(ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val,
    actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z⟩

/-- A concrete frame at every point of the entire off-axis source. -/
def actualBoundaryOffAxisUnitaryFrame (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    SU2Model ≃ₗᵢ[ℂ]
      E.AmbientFiber (ASDAdjoint.coverPoint nu
        (actualBoundaryNormalChart G E nu ell B hB s) z).val :=
  actualRelativeUnitaryFrame G E
    (actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z)

def actualBoundaryOffAxisUnitaryCoordinates (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    E.AmbientFiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z).val ≃ₗᵢ[ℂ] SU2Model :=
  (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z).symm

theorem actualBoundaryOffAxisUnitaryFrame_first (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      actualRelativeUnitSection G E
        (actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z) :=
  actualRelativeUnitaryFrame_first G E
    (actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z)

theorem actualBoundaryOffAxisUnitaryFrame_inner (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) (v w : SU2Model) :
    inner ℂ (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z v)
        (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z w) = inner ℂ v w :=
  (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z).inner_map_map v w

theorem actualBoundaryOffAxisUnitaryFrame_determinant (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) (v w : SU2Model) :
    letI := G.ambientCharts
    E.bundle.determinant
      (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val
      ![actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z v,
        actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z w] =
      v 0 * w 1 - v 1 * w 0 :=
  actualRelativeUnitaryFrame_determinant G E
    (actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z) v w

theorem actualBoundaryOffAxisUnitaryFrame_projection (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) (v : SU2Model) :
    actualRelativeAmbientProjector G E
        (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val
        (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z v) =
      actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z
        ((v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) :=
  actualRelativeUnitaryFrame_projection G E
    (actualBoundaryOffAxisNonzeroPoint G E nu ell B hB s z) v

theorem actualBoundaryOffAxisUnitaryFrame_coordinates (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) (v : SU2Model) :
    actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z
      (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z v) = v :=
  (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z).symm_apply_apply v

theorem actualBoundaryOffAxisUnitaryCoordinates_frame (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.AmbientFiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z).val) :
    actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z
      (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v) = v :=
  (actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z).apply_symm_apply v

/-- The same actual normal reduction is the first coordinate, in exactly the
vector form required by the original AtlasReductionCondition. -/
theorem actualBoundaryOffAxisUnitaryCoordinates_projection (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.AmbientFiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z).val) :
    actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z
        ((actualBoundaryNormalReduction G E nu ell B hB).projection
          ⟨(ASDAdjoint.coverPoint nu
              (actualBoundaryNormalChart G E nu ell B hB s) z).val,
            actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then
        actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v 0 else 0) := by
  let f := actualBoundaryOffAxisUnitaryFrame G E nu ell B hB s z
  have h := actualBoundaryOffAxisUnitaryFrame_projection G E nu ell B hB s z (f.symm v)
  change actualRelativeAmbientProjector G E _ (f (f.symm v)) =
    f ((f.symm v 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0) at h
  rw [f.apply_symm_apply] at h
  rw [actualBoundaryNormalReduction_projection]
  change f.symm (actualRelativeAmbientProjector G E _ v) = _
  rw [h, f.symm_apply_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [actualBoundaryOffAxisUnitaryCoordinates, f]

/-- The original i(2P-Id) residue on this same actual reduction is the literal
diag(i,-i) action, without choosing a different line or determinant sign. -/
theorem actualBoundaryOffAxisUnitaryCoordinates_residue (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.AmbientFiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z).val) :
    actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z
        (ASDReference.residueAction E (actualBoundaryNormalReduction G E nu ell B hB)
          ⟨(ASDAdjoint.coverPoint nu
              (actualBoundaryNormalChart G E nu ell B hB s) z).val,
            actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then
        Complex.I * actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v 0
        else -Complex.I * actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v 1) := by
  have hP := actualBoundaryOffAxisUnitaryCoordinates_projection G E nu ell B hB s z v
  simp only [ASDReference.residueAction, map_smul, map_sub]
  rw [hP]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp <;> ring

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryOffAxisFrame
end
end ActualAtlasExactBody02

section ActualAtlasExactBody03

/-!
The actual inverse killing-gauge acting on the already constructed physical
frame, at every point of the original OffAxisSource.  This construction keeps
the original inverse gauge and its full SU(2), rather than only adjoint, deck
character.  It uses the same B-dependent charts and the same physical line.

This file does not assert an OrbifoldAtlas or an ambient reference connection.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold Bundle InnerProductSpace BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryNormalCharts NativeActualBoundaryRelativeReduction
open NativeActualSectionNormalSupport NativeActualSectionUnitaryFrame
open NativeActualRelativeAmbientSection NativeActualRelativeNormalReduction
open NativeActualBoundaryOffAxisFrame


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryKillingFrame

/-- Multiplication by the literal unit-circle scalar, as a complex isometry. -/
def actualCircleScalarIsometry (c : Circle) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun z := (c : ℂ) * z
  invFun z := (c : ℂ)⁻¹ * z
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  map_add' z w := mul_add _ _ _
  map_smul' a z := by simp [mul_assoc, mul_comm, mul_left_comm]
  norm_map' z := by
    change ‖(c : ℂ) * z‖ = ‖z‖
    rw [norm_mul, Circle.norm_coe, one_mul]

/-- The original diag(c,c⁻¹) action on the physical rank-two model. -/
def actualDiagonalCircleUnitary (c : Circle) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 2 => actualCircleScalarIsometry (if i = 0 then c else c⁻¹))

theorem actualDiagonalCircleUnitary_zero (c : Circle) (v : SU2Model) :
    actualDiagonalCircleUnitary c v 0 = (c : ℂ) * v 0 := rfl

theorem actualDiagonalCircleUnitary_one (c : Circle) (v : SU2Model) :
    actualDiagonalCircleUnitary c v 1 = (c : ℂ)⁻¹ * v 1 := rfl

theorem actualDiagonalCircleUnitary_mul (c d : Circle) (v : SU2Model) :
    actualDiagonalCircleUnitary (c * d) v =
      actualDiagonalCircleUnitary c (actualDiagonalCircleUnitary d v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one,
      mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

/-- Equality with every entry of the original full SU(2) matrix. -/
theorem actualDiagonalCircleUnitary_matrix (c : Circle) (v : SU2Model) :
    actualDiagonalCircleUnitary c v =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((circleDiagonalHom c : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j) := by
  change actualDiagonalCircleUnitary c v =
    WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      ((circleDiagonal c : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)
  rw [circleDiagonal_coe]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one,
      Fin.sum_univ_two]

theorem actualDiagonalCircleUnitary_determinant (c : Circle) (v w : SU2Model) :
    actualDiagonalCircleUnitary c v 0 * actualDiagonalCircleUnitary c w 1 -
      actualDiagonalCircleUnitary c v 1 * actualDiagonalCircleUnitary c w 0 =
        v 0 * w 1 - v 1 * w 0 := by
  simp only [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one]
  field_simp [Circle.coe_ne_zero c]
  <;> ring

/-- The diagonal killing-gauge preserves the same first-coordinate line. -/
theorem actualDiagonalCircleUnitary_projection (c : Circle) (v : SU2Model) :
    actualDiagonalCircleUnitary c
        (WithLp.toLp 2 (fun i => if i = 0 then v 0 else 0)) =
      WithLp.toLp 2 (fun i => if i = 0 then actualDiagonalCircleUnitary c v 0 else 0) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [actualDiagonalCircleUnitary_zero, actualDiagonalCircleUnitary_one]

/-- The actual inverse killing-gauge, including its original negative sign. -/
def actualKillingUnitary (ell : ℕ) (z : E2) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  actualDiagonalCircleUnitary (((normalPhase z) ^ ell)⁻¹)

theorem actualKillingUnitary_matrix (ell : ℕ) (z : E2) (v : SU2Model) :
    actualKillingUnitary ell z v =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        ((killingGauge ell z : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j) :=
  actualDiagonalCircleUnitary_matrix _ _

theorem actualKillingUnitary_rotation (ell : ℕ) (c : Circle)
    {z : E2} (hz : z ≠ 0) (v : SU2Model) :
    actualKillingUnitary ell (normalRotation c z) v =
      actualDiagonalCircleUnitary ((c ^ ell)⁻¹) (actualKillingUnitary ell z v) := by
  unfold actualKillingUnitary
  rw [normalPhase_rotation c hz, mul_pow, mul_inv_rev, mul_comm,
    actualDiagonalCircleUnitary_mul]

/-- The action is exactly ASDAdjoint.deckUnitaryAction, with no sign adapter. -/
theorem actualDiagonalCircleUnitary_deck (nu ell : ℕ) (k : ℤ) (v : SU2Model) :
    actualDiagonalCircleUnitary ((ASDAdjoint.deckCircle nu k ^ ell)⁻¹) v =
      ASDAdjoint.deckUnitaryAction nu ell k v :=
  actualDiagonalCircleUnitary_matrix _ _

universe u
variable {K : Representative} {d : ImmersedDisk K}

/-- Nonzero normal coordinate follows from membership in the actual original
OffAxisSource; no extra puncture or cut ray is imposed. -/
theorem actualOffAxisSource_normal_ne_zero (G : Geometry d) (nu : ℕ)
    (C : AdaptedNormalChart G) (z : ASDAdjoint.OffAxisSource (G := G) nu C) :
    normalProjection z.val ≠ 0 := by
  intro hzero
  apply z.property.2
  apply (C.surface_iff (normalUniformizingCoordinates nu z.val) z.property.1).mpr
  simp [normalUniformizingCoordinates, hzero, NormalCone.coverMap,
    tangentialProjection, normalInclusion, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem actualDeckCoordinates_normal (nu : ℕ) (k : ℤ) (z : Model 4) :
    normalProjection (ASDAdjoint.deckCoordinates nu k z) =
      normalRotation (ASDAdjoint.deckCircle nu k) (normalProjection z) := by
  change normalProjection (tangentialProjection z + normalInclusion
    (normalRotation (ASDAdjoint.deckCircle nu k) (normalProjection z))) =
    normalRotation (ASDAdjoint.deckCircle nu k) (normalProjection z)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalProjection,
    tangentialProjection, normalInclusion, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)

/-- Coordinates on the whole actual cover, in the exact inverse-gauge frame. -/
def actualBoundaryOffAxisKillingCoordinates (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s)) :
    E.Fiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z) ≃ₗᵢ[ℂ] SU2Model :=
  (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z).trans
    (actualKillingUnitary ell (normalProjection z.val))

/-- The same B-dependent physical reduction in the actual killing frame. -/
theorem actualBoundaryOffAxisKillingCoordinates_projection (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.Fiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z
        ((actualBoundaryNormalReduction G E nu ell B hB).projection
          ⟨(ASDAdjoint.coverPoint nu
              (actualBoundaryNormalChart G E nu ell B hB s) z).val,
            actualBoundaryCoverPoint_mem_neighborhood G E nu ell B hB s z⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then
        actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z v 0 else 0) := by
  change actualKillingUnitary ell (normalProjection z.val)
    (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z _) = _
  rw [actualBoundaryOffAxisUnitaryCoordinates_projection]
  exact actualDiagonalCircleUnitary_projection _ _

theorem actualRelativeUnitaryCoordinates_transport
    (q r : Complement G) (hq : q.val ∈ actualSectionNonzeroDomain G E)
    (hr : r.val ∈ actualSectionNonzeroDomain G E) (h : q = r) (v : E.Fiber q) :
    actualRelativeUnitaryCoordinates G E ⟨r.val, hr⟩
      (Eq.ndrec (motive := E.Fiber) v h) =
      actualRelativeUnitaryCoordinates G E ⟨q.val, hq⟩ v := by
  cases h
  rfl

/-- Actual equal-fiber coordinates from heterogeneous equality of the vectors.
This avoids comparing two elaborated transports through large chart definitions. -/
theorem actualRelativeUnitaryCoordinates_transport_heq
    (q r : Complement G) (hq : q.val ∈ actualSectionNonzeroDomain G E)
    (hr : r.val ∈ actualSectionNonzeroDomain G E) (h : q = r)
    (v : E.Fiber q) (w : E.Fiber r) (hvw : HEq v w) :
    actualRelativeUnitaryCoordinates G E ⟨r.val, hr⟩ w =
      actualRelativeUnitaryCoordinates G E ⟨q.val, hq⟩ v := by
  cases h
  cases hvw
  rfl

/-- Heterogeneous transport in the original physical fiber, proved before any
concrete chart is substituted. The equality is exactly the supplied base equality. -/
theorem actualComplementFiberTransport_heq
    (q r : Complement G) (h : q = r) (v : E.Fiber q) :
    HEq (h ▸ v) v := by
  cases h
  rfl

/-- A thin pointwise equality exposes the unchanged relative coordinates without
normalizing the definitions of two different concrete B-dependent charts. -/
theorem actualBoundaryOffAxisUnitaryCoordinates_eq_relative (s : Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (v : E.Fiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v =
      actualRelativeUnitaryCoordinates G E
        ⟨(ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val,
          actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z⟩ v := by
  rfl

/-- Full fundamental-representation deck law at the same actual physical
fiber.  The base equality is used only for its required dependent transport. -/
theorem actualBoundaryOffAxisKillingCoordinates_deck (s : Surface d)
    (k : ℤ)
    (z w : ASDAdjoint.OffAxisSource (G := G) nu
      (actualBoundaryNormalChart G E nu ell B hB s))
    (hw : w.val = ASDAdjoint.deckCoordinates nu k z.val)
    (hbase : ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w =
      ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (v : E.Fiber (ASDAdjoint.coverPoint nu
      (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s w (Eq.ndrec (motive := E.Fiber) v hbase.symm) =
      ASDAdjoint.deckUnitaryAction nu ell k
        (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z v) := by
  have hcoordinates :
      actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s w (Eq.ndrec (motive := E.Fiber) v hbase.symm) =
        actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s z v := by
    have hl := actualBoundaryOffAxisUnitaryCoordinates_eq_relative
      G E nu ell B hB s w (Eq.ndrec (motive := E.Fiber) v hbase.symm)
    have hr := actualBoundaryOffAxisUnitaryCoordinates_eq_relative
      G E nu ell B hB s z v
    have hc := actualRelativeUnitaryCoordinates_transport_heq G E
      (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
      (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w)
      (actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z)
      (actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s w) hbase.symm v
      (Eq.ndrec (motive := E.Fiber) v hbase.symm) (HEq.symm (actualComplementFiberTransport_heq G E
        (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
        (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) w)
        hbase.symm v))
    have hresult := hl.trans (hc.trans hr.symm)
    exact hresult
  change actualKillingUnitary ell (normalProjection w.val)
    (actualBoundaryOffAxisUnitaryCoordinates G E nu ell B hB s w (Eq.ndrec (motive := E.Fiber) v hbase.symm)) = _
  rw [hcoordinates, hw, actualDeckCoordinates_normal,
    actualKillingUnitary_rotation ell _ (actualOffAxisSource_normal_ne_zero G nu _ z),
    actualDiagonalCircleUnitary_deck]
  rfl

/-- Original fiber transport and the inverse normal rotation, established
before substituting the large concrete chart definitions. This is instantiated
below with the actual same B-dependent frame and the actual cover points. -/
theorem actualRelativeKillingCoordinates_transition
    (q r : Complement G) (hq : q.val ∈ actualSectionNonzeroDomain G E)
    (hr : r.val ∈ actualSectionNonzeroDomain G E) (x y : E2) (c : Circle)
    (hbase : r = q) (hn : y = normalRotation c x) (hx : x ≠ 0)
    (v : E.Fiber q) :
    actualKillingUnitary ell y
      (actualRelativeUnitaryCoordinates G E ⟨r.val, hr⟩
        (Eq.ndrec (motive := E.Fiber) v hbase.symm)) =
      actualDiagonalCircleUnitary ((c ^ ell)⁻¹)
        (actualKillingUnitary ell x
          (actualRelativeUnitaryCoordinates G E ⟨q.val, hq⟩ v)) := by
  rw [actualRelativeUnitaryCoordinates_transport G E q r hq hr hbase.symm v,
    hn, actualKillingUnitary_rotation ell c hx]

/-- The physical frame cancels between two different actual B-charts over the
same ambient point. The remaining transition is exactly the inverse original
gauge of the actual normal rotation, with its original sign and exponent. -/
theorem actualBoundaryOffAxisKillingCoordinates_transition (s t : Surface d) (c : Circle)
    (z : ASDAdjoint.OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB s))
    (w : ASDAdjoint.OffAxisSource (G := G) nu (actualBoundaryNormalChart G E nu ell B hB t))
    (hn : normalProjection w.val = normalRotation c (normalProjection z.val))
    (hbase : ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) w =
      ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (v : E.Fiber (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)) :
    actualBoundaryOffAxisKillingCoordinates G E nu ell B hB t w (Eq.ndrec (motive := E.Fiber) v hbase.symm) =
      actualDiagonalCircleUnitary ((c ^ ell)⁻¹)
        (actualBoundaryOffAxisKillingCoordinates G E nu ell B hB s z v) := by
  change actualKillingUnitary ell (normalProjection w.val)
    (actualRelativeUnitaryCoordinates G E
      ⟨(ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) w).val,
        actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB t w⟩
      (Eq.ndrec (motive := E.Fiber) v hbase.symm)) =
    actualDiagonalCircleUnitary ((c ^ ell)⁻¹)
      (actualKillingUnitary ell (normalProjection z.val)
        (actualRelativeUnitaryCoordinates G E
          ⟨(ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z).val,
            actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z⟩ v))
  exact actualRelativeKillingCoordinates_transition G E ell
    (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB s) z)
    (ASDAdjoint.coverPoint nu (actualBoundaryNormalChart G E nu ell B hB t) w)
    (actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB s z)
    (actualBoundaryCoverPoint_mem_nonzero G E nu ell B hB t w)
    (normalProjection z.val) (normalProjection w.val) c hbase hn
    (actualOffAxisSource_normal_ne_zero G nu _ z) v

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryKillingFrame
end
end ActualAtlasExactBody03


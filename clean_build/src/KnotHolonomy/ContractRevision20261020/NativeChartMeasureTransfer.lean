import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricVolume
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.Bases

/-! Transfer between Euclidean fixed-chart almost-everywhere predicates and
the ORIGINAL Riemannian measure. Arbitrary predicates are allowed, including
equality of dependent native tensors. The inverse chart transports the measure
back exactly, so no measurability of a preferred moving frame is presupposed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualChart_aemeasurable (q : ASDGeometry.Complement G) :
    AEMeasurable (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source) :=
  (continuousOn_extChartAt q).aemeasurable (isOpen_extChartAt_source q).measurableSet

theorem actualInverseChart_aemeasurable
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G) :
    AEMeasurable (extChartAt (𝓡 4) q).symm
      (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)) :=
  ((continuousOn_extChartAt_symm q).aemeasurable
    (isOpen_extChartAt_target q).measurableSet).mono_ac
      (actualChartMeasure_absolutelyContinuous G g μ hμ q)

/-- Applying the literal inverse chart to the actual chart pushforward
recovers exactly the original measure restricted to the same source. -/
theorem actualInverseChart_pushforward
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G) :
    Measure.map (extChartAt (𝓡 4) q).symm
      (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)) =
        μ.restrict (extChartAt (𝓡 4) q).source := by
  rw [(actualInverseChart_aemeasurable G g μ hμ q).map_map_of_aemeasurable
    (actualChart_aemeasurable G μ q)]
  have hleft : (extChartAt (𝓡 4) q).symm ∘ extChartAt (𝓡 4) q =ᵐ[
      μ.restrict (extChartAt (𝓡 4) q).source] id := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source q).measurableSet] with x hx
    exact (extChartAt (𝓡 4) q).left_inv hx
  rw [Measure.map_congr hleft, Measure.map_id]

/-- No measurability hypothesis is required of P. This is essential for
native dependent-tensor equalities, which live before any quotient choice. -/
theorem actualChart_predicate_ae_iff
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (P : ASDGeometry.Complement G → Prop) :
    (∀ᵐ x ∂μ.restrict (extChartAt (𝓡 4) q).source, P x) ↔
      ∀ᵐ z ∂((volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) q).target),
        P ((extChartAt (𝓡 4) q).symm z) := by
  constructor
  · intro hP
    have hinverse : ∀ᵐ x ∂Measure.map (extChartAt (𝓡 4) q).symm
        (Measure.map (extChartAt (𝓡 4) q) (μ.restrict (extChartAt (𝓡 4) q).source)), P x := by
      rw [actualInverseChart_pushforward G g μ hμ q]
      exact hP
    exact (euclideanChartMeasure_absolutelyContinuous G g μ hμ q).ae_le
      (ae_of_ae_map (actualInverseChart_aemeasurable G g μ hμ q) hinverse)
  · intro hP
    have hforward := ae_of_ae_map (actualChart_aemeasurable G μ q)
      ((actualChartMeasure_absolutelyContinuous G g μ hμ q).ae_le hP)
    filter_upwards [hforward,
      ae_restrict_mem (isOpen_extChartAt_source q).measurableSet] with x hx hxsource
    simpa only [(extChartAt (𝓡 4) q).left_inv hxsource] using hx

/-- The same exact transfer after intersecting with any fixed bundle chart
or any other fixed subset of the original chart source. -/
theorem actualCommonChart_predicate_ae_iff
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (q : ASDGeometry.Complement G)
    (S : Set (ASDGeometry.Complement G)) (P : ASDGeometry.Complement G → Prop) :
    (∀ᵐ x ∂μ, x ∈ (extChartAt (𝓡 4) q).source ∩ S → P x) ↔
      ∀ᵐ z ∂volume,
        z ∈ (extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' S →
          P ((extChartAt (𝓡 4) q).symm z) := by
  have h := actualChart_predicate_ae_iff G g μ hμ q (fun x => x ∈ S → P x)
  rw [ae_restrict_iff' (isOpen_extChartAt_source q).measurableSet,
    ae_restrict_iff' (isOpen_extChartAt_target q).measurableSet] at h
  simpa only [Set.mem_inter_iff, Set.mem_preimage, and_imp] using h

/-- A countable subcover of the actual open chart intersections makes the
local null-set assertions global. No preferred chart-selection map enters. -/
theorem actual_ae_of_commonChart_ae
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (S : ASDGeometry.Complement G → Set (ASDGeometry.Complement G))
    (hSopen : ∀ q, IsOpen (S q)) (hSself : ∀ q, q ∈ S q)
    (P : ASDGeometry.Complement G → Prop)
    (hP : ∀ q, ∀ᵐ z ∂volume,
      z ∈ (extChartAt (𝓡 4) q).target ∩ (extChartAt (𝓡 4) q).symm ⁻¹' S q →
        P ((extChartAt (𝓡 4) q).symm z)) : ∀ᵐ x ∂μ, P x := by
  let U (q : ASDGeometry.Complement G) := (extChartAt (𝓡 4) q).source ∩ S q
  have hUopen (q : ASDGeometry.Complement G) : IsOpen (U q) :=
    (isOpen_extChartAt_source q).inter (hSopen q)
  obtain ⟨T, hTcount, hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hcover : (⋃ q, U q) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, mem_extChartAt_source x, hSself x⟩
  have hlocal (q : ASDGeometry.Complement G) : ∀ᵐ x ∂μ, x ∈ U q → P x :=
    (actualCommonChart_predicate_ae_iff G g μ hμ q (S q) P).mpr (hP q)
  have hall : ∀ᵐ x ∂μ, ∀ q ∈ T, x ∈ U q → P x :=
    (ae_ball_iff hTcount).mpr (fun q _ => hlocal q)
  filter_upwards [hall] with x hx
  have hxcover : x ∈ ⋃ q ∈ T, U q := by
    rw [hTcover, hcover]
    trivial
  obtain ⟨q, hqT, hqx⟩ := Set.mem_iUnion₂.mp hxcover
  exact hx q hqT hqx

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : ASDGeometry.Complement G → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]

/-- Literal CovariantWeakSobolev.chartDomain can be used directly to pass
from all actual fixed charts to the physical measure. -/
theorem actual_ae_iff_nativeWeakChart_ae
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (P : ASDGeometry.Complement G → Prop) :
    (∀ᵐ x ∂μ, P x) ↔
      ∀ q, ∀ᵐ z ∂volume,
        z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
          P ((extChartAt (𝓡 4) q).symm z) := by
  constructor
  · intro hP q
    apply (actualCommonChart_predicate_ae_iff G g μ hμ q
      (trivializationAt F V q).baseSet P).mp
    filter_upwards [hP] with x hx
    exact fun _ => hx
  · intro hP
    exact actual_ae_of_commonChart_ae G g μ hμ
      (fun q => (trivializationAt F V q).baseSet)
      (fun q => (trivializationAt F V q).open_baseSet)
      (fun q => mem_baseSet_trivializationAt F V q) P hP

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume

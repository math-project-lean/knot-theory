import KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
import Mathlib.MeasureTheory.Measure.Restrict

/-! The original volume law in any genuine smooth open partial chart.
The chart may meet many of the original preferred chart domains. A
countable open subcover glues the already proved parameter image law;
no measurable preferred-chart selector is used. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeRiemannianParameterGram

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def actualPartialChartMeasure (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) : Measure (Model 4) :=
  Measure.map e.symm (μ.restrict e.target)

theorem actualPartialChartMeasure_apply (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source) :
    actualPartialChartMeasure G μ e S = μ (e '' S) := by
  have hi : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  rw [actualPartialChartMeasure, Measure.map_apply_of_aemeasurable hi hS,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage hsub, inter_comm]

/-- The actual chart pushforward is exactly its genuine metric Gram
density on the entire source, even when no single preferred chart
contains its image. -/
theorem actualPartialChartMeasure_eq (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source) :
    (actualPartialChartMeasure G μ e).restrict e.source =
      (volume.withDensity (fun z =>
        ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det))).restrict e.source := by
  let U (a : ASDGeometry.Complement G) :=
    e.source ∩ e ⁻¹' (extChartAt (𝓡 4) a).source
  have hUopen (a : ASDGeometry.Complement G) : IsOpen (U a) :=
    e.isOpen_inter_preimage (isOpen_extChartAt_source (I := 𝓡 4) a)
  have hlocal (a : ASDGeometry.Complement G) :
      (actualPartialChartMeasure G μ e).restrict (U a) =
        (volume.withDensity (fun z =>
          ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det))).restrict (U a) := by
    apply Measure.ext
    intro S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    have hI : MeasurableSet (S ∩ U a) := hS.inter (hUopen a).measurableSet
    have hIsub : S ∩ U a ⊆ e.source := fun _ hz => hz.2.1
    rw [actualPartialChartMeasure_apply G μ e (S ∩ U a) hI hIsub,
      withDensity_apply _ hI]
    exact actualParameter_measure_image_gram G g μ hμ a e (S ∩ U a) hI
      (fun z hz => hz.2.2) (e.injOn.mono hIsub)
      (fun z hz => (he z (hIsub hz)).contMDiffAt (e.open_source.mem_nhds (hIsub hz)))
  obtain ⟨T,hTcount,hTcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hcover : (⋃ a, U a) = e.source := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hz
      exact ha.1
    · intro z hz
      exact Set.mem_iUnion.mpr ⟨e z,hz,mem_extChartAt_source (e z)⟩
  have h := (Measure.restrict_biUnion_congr hTcount).mpr (fun a _ => hlocal a)
  rw [hTcover,hcover] at h
  exact h

/-- Actual Riemannian change of variables for an arbitrary measurable
subset of a genuine smooth open chart, derived from the original
preferred-chart volume condition. -/
theorem actualPartialChart_measure_image (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source)
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source) :
    μ (e '' S) = ∫⁻ z in S,
      ENNReal.ofReal (Real.sqrt (actualParameterGram G g e z).det) := by
  have h := congrArg (fun η : Measure (Model 4) => η S)
    (actualPartialChartMeasure_eq G g μ hμ e he)
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    inter_eq_left.mpr hsub, actualPartialChartMeasure_apply G μ e S hS hsub,
    withDensity_apply _ hS] at h
  exact h

#print axioms actualPartialChartMeasure_eq
#print axioms actualPartialChart_measure_image

end KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure

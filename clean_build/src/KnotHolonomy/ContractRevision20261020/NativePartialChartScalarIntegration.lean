import KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Scalar integration in a genuine partial chart. Only the source and
target values are used. Arbitrary totalizations of either chart function
outside those sets are never assumed globally measurable. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativePartialChartScalarIntegration
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeRiemannianPartialChartMeasure

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualPartialChartMeasure_restrict (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source) :
    (actualPartialChartMeasure G μ e).restrict S =
      Measure.map e.symm (μ.restrict (e '' S)) := by
  have hi : AEMeasurable e.symm (μ.restrict e.target) :=
    e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  rw [actualPartialChartMeasure,Measure.restrict_map_of_aemeasurable hi hS,
    Measure.restrict_restrict' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage hsub,inter_comm]

/-- Integration through the genuine inverse chart measure, before any
choice of coordinates for its density. -/
theorem actualPartialChart_lintegral_measure (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in S, f (e z) ∂actualPartialChartMeasure G μ e) =
      ∫⁻ q in e '' S, f q ∂μ := by
  letI := G.ambientT2
  have hI : MeasurableSet (e '' S) :=
    hS.image_of_continuousOn_injOn (e.continuousOn_toFun.mono hsub) (e.injOn.mono hsub)
  have hItarget : e '' S ⊆ e.target := by
    rintro q ⟨z,hz,rfl⟩
    exact e.map_source (hsub hz)
  have hfe : AEMeasurable (fun z => f (e z))
      ((actualPartialChartMeasure G μ e).restrict S) :=
    hf.comp_aemeasurable ((e.continuousOn_toFun.mono hsub).aemeasurable hS)
  have hi : AEMeasurable e.symm (μ.restrict (e '' S)) :=
    (e.continuousOn_invFun.mono hItarget).aemeasurable hI
  rw [actualPartialChartMeasure_restrict G μ e S hS hsub] at hfe ⊢
  rw [lintegral_map' hfe hi]
  apply setLIntegral_congr_fun hI
  intro q hq
  exact congrArg f (e.right_inv (hItarget hq))

/-- A supplied exact density identity becomes the full scalar change
of variables. The original Riemannian partial-chart theorem supplies
that identity; the normal cone specialization uses its continuous
surface Gram density. -/
theorem actualPartialChart_lintegral_of_density (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (ρ : Model 4 → ℝ≥0∞) (hρm : Measurable ρ)
    (hρ : (actualPartialChartMeasure G μ e).restrict e.source =
      (volume.withDensity ρ).restrict e.source)
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source)
    (f : ASDGeometry.Complement G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in e '' S, f q ∂μ) = ∫⁻ z in S, ρ z * f (e z) := by
  have hrestrict : (actualPartialChartMeasure G μ e).restrict S =
      (volume.withDensity ρ).restrict S := by
    simpa only [Measure.restrict_restrict_of_subset hsub] using
      congrArg (fun η : Measure (Model 4) => η.restrict S) hρ
  have hfe : AEMeasurable (fun z => f (e z)) (volume.restrict S) :=
    hf.comp_aemeasurable ((e.continuousOn_toFun.mono hsub).aemeasurable hS)
  rw [← actualPartialChart_lintegral_measure G μ e S hS hsub f hf,hrestrict,
    restrict_withDensity hS]
  exact lintegral_withDensity_eq_lintegral_mul₀ hρm.aemeasurable.restrict hfe

#print axioms actualPartialChart_lintegral_measure
#print axioms actualPartialChart_lintegral_of_density

end KnotHolonomy.ContractRevision20261020.NativePartialChartScalarIntegration

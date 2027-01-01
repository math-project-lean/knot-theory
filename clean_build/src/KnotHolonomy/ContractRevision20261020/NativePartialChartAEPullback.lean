import KnotHolonomy.ContractRevision20261020.NativePartialChartScalarIntegration

/-! The genuine partial-chart inverse measure pushes forward to the
original restricted physical measure. This supplies almost-everywhere
and measurable pullback statements without imposing any condition on
the arbitrary totalization of a chart outside its source. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativePartialChartAEPullback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeRiemannianPartialChartMeasure NativePartialChartScalarIntegration

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualPartialChartMeasure_forward_map (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source) :
    ((actualPartialChartMeasure G μ e).restrict S).map e = μ.restrict (e '' S) := by
  have he : AEMeasurable e ((actualPartialChartMeasure G μ e).restrict S) :=
    (e.continuousOn_toFun.mono hsub).aemeasurable hS
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map' hf.aemeasurable he]
  exact actualPartialChart_lintegral_measure G μ e S hS hsub f hf

theorem actualPartialChart_ae_comp (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source)
    (P : ASDGeometry.Complement G → Prop) (hP : ∀ᵐ q ∂μ.restrict (e '' S), P q) :
    ∀ᵐ z ∂(actualPartialChartMeasure G μ e).restrict S, P (e z) := by
  have he : AEMeasurable e ((actualPartialChartMeasure G μ e).restrict S) :=
    (e.continuousOn_toFun.mono hsub).aemeasurable hS
  apply ae_of_ae_map he
  rw [actualPartialChartMeasure_forward_map G μ e S hS hsub]
  exact hP

theorem actualPartialChart_aemeasurable_comp (μ : ASDGeometry.VolumeMeasure G)
    (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G))
    (S : Set (Model 4)) (hS : MeasurableSet S) (hsub : S ⊆ e.source)
    {W : Type*} [MeasurableSpace W] (f : ASDGeometry.Complement G → W)
    (hf : AEMeasurable f (μ.restrict (e '' S))) :
    AEMeasurable (fun z => f (e z)) ((actualPartialChartMeasure G μ e).restrict S) := by
  have he : AEMeasurable e ((actualPartialChartMeasure G μ e).restrict S) :=
    (e.continuousOn_toFun.mono hsub).aemeasurable hS
  have hf' : AEMeasurable f (((actualPartialChartMeasure G μ e).restrict S).map e) := by
    rw [actualPartialChartMeasure_forward_map G μ e S hS hsub]
    exact hf
  exact hf'.comp_aemeasurable' he

#print axioms actualPartialChartMeasure_forward_map
#print axioms actualPartialChart_ae_comp

end KnotHolonomy.ContractRevision20261020.NativePartialChartAEPullback

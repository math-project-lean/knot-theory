import GeometryDensity

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q

/-- Full-chart measure with the original deck order included exactly once. -/
def originalChartMeasure (i : (A).Chart) : Measure E4 :=
  (volume.restrict ((A).domain i)).withDensity (fun z => ENNReal.ofReal (ρ i z))

theorem originalProjection_aemeasurable (i : (A).Chart) :
    AEMeasurable ((A).projection i) (originalChartMeasure x d n S anchor hn Q i) :=
  ((A).projection_continuous i).aemeasurable ((A).domain_open i).measurableSet |>.mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The unrestricted pushforward is supported on the full footprint, so
the original W04 restriction identity yields an exact measure identity. -/
theorem originalFullChart_measure (i : (A).Chart) :
    Measure.map ((A).projection i) (originalChartMeasure x d n S anchor hn Q i) =
      Q.mu.restrict ((A).projection i '' (A).domain i) := by
  have hfoot : MeasurableSet ((A).projection i '' (A).domain i) :=
    ((A).projection_open i ((A).domain i) ((A).domain_open i) Subset.rfl).measurableSet
  have hmem : ∀ᵐ y ∂Measure.map ((A).projection i)
      (originalChartMeasure x d n S anchor hn Q i),
      y ∈ (A).projection i '' (A).domain i := by
    apply (ae_map_iff (originalProjection_aemeasurable x d n S anchor hn Q i) hfoot).mpr
    have hdom : ∀ᵐ z ∂originalChartMeasure x d n S anchor hn Q i,
        z ∈ (A).domain i :=
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
        (ae_restrict_mem ((A).domain_open i).measurableSet)
    exact hdom.mono (fun z hz => ⟨z,hz,rfl⟩)
  have hs := Measure.restrict_eq_self_of_ae_mem hmem
  exact hs.symm.trans (Analytic.W04.originalDensity_fullChartReadback x d n S anchor hn Q i)

/-- Physical integration uses the original Q.mu, its original footprint,
and its exact normalized density. No image of an arbitrary compact is used. -/
theorem originalFullChart_lintegral (i : (A).Chart)
    (f : ActualTwoCapAttachment x d S.completion → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in (A).projection i '' (A).domain i, f y ∂Q.mu) =
      ∫⁻ z in (A).domain i, ENNReal.ofReal (ρ i z) * f ((A).projection i z) := by
  rw [← originalFullChart_measure x d n S anchor hn Q i]
  rw [lintegral_map' hf.aemeasurable (originalProjection_aemeasurable x d n S anchor hn Q i)]
  letI : BorelSpace E4 := PiLp.borelSpace 2
  have hc : ContinuousOn (fun z : E4 => ρ i z) ((A).domain i) :=
    (originalDensity_smooth x d n S anchor hn Q i).continuousOn
  have hd : AEMeasurable (fun z : E4 => ENNReal.ofReal (ρ i z))
      ((volume : Measure E4).restrict ((A).domain i)) :=
    (hc.aemeasurable (μ := (volume : Measure E4)) ((A).domain_open i).measurableSet).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul₀ hd
    (hf.comp_aemeasurable (((A).projection_continuous i).aemeasurable
      ((A).domain_open i).measurableSet))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

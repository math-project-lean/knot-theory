import KnotHolonomy.ProofExecution20261113.OriginalAveragingTestsPushesTheDensityToOnePositiveSum
import KnotHolonomy.ProofExecution20261113.OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.ProofExecution20261113
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualOrbitReadNeedsNoInvarianceOfItsDensity

universe u

theorem the_actual_orbit_read_needs_no_invariance_of_its_density :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U → IsOpen D →
      ∀ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Γ],
        let O := fun γ : Γ => γ.val.1.toHomeomorph;
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, O δ '' Ω = Ω) → (∀ δ, MapsTo (O δ) D D) →
        ∀ W : Model 4 → Model 4,
        (∀ γ : Γ, ∀ x ∈ D, W (O γ x) = γ.val.1 (W x)) →
        (∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ Ω ∩ D → ContinuousOn (fun z => fderiv ℝ f z (W z)) D) →
        (∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ Ω ∩ D →
          let F := fun z => ∑ γ, f (O γ z);
          (∫ z in Ω, ρ z * fderiv ℝ F z (W z)) = 0) →
        ∃ Δ : Model 4 → ℝ, ContDiff ℝ ∞ Δ ∧ 0 < Δ c ∧
          ∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            tsupport f ⊆ Ω ∩ D → (∫ z in Ω, Δ z * fderiv ℝ f z (W z)) = 0 := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hG s R C c U D Ω ρ hν hR hU hopen Γ instΓ O hp hΩ hD W hW hcont htest
  obtain ⟨_, hρ, hpos, _, hae, _⟩ :=
    OriginalOneMeasurableExtensionAndTheActualFiniteGroupReadEveryRegularOrbit.one_measurable_extension_and_the_actual_finite_group_read_every_regular_orbit.{u}
      S hG s R hν hR hU
  let L := fun γ : Γ => γ.val.1
  have hsum :=
    OriginalAveragingTestsPushesTheDensityToOnePositiveSum.averaging_tests_pushes_the_density_to_one_positive_sum
      (Γ := Γ) L Ω D ρ hρ hpos hopen hae hp hΩ hD W hW
  refine ⟨fun z => ∑ γ, ρ ((L γ).symm z), hsum.1, hsum.2.1 c, ?_⟩
  intro f hf hc hs
  exact (hsum.2.2 f hf hc hs (hcont f hf hc hs)).symm.trans (htest f hf hc hs)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let c := C.chart.symm (Completion.surfaceMap disk s);
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      0 < ν → 0 < R → Metric.closedBall c R ⊆ U → IsOpen D →
      ∀ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Γ],
        let O := fun γ : Γ => γ.val.1.toHomeomorph;
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, O δ '' Ω = Ω) → (∀ δ, MapsTo (O δ) D D) →
        ∀ W : Model 4 → Model 4,
        (∀ γ : Γ, ∀ x ∈ D, W (O γ x) = γ.val.1 (W x)) →
        (∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ Ω ∩ D → ContinuousOn (fun z => fderiv ℝ f z (W z)) D) →
        (∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ Ω ∩ D →
          let F := fun z => ∑ γ, f (O γ z);
          (∫ z in Ω, ρ z * fderiv ℝ F z (W z)) = 0) →
        ∃ Δ : Model 4 → ℝ, ContDiff ℝ ∞ Δ ∧ 0 < Δ c ∧
          ∀ f : Model 4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            tsupport f ⊆ Ω ∩ D → (∫ z in Ω, Δ z * fderiv ℝ f z (W z)) = 0 := the_actual_orbit_read_needs_no_invariance_of_its_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualOrbitReadNeedsNoInvarianceOfItsDensity

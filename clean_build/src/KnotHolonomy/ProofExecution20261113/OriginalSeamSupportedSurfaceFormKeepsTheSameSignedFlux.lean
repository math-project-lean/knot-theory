import KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux

open private pullback_is_smooth the_actual_rim_density_reads_the_chosen_beta from
  KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

theorem the_actual_surface_cutoff_preserves_the_same_rims_and_signed_source_flux :
  ∀ {K : Representative} (d : ImmersedDisk K) (freq : ℝ) (β : Bool → LongitudeForm),
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ)
      (Ω : ∀ q : Completion.Surface d, TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
      (N : ProperSourceTwoForm d),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
        b (seam d e (p.1, seamClock d p.2))
          (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) →
      readsActualCurvature d Ω N → ProperSourceFormIntegrable d N →
      ∃ (τ : Completion.Surface d → ℝ)
        (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
        ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
        (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
        closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
        (∀ s, b' s = τ s • b s) ∧
        ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
        (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
        (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
          b' (seam d e (p.1, seamClock d p.2))
            (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
        readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
        let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
          fun p => (b' (Completion.surfaceCore d p)).comp
            (mfderiv IC IS (Completion.surfaceCore d) p)
        let Db := properSourceIntrinsicExteriorDerivative d A
        let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
        let flux := fun p : PuncturedSource d =>
          properSourceFormRatio d p (Db p) - freq * properSourceFormRatio d p (N p)
        (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
        Integrable flux (properSourceAreaMeasure d) ∧
        (∫ p, flux p ∂properSourceAreaMeasure d) =
          (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
          freq * properSourceIntrinsicIntegral d N := by
  intro K d freq β
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  intro b Ω N hb hRim hON hNI
  obtain ⟨τ,hzero,hone,hrange⟩ := CompletionNormalMetricSeam.normalCutoff_exists d
  let b' (s : Completion.Surface d) := τ s • b s
  have hsupp : closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d := by
    intro s hs
    by_contra hn
    have hz : ∀ᶠ q in 𝓝 s, τ q = 0 := hzero.filter_mono (nhds_le_nhdsSet hn)
    obtain ⟨q,hq,hne⟩ := mem_closure_iff_nhds.mp hs {q | τ q = 0} hz
    exact hne hq
  have hb' : ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) := by
    have hp : ContMDiff (𝓡 2).tangent IS ∞
        (fun z : TangentBundle IS (Completion.Surface d) => z.proj) := contMDiff_proj _
    exact (τ.contMDiff.comp hp).mul hb
  have heq (s : Completion.Surface d) (hs : s ∈ CompletionNormalMetricSeam.closedEnds d) :
      b' s = b s := by
    have h : τ s = 1 := (hone.filter_mono (nhds_le_nhdsSet hs)).self_of_nhds
    simp [b',h]
  have hRim' (e : Bool) (p : Circle × Completion.EndTime)
      (v : TangentSpace IE (p.1, seamClock d p.2)) :
      b' (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1 := by
    have hmem : seam d e (p.1, seamClock d p.2) ∈ CompletionNormalMetricSeam.closedEnds d := by
      rw [seamClock_restricts_end d e p]
      exact ⟨_,rfl⟩
    rw [heq _ hmem]
    exact hRim e p v
  refine ⟨τ,b',τ.contMDiff,hrange,hone,hzero,hsupp,fun _ => rfl,hb',heq,hRim',hON,hNI,?_⟩
  intro A Db period flux
  have hEval := pullback_is_smooth d b' hb'
  have hAS := tangentForm_section_contMDiff_of_evaluation IC A hEval
  obtain ⟨hDI, _, _, hStokes⟩ := native_proper_source_current_reference_intrinsic_covector_stokes d A hAS
  have hP : ∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ :=
    the_actual_rim_density_reads_the_chosen_beta d β b' hRim'
  change Integrable (fun p => properSourceFormRatio d p (Db p)) (properSourceAreaMeasure d) at hDI
  change Integrable (fun p => properSourceFormRatio d p (N p)) (properSourceAreaMeasure d) at hNI
  refine ⟨hP, hDI.sub (hNI.const_mul freq), ?_⟩
  have hP' : ∀ e : Bool, properSourceIntrinsicBoundaryCovectorDensity d A e = period e :=
    fun e => funext (hP e)
  change (∫ p, (properSourceFormRatio d p (Db p) - freq * properSourceFormRatio d p (N p))
    ∂properSourceAreaMeasure d) = _
  rw [integral_sub hDI (hNI.const_mul freq), integral_const_mul]
  change properSourceIntrinsicIntegral d Db - freq * properSourceIntrinsicIntegral d N = _
  rw [hStokes, hP' true, hP' false]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (freq : ℝ) (β : Bool → LongitudeForm),
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ)
      (Ω : ∀ q : Completion.Surface d, TangentSpace IS q →L[ℝ] TangentSpace IS q →L[ℝ] ℝ)
      (N : ProperSourceTwoForm d),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
        b (seam d e (p.1, seamClock d p.2))
          (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) →
      readsActualCurvature d Ω N → ProperSourceFormIntegrable d N →
      ∃ (τ : Completion.Surface d → ℝ)
        (b' : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
        ContMDiff IS 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ s, τ s ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.closedEnds d), τ s = 1) ∧
        (∀ᶠ s in 𝓝ˢ (CompletionNormalMetricSeam.seamDomain d)ᶜ, τ s = 0) ∧
        closure {s | τ s ≠ 0} ⊆ CompletionNormalMetricSeam.seamDomain d ∧
        (∀ s, b' s = τ s • b s) ∧
        ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IS (Completion.Surface d) => b' z.proj z.2) ∧
        (∀ s ∈ CompletionNormalMetricSeam.closedEnds d, b' s = b s) ∧
        (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
          b' (seam d e (p.1, seamClock d p.2))
            (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
        readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
        let A : (p : PuncturedSource d) → TangentSpace IC p →L[ℝ] ℝ :=
          fun p => (b' (Completion.surfaceCore d p)).comp
            (mfderiv IC IS (Completion.surfaceCore d) p)
        let Db := properSourceIntrinsicExteriorDerivative d A
        let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
        let flux := fun p : PuncturedSource d =>
          properSourceFormRatio d p (Db p) - freq * properSourceFormRatio d p (N p)
        (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
        Integrable flux (properSourceAreaMeasure d) ∧
        (∫ p, flux p ∂properSourceAreaMeasure d) =
          (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
          freq * properSourceIntrinsicIntegral d N := the_actual_surface_cutoff_preserves_the_same_rims_and_signed_source_flux

end KnotHolonomy.ProofExecution20261113.OriginalSeamSupportedSurfaceFormKeepsTheSameSignedFlux

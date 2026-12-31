import KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
import KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

universe u

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface

open private properSourceBoundaryCurve_contMDiff from
  KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

private theorem zero_rim_is_same_curve {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    Completion.surfaceCore d ∘ properSourceBoundaryCurve d e =
      seam d e ∘ (fun θ : ℝ => (Circle.exp θ, seamClock d Completion.endTimeZero)) := by
  funext θ
  change Completion.surfaceCore d (properSourceBoundaryCurve d e θ) =
    seam d e (Circle.exp θ, seamClock d Completion.endTimeZero)
  rw [seamClock_restricts_end d e (Circle.exp θ, Completion.endTimeZero)]
  cases e
  · exact Completion.core_eq_end_zero _ (Completion.innerSourceBoundary d (Circle.exp θ))
  · exact Completion.core_eq_end_zero _ (Completion.outerSourceBoundary d (Circle.exp θ))

private theorem pullback_is_smooth {K : Representative} (d : ImmersedDisk K) :
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞ (fun z : TangentBundle IC (PuncturedSource d) =>
        b (Completion.surfaceCore d z.proj) (mfderiv IC IS (Completion.surfaceCore d) z.proj z.2)) := by
  let := (G₀ d).surfaceCharts
  let := (G₀ d).surfaceManifold
  intro b hb
  have hT := (G₀ d).surfaceCore_smooth.contMDiff_tangentMap (m := ∞) (by simp)
  exact hb.comp hT

private theorem the_actual_rim_density_reads_the_chosen_beta {K : Representative}
    (d : ImmersedDisk K) (β : Bool → LongitudeForm) :
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      (∀ e (p : Circle × Completion.EndTime)
        (v : TangentSpace IE (p.1, seamClock d p.2)),
        b (seam d e (p.1, seamClock d p.2))
          (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) →
      ∀ (e : Bool) (θ : ℝ),
        properSourceIntrinsicBoundaryCovectorDensity d
          (fun p => (b (Completion.surfaceCore d p)).comp
            (mfderiv IC IS (Completion.surfaceCore d) p)) e θ =
          β e (Circle.exp θ)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)) := by
  let G := G₀ d
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro b hb e θ
  let a := properSourceBoundaryCurve d e
  let p := fun θ : ℝ => (Circle.exp θ, seamClock d Completion.endTimeZero)
  let J := 𝓘(ℝ, ℝ)
  let w : TangentSpace J θ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1
  have ha := (properSourceBoundaryCurve_contMDiff d e).mdifferentiableAt (x := θ) (by simp)
  have hF := G.surfaceCore_smooth.mdifferentiableAt (x := a θ) (by simp)
  have hsBase : ContMDiff J IE ∞ p := contMDiff_circleExp.prodMk contMDiff_const
  have hp := hsBase.mdifferentiableAt (x := θ) (by simp)
  have hSeam := (CompletionNormalMetricSeam.seamSurface_smooth d e).mdifferentiableAt (x := p θ)
    (by simp)
  have hF' := mfderiv_comp_apply θ hF ha w
  have hS' := mfderiv_comp_apply θ hSeam hp w
  have hclock : (Prod.fst : Circle × Completion.SeamTime d → Circle) ∘ p = Circle.exp := rfl
  have hw := mfderiv_comp_apply θ (mdifferentiableAt_fst (x := p θ)) hp w
  rw [hclock, mfderiv_fst] at hw
  change mfderiv J (𝓡 1) Circle.exp θ w =
    (mfderiv J IE p θ w).1 at hw
  have hCurves := zero_rim_is_same_curve d e
  change Completion.surfaceCore d ∘ a = seam d e ∘ p at hCurves
  change b ((Completion.surfaceCore d ∘ a) θ)
      (mfderiv IC IS (Completion.surfaceCore d) (a θ) (mfderiv J IC a θ w)) =
    β e (Circle.exp θ) (mfderiv J (𝓡 1) Circle.exp θ w)
  rw [← hF', hCurves, hS']
  change b (seam d e (p θ)) (mfderiv IE IS (seam d e) (p θ) (mfderiv J IE p θ w)) = _
  rw [hb e (Circle.exp θ, Completion.endTimeZero) (mfderiv J IE p θ w), hw]

/-- Apply the constructive M to the same disk and both ends. Here the actual
    normal curvature is the fixed completed normal connection from the original
    finite chart Stokes. The flux is intrinsic to the original proper source
    carrier and uses its measure, not an unrelated planar parameter area. -/
theorem the_same_original_collared_baseline_has_its_signed_proper_source_scalar_flux :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            ∃ (Ω : ∀ q : Completion.Surface d,
                  TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
                (N : ProperSourceTwoForm d),
              readsActualCurvature d Ω N ∧ ProperSourceFormIntegrable d N ∧
              let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
                fun p => (b (Completion.surfaceCore d p)).comp
                  (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p)
              let Db := properSourceIntrinsicExteriorDerivative d A
              let period := fun (e : Bool) (θ : ℝ) => β e (Circle.exp θ)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
              let flux := fun p : PuncturedSource d =>
                properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p)
              (∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ) ∧
              Integrable flux (properSourceAreaMeasure d) ∧
              (∫ p, flux p ∂properSourceAreaMeasure d) =
                (∫ θ in Icc (-Real.pi) Real.pi, period true θ) -
                (∫ θ in Icc (-Real.pi) Real.pi, period false θ) -
                x.val * properSourceIntrinsicIntegral d N := by
  intro m hm x hx ν ell hν hc K
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hD⟩ :=
    the_same_original_diagonal_baseline_supplies_one_collared_surface_covector m hm x hx ν ell hν hc
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, ?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b, hb, hRim, hOff, _⟩ := hD d
  obtain ⟨Ω, N, _, hON, _, hNI, _, _, _⟩ :=
    the_original_finite_chart_flux_reads_its_actual_oriented_transitions d
  refine ⟨b, hb, hRim, hOff, Ω, N, hON, hNI, ?_⟩
  intro A Db period flux
  have hEval := pullback_is_smooth d b hb
  have hAS := tangentForm_section_contMDiff_of_evaluation IC A hEval
  obtain ⟨hDI, _, _, hStokes⟩ := native_proper_source_current_reference_intrinsic_covector_stokes d A hAS
  have hP : ∀ (e : Bool) (θ : ℝ), properSourceIntrinsicBoundaryCovectorDensity d A e θ = period e θ :=
    the_actual_rim_density_reads_the_chosen_beta d β b hRim
  change Integrable (fun p => properSourceFormRatio d p (Db p)) (properSourceAreaMeasure d) at hDI
  change Integrable (fun p => properSourceFormRatio d p (N p)) (properSourceAreaMeasure d) at hNI
  refine ⟨hP, hDI.sub (hNI.const_mul x.val), ?_⟩
  have hP' : ∀ e : Bool, properSourceIntrinsicBoundaryCovectorDensity d A e = period e :=
    fun e => funext (hP e)
  change (∫ p, (properSourceFormRatio d p (Db p) - x.val * properSourceFormRatio d p (N p))
    ∂properSourceAreaMeasure d) = _
  rw [integral_sub hDI (hNI.const_mul x.val), integral_const_mul]
  change properSourceIntrinsicIntegral d Db - x.val * properSourceIntrinsicIntegral d N = _
  rw [hStokes, hP' true, hP' false]

end KnotHolonomy.ProofExecution20261113.OriginalOneCollaredBaselineHasItsSignedIntrinsicSurfaceFlux

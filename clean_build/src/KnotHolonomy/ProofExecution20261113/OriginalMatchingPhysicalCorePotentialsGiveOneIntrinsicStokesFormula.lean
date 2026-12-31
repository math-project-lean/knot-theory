import KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalCorePotentialsReadTheActualCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

namespace KnotHolonomy.ProofExecution20261113.OriginalMatchingPhysicalCorePotentialsGiveOneIntrinsicStokesFormula

open KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalCorePotentialsReadTheActualCurvature

private theorem glue_fiber_values {X : Type} [TopologicalSpace X] (E : X → Type)
    (ι : Type) (U : ι → Set X) (H : ι → ∀ p, E p)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ p, ∃ i, p ∈ U i)
    (he : ∀ i j p, p ∈ U i → p ∈ U j → H i p = H j p) :
    ∃ A : ∀ p, E p,
      (∀ i p, p ∈ U i → A p = H i p) ∧
      (∀ i p, p ∈ U i → ∀ᶠ q in 𝓝 p, A q = H i q) ∧
      ∀ A' : ∀ p, E p, (∀ i p, p ∈ U i → A' p = H i p) → A' = A := by
  choose j hj using hc
  let A := fun p => H (j p) p
  have hA (i : ι) (p : X) (hp : p ∈ U i) : A p = H i p := he _ i p (hj p) hp
  refine ⟨A,hA,?_,?_⟩
  · intro i p hp
    filter_upwards [(ho i).mem_nhds hp] with q hq
    exact hA i q hq
  · intro A' hA'
    funext p
    exact hA' _ p (hj p)

theorem the_matching_physical_core_potentials_glue_and_read_one_intrinsic_stokes_formula :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (ι : Type) (U : ι → Set (PuncturedSource d))
      (a : ι → Completion.Surface d) (f : ι → PuncturedSource d → ℂ),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    (∀ i, U i ⊆ goodCorePatch d (a i)) →
    (∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f i) (U i)) →
    (∀ i p, p ∈ U i → f i p ≠ 0) →
    (∀ i j p, p ∈ U i → p ∈ U j →
      physicalChartCorePotential d (a i) p + sourceAngularForm d (f i) p =
      physicalChartCorePotential d (a j) p + sourceAngularForm d (f j) p) →
    let H := fun i p => physicalChartCorePotential d (a i) p + sourceAngularForm d (f i) p
    ∃ A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ,
      (∀ i p, p ∈ U i → A p = H i p) ∧
      (∀ i p, p ∈ U i → ∀ᶠ q in 𝓝 p, A q = H i q) ∧
      (∀ A' : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ,
        (∀ i p, p ∈ U i → A' p = H i p) → A' = A) ∧
      ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
      (∀ i e t, properSourceBoundaryCurve d e t ∈ U i →
        properSourceIntrinsicBoundaryCovectorDensity d A e t =
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
          properSourceIntrinsicBoundaryCovectorDensity d (sourceAngularForm d (f i)) e t) ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
      (∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      ∃ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d) (c : E2 → ℝ),
        readsActualCurvature d Ω α ∧
        (∀ (side : Bool) (q : Completion.Surface d),
          q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω q = 0) ∧
        (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro ι U a f ho hc hsub hf hn he H
  obtain ⟨A,hA,hg,huniq⟩ := glue_fiber_values
    (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) ι U H ho hc he
  obtain ⟨Ω,α,c,hread,hend,hratio,hint,hvalue,_⟩ :=
    the_original_physical_chart_normal_connection_has_intrinsic_core_curl d
  have hlocal (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α' : ProperSourceTwoForm d) (hr : readsActualCurvature d Ω' α') (p : PuncturedSource d) :
      ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun q => (⟨q,A q⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun q : PuncturedSource d => TangentSpace (𝓡∂ 2) q →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ q))) p ∧
      properSourceIntrinsicExteriorDerivative d A p = α' p := by
    obtain ⟨i,hi⟩ := hc p
    exact (the_corrected_physical_core_potential_reads_the_actual_curvature_locally
      d Ω' α' hr (a i) (U i) (f i) (ho i) (hsub i) (hf i) (hn i)).2.2 A p hi (hg i p hi)
  have hsm : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) :=
    fun p => (hlocal Ω α hread p).1
  obtain ⟨hbulk,hout,hin,hstokes⟩ :=
    native_proper_source_current_reference_intrinsic_covector_stokes d A hsm
  have hd : properSourceIntrinsicExteriorDerivative d A = α :=
    funext fun p => (hlocal Ω α hread p).2
  refine ⟨A,hA,hg,huniq,hsm,?_,hout,hin,?_,Ω,α,c,hread,hend,hratio,hd,hint,hvalue,?_⟩
  · intro i e t ht
    unfold properSourceIntrinsicBoundaryCovectorDensity
    rw [hA i _ ht]
    rfl
  · intro Ω' α' hr
    have hd' : properSourceIntrinsicExteriorDerivative d A = α' :=
      funext fun p => (hlocal Ω' α' hr p).2
    exact ⟨hd',hd' ▸ hbulk,hd' ▸ hstokes⟩
  · rw [← hd]
    exact hstokes

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (ι : Type) (U : ι → Set (PuncturedSource d))
      (a : ι → Completion.Surface d) (f : ι → PuncturedSource d → ℂ),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    (∀ i, U i ⊆ goodCorePatch d (a i)) →
    (∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (f i) (U i)) →
    (∀ i p, p ∈ U i → f i p ≠ 0) →
    (∀ i j p, p ∈ U i → p ∈ U j →
      physicalChartCorePotential d (a i) p + sourceAngularForm d (f i) p =
      physicalChartCorePotential d (a j) p + sourceAngularForm d (f j) p) →
    let H := fun i p => physicalChartCorePotential d (a i) p + sourceAngularForm d (f i) p
    ∃ A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ,
      (∀ i p, p ∈ U i → A p = H i p) ∧
      (∀ i p, p ∈ U i → ∀ᶠ q in 𝓝 p, A q = H i q) ∧
      (∀ A' : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ,
        (∀ i p, p ∈ U i → A' p = H i p) → A' = A) ∧
      ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
      (∀ i e t, properSourceBoundaryCurve d e t ∈ U i →
        properSourceIntrinsicBoundaryCovectorDensity d A e t =
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
          properSourceIntrinsicBoundaryCovectorDensity d (sourceAngularForm d (f i)) e t) ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
      (∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      ∃ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d) (c : E2 → ℝ),
        readsActualCurvature d Ω α ∧
        (∀ (side : Bool) (q : Completion.Surface d),
          q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω q = 0) ∧
        (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) := the_matching_physical_core_potentials_glue_and_read_one_intrinsic_stokes_formula

end KnotHolonomy.ProofExecution20261113.OriginalMatchingPhysicalCorePotentialsGiveOneIntrinsicStokesFormula

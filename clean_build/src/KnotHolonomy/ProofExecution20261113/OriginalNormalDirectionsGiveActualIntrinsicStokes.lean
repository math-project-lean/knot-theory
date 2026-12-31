import KnotHolonomy.ProofExecution20261113.OriginalMatchingPhysicalCorePotentialsGiveOneIntrinsicStokesFormula
import KnotHolonomy.ProofExecution20261113.OriginalSameNormalVectorGivesMatchingCorrectedPotentials
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates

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

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalMatchingPhysicalCorePotentialsGiveOneIntrinsicStokesFormula
open KnotHolonomy.ProofExecution20261113.OriginalSameNormalVectorGivesMatchingCorrectedPotentials
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsGiveActualIntrinsicStokes

open private properSourceBoundaryCurve_contMDiff from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

theorem the_same_normal_directions_give_actual_intrinsic_stokes :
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
      CompletionOrientedNormalFrame.normalVector d (a i) (Completion.surfaceCore d p)
        (Complex.orthonormalBasisOneI.repr (f i p)) =
      CompletionOrientedNormalFrame.normalVector d (a j) (Completion.surfaceCore d p)
        (Complex.orthonormalBasisOneI.repr (f j p))) →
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
      (∀ i e t, properSourceBoundaryCurve d e t ∈ U i →
        ContDiffAt ℝ ∞ (f i ∘ properSourceBoundaryCurve d e) t ∧
        (f i ∘ properSourceBoundaryCurve d e) t ≠ 0 ∧
        properSourceIntrinsicBoundaryCovectorDensity d A e t =
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
          angularRate (f i ∘ properSourceBoundaryCurve d e) t) ∧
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
  intro ι U a f ho hc hsub hf hn hsame H
  have he (i j : ι) (p : PuncturedSource d) (hi : p ∈ U i) (hj : p ∈ U j) :
      H i p = H j p := by
    have hpatch : U i ∩ U j ⊆ goodCorePatch d (a i) ∩ goodCorePatch d (a j) :=
      inter_subset_inter (hsub i) (hsub j)
    exact (the_same_normal_vector_gives_matching_corrected_potentials d (a i) (a j)
      (U i ∩ U j) (f i) (f j) ((ho i).inter (ho j)) hpatch
      ((hf i).mono inter_subset_left) (fun q hq => hn i q hq.1)
      ((hf j).mono inter_subset_right) (fun q hq => hn j q hq.2)).2.2.2
        (fun q hq => hsame i j q hq.1 hq.2) p ⟨hi,hj⟩
  obtain ⟨A,hA,hg,huniq,hsm,hd,hout,hin,hall,hactual⟩ :=
    the_matching_physical_core_potentials_glue_and_read_one_intrinsic_stokes_formula
      d ι U a f ho hc hsub hf hn he
  refine ⟨A,hA,hg,huniq,hsm,hd,?_,hout,hin,hall,hactual⟩
  intro i e t ht
  have hs := ((hf i).contMDiffAt ((ho i).mem_nhds ht)).comp t
    (properSourceBoundaryCurve_contMDiff d e t)
  refine ⟨hs.contDiffAt, hn i _ ht, ?_⟩
  rw [hd i e t ht]
  exact congrArg (fun x : ℝ =>
    properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t + x)
    ((the_actual_logarithmic_form_reads_products_inverses_and_rims d (U i) (f i)
      (ho i) (hf i) (hn i)).2.2.1 e t ht)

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
      CompletionOrientedNormalFrame.normalVector d (a i) (Completion.surfaceCore d p)
        (Complex.orthonormalBasisOneI.repr (f i p)) =
      CompletionOrientedNormalFrame.normalVector d (a j) (Completion.surfaceCore d p)
        (Complex.orthonormalBasisOneI.repr (f j p))) →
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
      (∀ i e t, properSourceBoundaryCurve d e t ∈ U i →
        ContDiffAt ℝ ∞ (f i ∘ properSourceBoundaryCurve d e) t ∧
        (f i ∘ properSourceBoundaryCurve d e) t ≠ 0 ∧
        properSourceIntrinsicBoundaryCovectorDensity d A e t =
          properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
          angularRate (f i ∘ properSourceBoundaryCurve d e) t) ∧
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
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) := the_same_normal_directions_give_actual_intrinsic_stokes

end KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsGiveActualIntrinsicStokes

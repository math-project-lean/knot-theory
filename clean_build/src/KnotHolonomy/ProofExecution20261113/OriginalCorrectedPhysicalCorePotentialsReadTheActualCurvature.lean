import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalCorePotentialsReadTheActualCurvature

open private physicalPotential_smoothOn physicalChartCorePotential_curl from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

section Local

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem pull_smooth (S : Set E2) (τ : E2 → M)
    (T : ∀ x : E2, E2 →L[ℝ] TangentSpace (𝓡∂ 2) (τ x))
    (hs : UniqueDiffOn ℝ S) (x : E2) (hx : x ∈ S)
    (hτ : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞ τ S x)
    (hT : ∀ y ∈ S, ∀ v, T y v = mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ S y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))
    (A : ∀ p : M, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
    (hA : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : M => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial M ℝ p))) (τ x)) :
    ContDiffWithinAt ℝ ∞ (fun y => (A (τ y)).comp (T y)) S x := by
  have hAC := (contMDiffAt_hom_bundle _ |>.mp hA).2
  have hD := hτ.mfderivWithin_const (m := ∞) (by simp) hx hs.uniqueMDiffOn
  have hP := (hAC.comp_contMDiffWithinAt x hτ).clm_comp hD
  apply ContMDiffWithinAt.contDiffWithinAt
  apply hP.congr_of_eventuallyEq_of_mem _ hx
  let e := trivializationAt E2 (TangentSpace (𝓡∂ 2)) (τ x)
  filter_upwards [self_mem_nhdsWithin,hτ.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (τ x)))] with p hs' hp
  apply ContinuousLinearMap.ext
  intro X
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply]
  change A (τ p) (T p X) =
    (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ (τ p)
      (A (τ p) (e.symmL ℝ (τ p) (e.continuousLinearMapAt ℝ (τ p)
        (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ S p
          ((trivializationAt E2 (TangentSpace 𝓘(ℝ,E2)) x).symmL ℝ p X)))))
  rw [hT p hs' X,Bundle.Trivial.continuousLinearMapAt_trivialization,
    e.symmL_continuousLinearMapAt hp,TangentBundle.symmL_model_space]
  rfl

private theorem pull_sum (S : Set E2) (τ : E2 → M)
    (T : ∀ x : E2, E2 →L[ℝ] TangentSpace (𝓡∂ 2) (τ x))
    (hs : UniqueDiffOn ℝ S) (x : E2) (hx : x ∈ S)
    (hτ : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞ τ S x)
    (hT : ∀ y ∈ S, ∀ v, T y v = mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ S y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v))
    (A B H : ∀ p : M, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
    (hA : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : M => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial M ℝ p))) (τ x))
    (hB : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,B p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : M => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial M ℝ p))) (τ x))
    (h : ∀ᶠ q in 𝓝 (τ x), H q = A q + B q) :
    ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,H p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : M => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial M ℝ p))) (τ x) ∧
    realCovectorExteriorDerivativeWithin (fun y => (H (τ y)).comp (T y)) S x =
      realCovectorExteriorDerivativeWithin (fun y => (A (τ y)).comp (T y)) S x +
      realCovectorExteriorDerivativeWithin (fun y => (B (τ y)).comp (T y)) S x := by
  constructor
  · apply (hA.add_section hB).congr_of_eventuallyEq
    filter_upwards [h] with q hq
    simp only [hq]
    rfl
  let a := fun y => (A (τ y)).comp (T y)
  let b := fun y => (B (τ y)).comp (T y)
  have ha := (pull_smooth S τ T hs x hx hτ hT A hA).differentiableWithinAt (by simp)
  have hb := (pull_smooth S τ T hs x hx hτ hT B hB).differentiableWithinAt (by simp)
  have he : (fun y => (H (τ y)).comp (T y)) =ᶠ[𝓝[S] x] a + b := by
    filter_upwards [hτ.continuousWithinAt.eventually h] with y hy
    rw [hy]
    rfl
  refine Eq.trans ?_ (realCovectorExteriorDerivativeWithin_add a b S x (hs x hx) ha hb)
  unfold realCovectorExteriorDerivativeWithin
  rw [he.fderivWithin_eq_of_mem hx]

end Local

theorem the_corrected_physical_core_potential_reads_the_actual_curvature_locally :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (a : Completion.Surface d) (U : Set (PuncturedSource d)) (f : PuncturedSource d → ℂ),
      IsOpen U → U ⊆ goodCorePatch d a → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
      (∀ p ∈ U, f p ≠ 0) →
      let H := fun p => physicalChartCorePotential d a p + sourceAngularForm d f p
      ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,H p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) U ∧
      (∀ p ∈ U, properSourceIntrinsicExteriorDerivative d H p = α p) ∧
      ∀ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) (p : PuncturedSource d),
        p ∈ U → (∀ᶠ q in 𝓝 p, A q = H q) →
        ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
          (fun q => (⟨q,A q⟩ : TotalSpace (E2 →L[ℝ] ℝ)
            (fun q : PuncturedSource d => TangentSpace (𝓡∂ 2) q →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ q))) p ∧
        properSourceIntrinsicExteriorDerivative d A p = α p := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro Ω α hread a U f ho hsub hf hn H
  obtain ⟨_,hφ,hclosed⟩ := the_actual_logarithmic_form_is_locally_smooth_and_closed d U f ho hf hn
  have hP := (physicalPotential_smoothOn d a).mono hsub
  have localGerm (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
      (p : PuncturedSource d) (hp : p ∈ U) (he : ∀ᶠ q in 𝓝 p, A q = H q) :
      ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun q => (⟨q,A q⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun q : PuncturedSource d => TangentSpace (𝓡∂ 2) q →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ q))) p ∧
      properSourceIntrinsicExteriorDerivative d A p = α p := by
    let p₀ := outerSourceCircle d 1
    let τ := properSourceTotalization d p₀
    let T := fun y => (properSourceInclusionEquiv d (τ y)).symm.toContinuousLinearMap
    have hT (y : E2) (hy : y ∈ PuncturedSource d) (v : E2) :
        T y v = mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ (PuncturedSource d) y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) :=
      congrArg (fun L => L v) (properSourceWithinTangent_eq_inverse d p₀ y hy).symm
    have ht : τ p.val = p := properSourceTotalization_coe d p₀ p
    obtain ⟨hsm,hd⟩ := pull_sum (PuncturedSource d) τ T (properSourceCarrier_uniqueDiffOn d)
      p.val p.property (properSourceTotalization_contMDiffOn d p₀ p.val p.property)
      hT (physicalChartCorePotential d a) (sourceAngularForm d f) A
      (by rw [ht]; exact hP.contMDiffAt (ho.mem_nhds hp))
      (by rw [ht]; exact hφ.contMDiffAt (ho.mem_nhds hp))
      (by rw [ht]; exact he)
    rw [ht] at hsm
    refine ⟨hsm,?_⟩
    have hadd : properSourceIntrinsicExteriorDerivative d A p =
        properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d a) p +
        properSourceIntrinsicExteriorDerivative d (sourceAngularForm d f) p := by
      change realCovectorExteriorDerivativeWithin (properSourceCovectorInclusionCoordinate d p₀ A)
          (PuncturedSource d) p.val =
        realCovectorExteriorDerivativeWithin
          (properSourceCovectorInclusionCoordinate d p₀ (physicalChartCorePotential d a))
          (PuncturedSource d) p.val +
        realCovectorExteriorDerivativeWithin
          (properSourceCovectorInclusionCoordinate d p₀ (sourceAngularForm d f))
          (PuncturedSource d) p.val at hd
      unfold properSourceIntrinsicExteriorDerivative
      dsimp only [p₀] at hd
      rw [hd]
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    have hzero : properSourceIntrinsicExteriorDerivative d (sourceAngularForm d f) p = 0 := hclosed p hp
    rw [hadd,physicalChartCorePotential_curl d Ω α hread a p (hsub hp), hzero, add_zero]
  exact ⟨fun p hp => (localGerm H p hp (Eventually.of_forall fun _ => rfl)).1.contMDiffWithinAt,
    fun p hp => (localGerm H p hp (Eventually.of_forall fun _ => rfl)).2,localGerm⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
    ∀ (a : Completion.Surface d) (U : Set (PuncturedSource d)) (f : PuncturedSource d → ℂ),
      IsOpen U → U ⊆ goodCorePatch d a → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
      (∀ p ∈ U, f p ≠ 0) →
      let H := fun p => physicalChartCorePotential d a p + sourceAngularForm d f p
      ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,H p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) U ∧
      (∀ p ∈ U, properSourceIntrinsicExteriorDerivative d H p = α p) ∧
      ∀ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) (p : PuncturedSource d),
        p ∈ U → (∀ᶠ q in 𝓝 p, A q = H q) →
        ContMDiffAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
          (fun q => (⟨q,A q⟩ : TotalSpace (E2 →L[ℝ] ℝ)
            (fun q : PuncturedSource d => TangentSpace (𝓡∂ 2) q →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ q))) p ∧
        properSourceIntrinsicExteriorDerivative d A p = α p := the_corrected_physical_core_potential_reads_the_actual_curvature_locally

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedPhysicalCorePotentialsReadTheActualCurvature

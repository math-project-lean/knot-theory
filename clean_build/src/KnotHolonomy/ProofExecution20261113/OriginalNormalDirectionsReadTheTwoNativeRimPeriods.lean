import KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsGiveActualIntrinsicStokes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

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
open KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsGiveActualIntrinsicStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsReadTheTwoNativeRimPeriods

private theorem shift_rate (w : Circle → ℂ)
    (hs : ContDiff ℝ ∞ (w ∘ Circle.exp)) (hn : ∀ z, w z ≠ 0) :
    let F := w ∘ Circle.exp
    Periodic F (2 * Real.pi) ∧ Periodic (angularRate F) (2 * Real.pi) ∧
    Continuous (angularRate F) ∧ IntervalIntegrable (angularRate F) volume 0 (2 * Real.pi) ∧
    (∫ t in Icc (-Real.pi) Real.pi, angularRate F t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate F t) := by
  intro F
  have hf : Periodic F (2 * Real.pi) := fun t => congrArg w (Circle.exp_add_two_pi t)
  have hr : Periodic (angularRate F) (2 * Real.pi) := by
    intro t
    have hd : deriv F (t + 2 * Real.pi) = deriv F t := by
      rw [← deriv_comp_add_const F (2 * Real.pi) t,
        show (fun u => F (u + 2 * Real.pi)) = F from funext hf]
    unfold angularRate
    rw [hf t, hd]
  have hc : Continuous (angularRate F) :=
    Complex.continuous_im.comp ((hs.continuous.inv₀ (fun t => hn (Circle.exp t))).mul
      (hs.continuous_deriv (by simp)))
  refine ⟨hf, hr, hc, hc.intervalIntegrable _ _, ?_⟩
  have h := hr.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]), h]

theorem the_same_normal_directions_read_the_two_native_rim_periods :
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
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
        ∀ w : Bool → Circle → ℂ,
          (∀ e, ContDiff ℝ ∞ (w e ∘ Circle.exp)) → (∀ e z, w e z ≠ 0) →
          (∀ e t, ∃ i, properSourceBoundaryCurve d e t ∈ U i ∧
            properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
              angularRate (f i ∘ properSourceBoundaryCurve d e) t = angularRate (w e ∘ Circle.exp) t) →
          let D := fun e => angularRate (w e ∘ Circle.exp)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), D true t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), D false t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (w e ∘ Circle.exp) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
          properSourceIntrinsicIntegral d α = flux ∧
          (∫ x in (PuncturedSource d), c x) = flux ∧
          ∀ (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
            (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
            properSourceIntrinsicIntegral d α' = flux := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro ι U a f ho hc hsub hf hn hsame H
  obtain ⟨A,hA,hg,huniq,hsm,hd,hr,hout,hin,hall,Ω,α,c,hread,hend,hratio,hder,hint,hval,hst⟩ :=
    the_same_normal_directions_give_actual_intrinsic_stokes d ι U a f ho hc hsub hf hn hsame
  refine ⟨A,hA,hg,huniq,hsm,hd,hr,hout,hin,hall,Ω,α,c,hread,hend,hratio,hder,hint,hval,hst,?_⟩
  intro w hs hz hw D flux
  have he (e : Bool) : properSourceIntrinsicBoundaryCovectorDensity d A e = D e := by
    funext t
    obtain ⟨i,hi,hrim⟩ := hw e t
    exact (hr i e t hi).2.2.trans hrim
  have hshift (e : Bool) :
      (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), D e t) := by
    rw [he e]
    exact (shift_rate (w e) (hs e) (hz e)).2.2.2.2
  have hflux : properSourceIntrinsicIntegral d α = flux := by
    rw [hst, hshift true, hshift false]
  refine ⟨?_, hflux, hval.symm.trans hflux, ?_⟩
  · intro e
    obtain ⟨hp,hp',hcont,hint',_⟩ := shift_rate (w e) (hs e) (hz e)
    exact ⟨he e,hp,hp',hcont,hint',hshift e⟩
  · intro Ω' α' hread'
    rw [(hall Ω' α' hread').2.2, hshift true, hshift false]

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
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
        ∀ w : Bool → Circle → ℂ,
          (∀ e, ContDiff ℝ ∞ (w e ∘ Circle.exp)) → (∀ e z, w e z ≠ 0) →
          (∀ e t, ∃ i, properSourceBoundaryCurve d e t ∈ U i ∧
            properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
              angularRate (f i ∘ properSourceBoundaryCurve d e) t = angularRate (w e ∘ Circle.exp) t) →
          let D := fun e => angularRate (w e ∘ Circle.exp)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), D true t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), D false t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (w e ∘ Circle.exp) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
          properSourceIntrinsicIntegral d α = flux ∧
          (∫ x in (PuncturedSource d), c x) = flux ∧
          ∀ (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
            (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
            properSourceIntrinsicIntegral d α' = flux := the_same_normal_directions_read_the_two_native_rim_periods

end KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsReadTheTwoNativeRimPeriods

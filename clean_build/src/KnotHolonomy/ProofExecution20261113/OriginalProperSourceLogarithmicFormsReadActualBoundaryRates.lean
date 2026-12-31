import KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed
import KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed
open private angle pull_angle from KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed
open private properSourceBoundaryCurve_contMDiff from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates

private theorem scalar_product (f g : E2 → ℂ) (S : Set E2) (x v : E2)
    (hu : UniqueDiffWithinAt ℝ S x) (hf : DifferentiableWithinAt ℝ f S x)
    (hg : DifferentiableWithinAt ℝ g S x) (hn : f x ≠ 0) (hm : g x ≠ 0) :
    ((f x * g x)⁻¹ * fderivWithin ℝ (f * g) S x v).im =
      ((f x)⁻¹ * fderivWithin ℝ f S x v).im + ((g x)⁻¹ * fderivWithin ℝ g S x v).im := by
  rw [fderivWithin_mul hu hf hg,← Complex.add_im]
  apply congrArg Complex.im
  change (f x * g x)⁻¹ * (f x * _ + g x * _) = _
  field_simp
  exact add_comm _ _

private theorem scalar_inverse (f : E2 → ℂ) (S : Set E2) (x v : E2)
    (hu : UniqueDiffWithinAt ℝ S x) (hf : DifferentiableWithinAt ℝ f S x) (hn : f x ≠ 0) :
    (((f x)⁻¹)⁻¹ * fderivWithin ℝ (Inv.inv ∘ f) S x v).im =
      -((f x)⁻¹ * fderivWithin ℝ f S x v).im := by
  have hd := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp_hasFDerivWithinAt x hf.hasFDerivWithinAt
  rw [hd.fderivWithin hu,← Complex.neg_im]
  apply congrArg Complex.im
  change ((f x)⁻¹)⁻¹ * (-((f x)⁻¹ * fderivWithin ℝ f S x v * (f x)⁻¹)) = _
  field_simp

private theorem boundary_rate {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (f : X → ℂ) (γ : ℝ → X) (t : ℝ)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ γ t) :
    ((f (γ t))⁻¹ * mvfderiv (𝓡∂ 2) f (γ t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 2) γ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))).im =
        angularRate (f ∘ γ) t := by
  have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mvfderiv_comp t (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv] at hc
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hc
  unfold angularRate
  rw [← hc]
  rfl

-- actual
private theorem read_coordinate {K : Representative} (d : ImmersedDisk K)
    (f : PuncturedSource d → ℂ) (p : PuncturedSource d)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f p) (v : E2) :
    let τ := properSourceTotalization d p
    DifferentiableWithinAt ℝ (f ∘ τ) (PuncturedSource d) (p : E2) ∧
    sourceAngularForm d f p ((properSourceInclusionEquiv d p).symm v) =
      ((f (τ p.val))⁻¹ * fderivWithin ℝ (f ∘ τ) (PuncturedSource d) p.val v).im := by
  intro τ
  have hτ := properSourceTotalization_contMDiffOn d p p.val p.property
  have hf' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f (τ p.val) := by
    simpa only [τ,properSourceTotalization_coe] using hf
  constructor
  · exact (contMDiffWithinAt_iff_contDiffWithinAt.mp
    (hf'.comp_contMDiffWithinAt _ hτ)).differentiableWithinAt (by simp)
  have hv : (properSourceInclusionEquiv d (τ p.val)).symm v =
      mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ (PuncturedSource d) p.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val).symm v) :=
    congrArg (fun L : E2 →L[ℝ] TangentSpace (𝓡∂ 2) (τ p.val) => L v) (properSourceWithinTangent_eq_inverse d p p.val p.property).symm
  have hh := pull_angle τ f p.val hτ hf' (properSourceCarrier_uniqueDiffOn d p.val p.property) v
  rw [← hv] at hh
  have hc : τ p.val = p := properSourceTotalization_coe d p p
  exact (congrArg (fun q : PuncturedSource d => sourceAngularForm d f q ((properSourceInclusionEquiv d q).symm v))
    hc.symm).trans hh

theorem the_actual_logarithmic_form_reads_products_inverses_and_rims :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : Set (PuncturedSource d))
      (f : PuncturedSource d → ℂ), IsOpen U → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
    (∀ p ∈ U, f p ≠ 0) →
    (∀ g : PuncturedSource d → ℂ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ g U →
      (∀ p ∈ U, g p ≠ 0) → ∀ p ∈ U,
        sourceAngularForm d (fun q => f q * g q) p = sourceAngularForm d f p + sourceAngularForm d g p) ∧
    (∀ p ∈ U, sourceAngularForm d (fun q => (f q)⁻¹) p = -sourceAngularForm d f p) ∧
    (∀ (e : Bool) (t : ℝ), properSourceBoundaryCurve d e t ∈ U →
      properSourceIntrinsicBoundaryCovectorDensity d (sourceAngularForm d f) e t =
        angularRate (f ∘ properSourceBoundaryCurve d e) t) ∧
    ∀ p ∈ U, properSourceIntrinsicExteriorDerivative d (sourceAngularForm d f) p = 0 := by
  intro K d U f hU hf hn
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg hm p hp
    have sf := hf.contMDiffAt (hU.mem_nhds hp)
    have sg := hg.contMDiffAt (hU.mem_nhds hp)
    have sfg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun q => f q * g q) p :=
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp p sf).clm_apply sg
    refine ContinuousLinearMap.ext ?_
    intro X
    obtain ⟨v,rfl⟩ := (properSourceInclusionEquiv d p).symm.surjective X
    obtain ⟨df,ef⟩ := read_coordinate d f p sf v
    obtain ⟨dg,eg⟩ := read_coordinate d g p sg v
    refine (read_coordinate d (fun q => f q * g q) p sfg v).2.trans (Eq.trans ?_ (congrArg₂ (· + ·) ef.symm eg.symm))
    exact scalar_product (f ∘ properSourceTotalization d p) (g ∘ properSourceTotalization d p)
      (PuncturedSource d) p.val v (properSourceCarrier_uniqueDiffOn d p.val p.property)
      df dg (by simpa only [Function.comp_apply,properSourceTotalization_coe] using hn p hp)
      (by simpa only [Function.comp_apply,properSourceTotalization_coe] using hm p hp)
  · intro p hp
    have sf := hf.contMDiffAt (hU.mem_nhds hp)
    have si : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun q => (f q)⁻¹) p :=
      (contDiffAt_inv ℝ (hn p hp) : ContDiffAt ℝ ∞ Inv.inv (f p)).contMDiffAt.comp p sf
    refine ContinuousLinearMap.ext ?_
    intro X
    obtain ⟨v,rfl⟩ := (properSourceInclusionEquiv d p).symm.surjective X
    obtain ⟨df,ef⟩ := read_coordinate d f p sf v
    refine (read_coordinate d (fun q => (f q)⁻¹) p si v).2.trans (Eq.trans ?_ (congrArg Neg.neg ef.symm))
    exact scalar_inverse (f ∘ properSourceTotalization d p) (PuncturedSource d) p.val v (properSourceCarrier_uniqueDiffOn d p.val p.property)
      df (by simpa only [Function.comp_apply,properSourceTotalization_coe] using hn p hp)
  · intro e t ht
    exact boundary_rate f (properSourceBoundaryCurve d e) t (hf.contMDiffAt (hU.mem_nhds ht))
      (properSourceBoundaryCurve_contMDiff d e t)
  · exact (the_actual_logarithmic_form_is_locally_smooth_and_closed d U f hU hf hn).2.2

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : Set (PuncturedSource d))
      (f : PuncturedSource d → ℂ), IsOpen U → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
    (∀ p ∈ U, f p ≠ 0) →
    (∀ g : PuncturedSource d → ℂ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ g U →
      (∀ p ∈ U, g p ≠ 0) → ∀ p ∈ U,
        sourceAngularForm d (fun q => f q * g q) p = sourceAngularForm d f p + sourceAngularForm d g p) ∧
    (∀ p ∈ U, sourceAngularForm d (fun q => (f q)⁻¹) p = -sourceAngularForm d f p) ∧
    (∀ (e : Bool) (t : ℝ), properSourceBoundaryCurve d e t ∈ U →
      properSourceIntrinsicBoundaryCovectorDensity d (sourceAngularForm d f) e t =
        angularRate (f ∘ properSourceBoundaryCurve d e) t) ∧
    ∀ p ∈ U, properSourceIntrinsicExteriorDerivative d (sourceAngularForm d f) p = 0 := the_actual_logarithmic_form_reads_products_inverses_and_rims

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsReadActualBoundaryRates

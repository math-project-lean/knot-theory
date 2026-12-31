import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

private theorem dense_inside (c : E2) (r : ℝ) (hr : 0 < r) (h : ‖c‖ + r < 1) :
    Metric.closedBall (0 : E2) 1 \ Metric.ball c r ⊆
      closure (interior (Metric.closedBall (0 : E2) 1 \ Metric.ball c r)) := by
  intro x hx
  change x ∈ closure (interior (Metric.closedBall (0:E2) 1 ∩ (Metric.ball c r)ᶜ))
  rw [interior_inter,interior_closedBall _ one_ne_zero, interior_compl,
    closure_ball _ hr.ne']
  by_cases hxc : x ∈ Metric.closedBall c r
  · apply Metric.isOpen_ball.inter_closure
    constructor
    · rw [Metric.mem_ball,dist_zero_right]
      have hd := dist_triangle x c 0
      rw [dist_zero_right,dist_zero_right] at hd
      linarith [Metric.mem_closedBall.mp hxc]
    · rw [closure_compl,interior_closedBall _ hr.ne']
      exact hx.2
  · apply Metric.isClosed_closedBall.isOpen_compl.closure_inter
    rw [closure_ball _ one_ne_zero]
    exact ⟨hx.1,hxc⟩

private theorem potential (S : Set E2) (x : E2) (g : E2 → ℂ)
    (a : E2 → E2 →L[ℝ] ℝ) (hs : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (hc : x ∈ closure (interior S))
    (hg : ContDiffWithinAt ℝ ∞ g S x) (hn : g x ≠ 0)
    (ha : ∀ᶠ y in 𝓝[S] x, DifferentiableWithinAt ℝ g S y ∧
      ∀ v, a y v = ((g y)⁻¹ * fderivWithin ℝ g S y v).im) :
    ∀ u v, fderivWithin ℝ a S x u v = fderivWithin ℝ a S x v u := by
  let c := (g x)⁻¹
  let F := Complex.imCLM ∘ Complex.log ∘ (fun y => c * g y)
  have hsx : c * g x ∈ Complex.slitPlane := by simp [c,hn]
  have hcg : ContDiffWithinAt ℝ ∞ (fun y => c * g y) S x :=
    (contDiffWithinAt_const (c := c)).mul hg
  have hlog : ContDiffAt ℝ ∞ Complex.log (c * g x) := (Complex.contDiffAt_log hsx).restrict_scalars ℝ
  have hF : ContDiffWithinAt ℝ ∞ F S x :=
    Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt x
      (hlog.comp_contDiffWithinAt x hcg)
  have hloc : a =ᶠ[𝓝[S] x] fderivWithin ℝ F S := by
    filter_upwards [ha,self_mem_nhdsWithin,
      hcg.continuousWithinAt.eventually (Complex.isOpen_slitPlane.mem_nhds hsx)] with y hy hys hsl
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt y
      ((Complex.hasStrictFDerivAt_log_real hsl).hasFDerivAt.comp_hasFDerivWithinAt y
        (hy.1.hasFDerivWithinAt.const_mul c)))
    have hder := hd.fderivWithin (hs y hys)
    apply ContinuousLinearMap.ext
    intro v
    rw [hy.2 v]
    unfold F
    rw [hder]
    change _ = ((c * g y)⁻¹ * (c * fderivWithin ℝ g S y v)).im
    rw [mul_inv_rev,← mul_assoc, mul_assoc _ c⁻¹ c, inv_mul_cancel₀ (inv_ne_zero hn),mul_one]
  rw [hloc.fderivWithin_eq (hloc.eq_of_nhdsWithin hx)]
  exact hF.isSymmSndFDerivWithinAt (by simp) hs hc hx


section Local

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private def angle (f : M → ℂ) (p : M) : TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (f p)⁻¹).comp (mvfderiv (𝓡∂ 2) f p))

private theorem smooth_local (U : Set M) (f : M → ℂ)
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U) (hn : ∀ p ∈ U, f p ≠ 0) :
    ContMDiffOn (𝓡∂ 2).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) M => angle f z.proj z.2)
      ((π E2 (TangentSpace (𝓡∂ 2))) ⁻¹' U) ∧
    ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,angle f p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : M => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial M ℝ p))) U := by
  have inv (x : M) (hx : x ∈ U) :
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (fun y => (f y)⁻¹) x :=
    (contDiffAt_inv ℝ (hn x hx) : ContDiffAt ℝ ∞ Inv.inv (f x)).contMDiffAt.comp x
      (hf.contMDiffAt (hU.mem_nhds hx))
  constructor
  · have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    have hv := (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ) (n := ∞)).comp_contMDiffOn ht
    have hd : ContMDiffOn (𝓡∂ 2).tangent 𝓘(ℝ,ℂ) ∞
        (fun z : TangentBundle (𝓡∂ 2) M => mvfderiv (𝓡∂ 2) f z.proj z.2)
        ((π E2 (TangentSpace (𝓡∂ 2))) ⁻¹' U) := by
      apply hv.congr
      intro z hz
      change mfderiv (𝓡∂ 2) 𝓘(ℝ,ℂ) f z.proj z.2 = mfderivWithin (𝓡∂ 2) 𝓘(ℝ,ℂ) f U z.proj z.2
      rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]
    have hi : ContMDiffOn (𝓡∂ 2).tangent 𝓘(ℝ,ℂ) ∞
        (fun z : TangentBundle (𝓡∂ 2) M => (f z.proj)⁻¹)
        ((π E2 (TangentSpace (𝓡∂ 2))) ⁻¹' U) := fun z hz =>
      ((inv z.proj hz).comp z (Bundle.contMDiffAt_proj (TangentSpace (𝓡∂ 2)))).contMDiffWithinAt
    exact Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn (((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.comp_contMDiffOn hi).clm_apply hd)
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id,?_⟩
    have hm := (ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.contMDiffAt.comp x (inv x hx)
    have hd := (hf.contMDiffAt (hU.mem_nhds hx)).mfderiv_const (m := ∞) (by simp)
    have hh := (contMDiffAt_const (c := Complex.imCLM)).clm_comp (hm.clm_comp hd)
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with y
    apply ContinuousLinearMap.ext
    intro v
    unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
    have he (w : ℂ) :
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) (f x)).continuousLinearMapAt ℝ (f y) w = w :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L w)
        (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (f x) (f y))
    simp only [ContinuousLinearMap.comp_apply, he, id_eq,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    rfl



omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem pull_angle {S : Set E2} (τ : E2 → M) (f : M → ℂ) (x : E2)
    (hτ : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞ τ S x)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f (τ x))
    (hs : UniqueDiffWithinAt ℝ S x) (v : E2) :
    angle f (τ x) (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ S x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) =
    ((f (τ x))⁻¹ * fderivWithin ℝ (f ∘ τ) S x v).im := by
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
    (mvfderiv_comp_mfderivWithin x (hf.mdifferentiableAt (by simp))
      (hτ.mdifferentiableWithinAt (by simp)) hs.uniqueMDiffWithinAt)
  rw [mvfderivWithin_eq_fderivWithin] at h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem pull_closed (S : Set E2) (τ : E2 → M)
    (T : ∀ x : E2, E2 →L[ℝ] TangentSpace (𝓡∂ 2) (τ x))
    (hs : UniqueDiffOn ℝ S)
    (hτ : ContMDiffOn 𝓘(ℝ,E2) (𝓡∂ 2) ∞ τ S)
    (hT : ∀ x ∈ S, ∀ v, T x v = mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ S x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
    (f : M → ℂ) (U : Set M) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U) (hn : ∀ p ∈ U, f p ≠ 0)
    (x : E2) (hx : x ∈ S) (hc : x ∈ closure (interior S)) (hp : τ x ∈ U) :
    let a := fun y => (angle f (τ y)).comp (T y)
    ∀ u v, fderivWithin ℝ a S x u v = fderivWithin ℝ a S x v u := by
  intro a
  have smooth (y) (hy : y ∈ S) (hz : τ y ∈ U) : ContDiffWithinAt ℝ ∞ (f ∘ τ) S y :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((hf.contMDiffAt (hU.mem_nhds hz)).comp_contMDiffWithinAt y (hτ y hy))
  apply potential S x (f ∘ τ) a hs hx hc (smooth x hx hp) (hn _ hp)
  filter_upwards [self_mem_nhdsWithin,
    (hτ x hx).continuousWithinAt.eventually (hU.mem_nhds hp)] with y hy hz
  refine ⟨(smooth y hy hz).differentiableWithinAt (by simp),?_⟩
  intro v
  change angle f (τ y) (T y v) = _
  rw [hT y hy v]
  exact pull_angle τ f y (hτ y hy) (hf.contMDiffAt (hU.mem_nhds hz)) (hs y hy) v

end Local

-- actual
def sourceAngularForm {K : Representative} (d : ImmersedDisk K) (f : PuncturedSource d → ℂ)
    (p : PuncturedSource d) : TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (f p)⁻¹).comp (mvfderiv (𝓡∂ 2) f p))

theorem the_actual_logarithmic_form_is_locally_smooth_and_closed :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : Set (PuncturedSource d))
      (f : PuncturedSource d → ℂ), IsOpen U → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
    (∀ p ∈ U, f p ≠ 0) →
    let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
      fun p => Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (f p)⁻¹).comp (mvfderiv (𝓡∂ 2) f p))
    ContMDiffOn (𝓡∂ 2).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => A z.proj z.2)
      ((π E2 (TangentSpace (𝓡∂ 2))) ⁻¹' U) ∧
    ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) U ∧
    ∀ p ∈ U, properSourceIntrinsicExteriorDerivative d A p = 0 := by
  intro K d U f hU hf hn A
  obtain ⟨het,hsec⟩ := smooth_local U f hU hf hn
  refine ⟨het,hsec,?_⟩
  intro p hp
  let p₀ := outerSourceCircle d 1
  let τ := properSourceTotalization d p₀
  let T := fun y => (properSourceInclusionEquiv d (τ y)).symm.toContinuousLinearMap
  have hT (y : E2) (hy : y ∈ PuncturedSource d) (v : E2) :
      T y v = mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) τ (PuncturedSource d) y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) := by
    exact congrArg (fun L : E2 →L[ℝ] TangentSpace (𝓡∂ 2) (τ y) => L v)
      (properSourceWithinTangent_eq_inverse d p₀ y hy).symm
  have hmem : τ p.val ∈ U := by simpa only [τ,properSourceTotalization_coe] using hp
  have hsym := pull_closed (PuncturedSource d) τ T (properSourceCarrier_uniqueDiffOn d)
    (properSourceTotalization_contMDiffOn d p₀) hT f U hU hf hn p.val p.property
    (dense_inside (punctureGeometry d).center (punctureGeometry d).radius
      (punctureGeometry d).radius_pos (punctureGeometry d).margin p.property) hmem
  apply ContinuousAlternatingMap.ext
  intro v
  change realCovectorExteriorDerivativeWithin
    (properSourceCovectorInclusionCoordinate d p₀ (sourceAngularForm d f)) (PuncturedSource d)
    p.val (fun i => properSourceInclusionEquiv d p (v i)) = 0
  rw [realCovectorExteriorDerivativeWithin_apply,sub_eq_zero]
  exact hsym (properSourceInclusionEquiv d p (v 0)) (properSourceInclusionEquiv d p (v 1))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : Set (PuncturedSource d))
      (f : PuncturedSource d → ℂ), IsOpen U → ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U →
    (∀ p ∈ U, f p ≠ 0) →
    let A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ :=
      fun p => Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (f p)⁻¹).comp (mvfderiv (𝓡∂ 2) f p))
    ContMDiffOn (𝓡∂ 2).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => A z.proj z.2)
      ((π E2 (TangentSpace (𝓡∂ 2))) ⁻¹' U) ∧
    ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) U ∧
    ∀ p ∈ U, properSourceIntrinsicExteriorDerivative d A p = 0 := the_actual_logarithmic_form_is_locally_smooth_and_closed

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

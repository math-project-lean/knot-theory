import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global extension of smooth diffeomorphism germs

A normalized germ is joined to the identity by its actual linear interpolation.
Uniform control of its derivative near the compact time axis produces a genuine
smooth partial diffeomorphism on one common neighborhood. The compact local-motion
extension then supplies a global ambient map agreeing with the germ near zero.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.DiffeomorphismGermExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual common smooth inverse chart around a compact time axis on which the derivative is the identity. -/
theorem exists_axis_inverse_chart
    (G : ℝ × E → ℝ × E) (hG : ContDiff ℝ ∞ G)
    (haxis : ∀ t : ℝ, HasFDerivAt G (ContinuousLinearMap.id ℝ (ℝ × E)) (t, 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ A : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      (∀ z, A z = G z) ∧
      Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) r ⊆ A.source ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target := by
  let Ω : Set (ℝ × E) :=
    {z | ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ (ℝ × E)‖ < (1 / 2 : ℝ)} ∩
    {z | ∃ T : (ℝ × E) ≃L[ℝ] (ℝ × E), (T : (ℝ × E) →L[ℝ] (ℝ × E)) = fderiv ℝ G z}
  have hD : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have hΩ : IsOpen Ω :=
    (isOpen_lt (hD.sub continuous_const).norm continuous_const).inter
      (ContinuousLinearEquiv.isOpen.preimage hD)
  have hΩaxis (t : ℝ) : (t, (0 : E)) ∈ Ω := by
    constructor
    · simp [(haxis t).fderiv]
    · exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × E), (haxis t).fderiv.symm⟩
  have hnear : ∀ᶠ x in 𝓝 (0 : E), ∀ t ∈ Icc (-1 : ℝ) 2, (t, x) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact continuous_swap.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hΩaxis t))
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp hnear
  let S : Set (ℝ × E) := Ioo (-1 : ℝ) 2 ×ˢ Metric.ball (0 : E) r
  have hS : IsOpen S := isOpen_Ioo.prod Metric.isOpen_ball
  have hSconv : Convex ℝ S := (convex_Ioo (-1 : ℝ) 2).prod (convex_ball (0 : E) r)
  have hSΩ : S ⊆ Ω := by
    intro z hz
    exact hrΩ hz.2 z.1 ⟨hz.1.1.le, hz.1.2.le⟩
  have happ : ApproximatesLinearOn G
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E)) : (ℝ × E) →L[ℝ] (ℝ × E)) S (1 / 2) := by
    intro x hx y hy
    exact hSconv.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hG.differentiable (by simp) z)
      (fun z hz => (hSΩ hz).1.le) hy hx
  let A := happ.toOpenPartialHomeomorph G S (Or.inr (by norm_num)) hS
  refine ⟨r / 2, by positivity, A, (fun _ => rfl), ?_, hG.contDiffOn, ?_⟩
  · intro z hz
    change z ∈ S
    refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hz.2 (by linarith))
  · intro y hy
    obtain ⟨T, hT⟩ := (hSΩ (A.map_target hy)).2
    apply (A.contDiffAt_symm (f₀' := T) hy ?_ hG.contDiffAt).contDiffWithinAt
    rw [hT]
    exact (hG.differentiable (by simp) _).hasFDerivAt

/-- The actual time-preserving straight-line interpolation of a normalized smooth map. -/
def interpolation (g : E → E) (p : ℝ × E) : ℝ × E :=
  (p.1, p.2 + p.1 • (g p.2 - p.2))

omit [FiniteDimensional ℝ E] in
theorem interpolation_contDiff (g : E → E) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (interpolation g) :=
  contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.smul ((hg.comp contDiff_snd).sub contDiff_snd)))

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The total interpolation has identity derivative on the entire time axis. -/
theorem interpolation_hasFDerivAt_axis (g : E → E) (hzero : g 0 = 0)
    (hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0) (t : ℝ) :
    HasFDerivAt (interpolation g) (ContinuousLinearMap.id ℝ (ℝ × E)) (t, 0) := by
  have hR : HasFDerivAt (fun x : E => g x - x) (0 : E →L[ℝ] E) 0 := by
    have hh := hderiv.sub (hasFDerivAt_id (0 : E))
    rw [show g - id = (fun x : E => g x - x) from rfl, sub_self] at hh
    exact hh
  have hRc : HasFDerivAt (fun p : ℝ × E => g p.2 - p.2)
      (0 : (ℝ × E) →L[ℝ] E) (t, 0) := by
    have hp : HasFDerivAt (Prod.snd : ℝ × E → E) (ContinuousLinearMap.snd ℝ ℝ E) (t, 0) := hasFDerivAt_snd
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using hR.comp (t, (0 : E)) hp
  have hM : HasFDerivAt (fun p : ℝ × E => p.1 • (g p.2 - p.2))
      (0 : (ℝ × E) →L[ℝ] E) (t, 0) := by
    have hp : HasFDerivAt (Prod.fst : ℝ × E → ℝ) (ContinuousLinearMap.fst ℝ ℝ E) (t, 0) := hasFDerivAt_fst
    have hh := hp.smul hRc
    rw [show (Prod.fst • (fun p : ℝ × E => g p.2 - p.2)) =
      (fun p : ℝ × E => p.1 • (g p.2 - p.2)) from rfl] at hh
    simpa [hzero] using hh
  convert hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hM) using 1
  · rfl
  · ext p <;> simp

/-- A smooth map fixing zero with identity derivative has a compactly supported global
ambient isotopy whose endpoint agrees with it on a neighborhood of zero. -/
theorem exists_normalized_germ_diffeotopy (g : E → E) (hg : ContDiff ℝ ∞ g)
    (hzero : g 0 = 0) (hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E, ∃ L : Set E,
      IsCompact L ∧ (∀ t : unitInterval, ∀ x ∉ L, Φ (t, x) = x) ∧
      Φ.final =ᶠ[𝓝 (0 : E)] g := by
  obtain ⟨r, hr, A, hA, hsource, hAs, hAt⟩ := exists_axis_inverse_chart
    (interpolation g) (interpolation_contDiff g hg) (interpolation_hasFDerivAt_axis g hzero hderiv)
  obtain ⟨Φ, L, hL, hfix, hmove⟩ := LocalMotionExtension.exists_localMotion_diffeotopy
    A hAs hAt (fun z _ => by rw [hA]; rfl)
    (Metric.closedBall (0 : E) r) (isCompact_closedBall _ _) hsource
  refine ⟨Φ, L, hL, hfix, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hr] with x hx
  have hm := hmove 1 x hx
  simpa [hA, interpolation, TauCeti.Diffeotopy.final_apply] using hm


/-- The affine global coordinate change used to normalize a local diffeomorphism. -/
def affineDiffeomorph (L : E ≃L[ℝ] E) (b : E) : E ≃ₘ[ℝ] E where
  toEquiv :=
    { toFun := fun x => L x + b
      invFun := fun y => L.symm (y - b)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  contMDiff_toFun := (L.contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

omit [FiniteDimensional ℝ E] in
@[simp] theorem affineDiffeomorph_apply (L : E ≃L[ℝ] E) (b x : E) :
    affineDiffeomorph L b x = L x + b := rfl

/-- A smooth germ with an invertible actual derivative extends to a global smooth diffeomorphism. -/
theorem exists_global_diffeomorph_of_hasFDerivAt
    (f : E → E) {U : Set E} (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : E ≃L[ℝ] E)
    (hderiv : HasFDerivAt f (L : E →L[ℝ] E) 0) :
    ∃ e : E ≃ₘ[ℝ] E, (e : E → E) =ᶠ[𝓝 (0 : E)] f := by
  let q : E → E := fun x => L.symm (f x - f 0)
  have hq : ContDiffOn ℝ ∞ q U :=
    L.symm.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)
  have hqzero : q 0 = 0 := by simp [q]
  have hqd : HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 := by
    change HasFDerivAt (fun x => L.symm (f x - f 0)) (ContinuousLinearMap.id ℝ E) 0
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_symm_comp_coe] using
      L.symm.hasFDerivAt.comp 0 (hderiv.sub_const (f 0))
  obtain ⟨g, hg, -, hgeq⟩ :=
    hq.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds hzero)
  have hgzero : g 0 = 0 := hgeq.eq_of_nhds.trans hqzero
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 :=
    hqd.congr_of_eventuallyEq hgeq
  obtain ⟨Φ, -, -, -, hΦ⟩ := exists_normalized_germ_diffeotopy g hg hgzero hgd
  refine ⟨Φ.final.trans (affineDiffeomorph L (f 0)), ?_⟩
  filter_upwards [hΦ, hgeq] with x hx hxg
  change L (Φ.final x) + f 0 = f x
  rw [hx, hxg]
  simp [q]

/-- The derivative of an actual smooth local diffeomorphism is a genuine continuous linear equivalence. -/
theorem exists_derivative_equiv (f : OpenPartialHomeomorph E E)
    (hf : ContDiffOn ℝ ∞ f f.source) (hfi : ContDiffOn ℝ ∞ f.symm f.target)
    (hzero : (0 : E) ∈ f.source) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt f (L : E →L[ℝ] E) 0 := by
  have hd : DifferentiableAt ℝ f 0 :=
    ((hf 0 hzero).contDiffAt (f.open_source.mem_nhds hzero)).differentiableAt (by simp)
  have hdi : DifferentiableAt ℝ f.symm (f 0) :=
    ((hfi (f 0) (f.map_source hzero)).contDiffAt
      (f.open_target.mem_nhds (f.map_source hzero))).differentiableAt (by simp)
  have he : (f.symm ∘ f) =ᶠ[𝓝 (0 : E)] id := f.eventually_left_inverse hzero
  have hlin : (fderiv ℝ f.symm (f 0)).comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp 0 hdi hd, he.fderiv_eq, fderiv_id]
  have hinj : Injective (fderiv ℝ f 0) := by
    have hleft : ∀ x : E, fderiv ℝ f.symm (f 0) (fderiv ℝ f 0 x) = x := by
      intro x
      exact congrArg (fun T : E →L[ℝ] E => T x) hlin
    intro x y hxy
    have hh := congrArg (fderiv ℝ f.symm (f 0)) hxy
    simpa only [hleft] using hh
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨L, hd.hasFDerivAt⟩

/-- Every actual smooth local diffeomorphism near zero agrees on a smaller neighborhood
with a global smooth diffeomorphism of the finite-dimensional real normed space. -/
theorem exists_global_diffeomorph_germ (f : OpenPartialHomeomorph E E)
    (hf : ContDiffOn ℝ ∞ f f.source) (hfi : ContDiffOn ℝ ∞ f.symm f.target)
    (hzero : (0 : E) ∈ f.source) :
    ∃ e : E ≃ₘ[ℝ] E, (e : E → E) =ᶠ[𝓝 (0 : E)] f := by
  obtain ⟨L, hL⟩ := exists_derivative_equiv f hf hfi hzero
  exact exists_global_diffeomorph_of_hasFDerivAt f f.open_source hzero hf L hL

end KnotHolonomy.Unknotting.DiagramEquivalence.DiffeomorphismGermExtension





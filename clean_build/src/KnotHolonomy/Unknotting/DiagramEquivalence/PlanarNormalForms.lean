import KnotHolonomy.Unknotting.DiagramEquivalence.CurveImmersion
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.Morse.NormalForm

/-!
# Actual coordinates for local planar moves

These are analytic prerequisites for fixed Reidemeister normal forms. In
particular, an invertible time derivative constructs a genuine local chart;
a chart or the desired Reidemeister equivalence is not a hypothesis.
This file does not yet prove the full Reidemeister completeness theorem.
-/

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlanarNormalForms

/-- Flattening one graph is a genuine ambient diffeomorphism. -/
def graphFlatten (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, p.2 - f p.1)
  invFun p := (p.1, p.2 + f p.1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.sub (hf.comp contDiff_fst))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))).contMDiff

@[simp] theorem graphFlatten_first (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    graphFlatten f hf (x, f x) = (x, 0) := by change (x, f x - f x) = (x, 0); simp

@[simp] theorem graphFlatten_second (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    graphFlatten f hf (x, g x) = (x, g x - f x) := rfl

/-- The graph flattening depends smoothly on time whenever the graph does. -/
theorem graphFlatten_joint_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      (p.2.1, p.2.2 - f (p.1, p.2.1))) := by
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).sub
      (hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))

/-- Evaluation of a linear map on the two coordinate basis vectors. -/
theorem linear_apply_pair (D : (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    D p = p.1 * D (1, 0) + p.2 * D (0, 1) := by
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • (0, (1 : ℝ)) := by
    ext <;> simp
  calc
    D p = D (p.1 • (1, (0 : ℝ)) + p.2 • (0, (1 : ℝ))) := congrArg D hp
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

/-- The derivative of `(t,x) ↦ (h(t,x),x)` is invertible as soon as `h_t ≠ 0`. -/
theorem timeLevel_derivative_bijective (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (ha : D (1, 0) ≠ 0) :
    Bijective (D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  constructor
  · intro p q hpq
    change (D p, p.2) = (D q, q.2) at hpq
    have hfirst : D p = D q := congrArg Prod.fst hpq
    have hsecond : p.2 = q.2 := (Prod.mk.inj hpq).2
    apply Prod.ext
    · rw [linear_apply_pair D p, linear_apply_pair D q, hsecond] at hfirst
      exact (mul_left_inj' ha).mp (by linarith : p.1 * D (1, 0) = q.1 * D (1, 0))
    · exact hsecond
  · intro p
    refine ⟨((p.1 - p.2 * D (0, 1)) / D (1, 0), p.2), ?_⟩
    apply Prod.ext
    · change D ((p.1 - p.2 * D (0, 1)) / D (1, 0), p.2) = p.1
      rw [linear_apply_pair]
      dsimp
      field_simp [ha]
      <;> ring
    · rfl

/-- Actual smooth local coordinates solving for time. Both chart directions are
smooth on their domains, and the forward map has the stated formula everywhere. -/
theorem exists_timeLevel_chart {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (∀ p, e p = (h p, p.2)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let D := fderiv ℝ h (0, 0)
  let A := D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap (timeLevel_derivative_bijective D ht)).toContinuousLinearEquiv
  have hL : HasFDerivAt (fun p : ℝ × ℝ => (h p, p.2))
      (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    change HasFDerivAt (fun p : ℝ × ℝ => (h p, p.2))
      (D.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0)
    exact ((hh.differentiable (by simp) (0, 0)).hasFDerivAt).prodMk hasFDerivAt_snd
  exact exists_smooth_inverse_chart (hh.prodMk contDiff_snd) L hL

/-- The inverse chart gives a genuinely smooth scalar zero-set graph near the
event. The equality is uniform in a two-dimensional neighbourhood. -/
theorem exists_smooth_zero_time_graph {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hzero : h (0, 0) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0) ∧
      (∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), h p = 0 ↔ p.1 = r p.2) := by
  obtain ⟨e, he, he0, hes, het⟩ := exists_timeLevel_chart hh ht
  have heval : e (0, 0) = (0, 0) := by rw [he, hzero]
  have het0 : (0, 0) ∈ e.target := heval ▸ e.map_source he0
  let r : ℝ → ℝ := fun x => (e.symm (0, x)).1
  have heinv : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := congrArg e.symm heval.symm
         _ = (0, 0) := e.left_inv he0
  have hr0 : r 0 = 0 := by simp [r, heinv]
  have hr : ContDiffAt ℝ ∞ r 0 :=
    contDiffAt_fst.comp 0 (((het (0, 0) het0).contDiffAt
      (e.open_target.mem_nhds het0)).comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), (0, x) ∈ e.target :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (e.open_target.mem_nhds het0)
  have hgraph : ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0 := by
    filter_upwards [hmem] with x hx
    have hi := e.right_inv hx
    rw [he] at hi
    have hs : (e.symm (0, x)).2 = x := congrArg Prod.snd hi
    have hf : h (e.symm (0, x)) = 0 := congrArg Prod.fst hi
    have hp : e.symm (0, x) = (r x, x) := Prod.ext rfl hs
    rw [hp] at hf
    exact hf
  refine ⟨r, hr0, hr, hgraph, ?_⟩
  have hp : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ e.source := e.open_source.mem_nhds he0
  have hg : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), h (r p.2, p.2) = 0 :=
    (continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, 0)).eventually hgraph
  filter_upwards [hp, hg] with p hp hg
  constructor
  · intro hz
    have hi := e.left_inv hp
    rw [he, hz] at hi
    exact (congrArg Prod.fst hi).symm
  · intro hz
    change h (p.1, p.2) = 0
    rw [hz]
    exact hg

/-- The vanishing spatial derivative makes the implicit crossing-time graph
critical. This is derived by differentiating its actual defining identity. -/
theorem zero_time_graph_deriv_zero {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hr : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0)
    (hgraph : ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0) : deriv r 0 = 0 := by
  have hd := ((hh.differentiable (by simp) (r 0, 0)).hasFDerivAt).comp_hasDerivAt (f := fun x : ℝ => (r x, x)) 0
    ((hr.differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)))
  have hz : HasDerivAt (fun x => h (r x, x)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hgraph
  have heq := hd.unique hz
  rw [hr0, linear_apply_pair _ (deriv r 0, 1)] at heq
  simp only [hx, mul_zero, add_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_right ht

/-- A bilinear form on a one-dimensional real space is its coefficient times
ordinary multiplication; this identity uses the actual continuous linear maps. -/
theorem scalar_bilinear_apply (H : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (x y : ℝ) :
    H x y = x * y * H 1 1 := by
  have h1 : H x = x • H 1 := by simpa using H.map_smul x (1 : ℝ)
  have h2 : H 1 y = y * H 1 1 := by simpa using (H 1).map_smul y (1 : ℝ)
  rw [h1]
  change x * H 1 y = x * y * H 1 1
  rw [h2]
  ring

/-- Ordinary one-dimensional Morse normal form, constructed from the actual
nonzero second derivative. No coordinate change is supplied as a hypothesis. -/
theorem exists_scalar_morse_chart {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr0 : r 0 = 0) (hcritical : fderiv ℝ r 0 = 0)
    (hsecond : fderiv ℝ (fderiv ℝ r) 0 1 1 ≠ 0) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph ℝ ℝ), c ≠ 0 ∧
      0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, r x = c * (e x) ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ r) 0
  have hinj : Injective H := by
    intro x y hxy
    have he := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hxy
    rw [scalar_bilinear_apply H x 1, scalar_bilinear_apply H y 1] at he
    simpa only [mul_one] using (mul_right_cancel₀ hsecond he)
  have hm : TauCeti.IsNondegenerateCriticalPoint r 0 :=
    ⟨hr.contDiffAt.of_le (by norm_num), hcritical,
      ContinuousLinearMap.isInvertible_of_injective hinj⟩
  obtain ⟨e, he0, heval, hes, hei, heq⟩ := hm.exists_morse_chart hr
  refine ⟨(2 : ℝ)⁻¹ * H 1 1, e, mul_ne_zero (by norm_num) hsecond,
    he0, heval, hes, hei, ?_⟩
  intro x hx
  rw [heq x hx, hr0, zero_add, scalar_bilinear_apply]
  ring

/-- A nonzero vertical scaling is a genuine smooth plane diffeomorphism. -/
def verticalScale (c : ℝ) (hc : c ≠ 0) : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, p.2 / c)
  invFun p := (p.1, p.2 * c)
  left_inv p := by ext <;> simp [hc]
  right_inv p := by ext <;> simp [hc]
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.div_const c)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)).contMDiff

/-- The genuine plane chart induced by a source chart and a nonzero vertical scale. -/
def foldPlaneChart (e : OpenPartialHomeomorph ℝ ℝ) (c : ℝ) (hc : c ≠ 0) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (e.prod (OpenPartialHomeomorph.refl ℝ)).trans
    (verticalScale c hc).toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem foldPlaneChart_apply (e : OpenPartialHomeomorph ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) (p : ℝ × ℝ) :
    foldPlaneChart e c hc p = (e p.1, p.2 / c) := rfl

@[simp] theorem foldPlaneChart_source (e : OpenPartialHomeomorph ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    (foldPlaneChart e c hc).source = e.source ×ˢ (univ : Set ℝ) := by
  ext p
  simp [foldPlaneChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.prod_source]

@[simp] theorem foldPlaneChart_target (e : OpenPartialHomeomorph ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    (foldPlaneChart e c hc).target = e.target ×ˢ (univ : Set ℝ) := by
  ext p
  simp [foldPlaneChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.prod_target, verticalScale]
  rfl

/-- The coordinate maps of `foldPlaneChart` are smooth on their full domains. -/
theorem foldPlaneChart_smooth (e : OpenPartialHomeomorph ℝ ℝ)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (c : ℝ) (hc : c ≠ 0) :
    ContDiffOn ℝ ∞ (foldPlaneChart e c hc) (foldPlaneChart e c hc).source ∧
    ContDiffOn ℝ ∞ (foldPlaneChart e c hc).symm (foldPlaneChart e c hc).target := by
  constructor
  · rw [foldPlaneChart_source]
    exact he.prodMap (contDiff_id.div_const c).contDiffOn
  · rw [foldPlaneChart_target]
    exact hei.prodMap (contDiff_id.mul contDiff_const).contDiffOn

/-- A genuine local fold normal form for the family with branches `y = 0` and
`y = r(x) - t`. Both coordinate changes are constructed from derivatives.
The normal time is `t / c`, allowing reversal when the Hessian is negative. -/
theorem exists_fold_graph_normal_form {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hr0 : r 0 = 0) (hcritical : fderiv ℝ r 0 = 0)
    (hsecond : fderiv ℝ (fderiv ℝ r) 0 1 1 ≠ 0) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph ℝ ℝ)
      (P : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      c ≠ 0 ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      P.source = e.source ×ˢ (univ : Set ℝ) ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      (∀ x, P (x, 0) = (e x, 0)) ∧
      (∀ x ∈ e.source, ∀ t : ℝ,
        P (x, r x - t) = (e x, (e x) ^ 2 - t / c)) := by
  obtain ⟨c, e, hc, he0, hev, hes, hei, heq⟩ :=
    exists_scalar_morse_chart hr hr0 hcritical hsecond
  refine ⟨c, e, foldPlaneChart e c hc, hc, he0, hev, hes, hei,
    foldPlaneChart_source e c hc, (foldPlaneChart_smooth e hes hei c hc).1,
    (foldPlaneChart_smooth e hes hei c hc).2, ?_, ?_⟩
  · intro x
    simp only [foldPlaneChart_apply, zero_div]
  · intro x hx t
    rw [foldPlaneChart_apply, heq x hx]
    congr 1
    field_simp
    <;> ring

/-- Hadamard's averaged derivative is jointly smooth in both segment endpoints.
This supplies the parameter dependence absent from the fixed-basepoint API. -/
theorem contDiff_hadamardFactor_joint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E × E => hadamardFactor f p.1 p.2) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hs := contDiff_integral_Icc_of_contDiff (⊤ : ℕ∞)
    (fun (p : E × E) (s : ℝ) => fderiv ℝ f (p.1 + s • (p.2 - p.1)))
    (by fun_prop)
  convert hs using 1
  funext p
  exact congrFun (hadamardFactor_eq_integral_Icc f p.1) p.2

/-- The actual averaged time derivative between a candidate zero-time graph
and the point `(t,x)`. -/
def timeHadamardFactor (h : ℝ × ℝ → ℝ) (r : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  hadamardFactor h (r p.2, p.2) p (1, 0)

/-- This time-division coefficient is jointly smooth, including the zero set. -/
theorem timeHadamardFactor_smooth {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (timeHadamardFactor h r) := by
  exact ((contDiff_hadamardFactor_joint hh).comp
    (((hr.comp contDiff_snd).prodMk contDiff_snd).prodMk contDiff_id)).clm_apply contDiff_const

/-- At the origin the factor is exactly the original time derivative. -/
theorem timeHadamardFactor_origin {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hr0 : r 0 = 0) :
    timeHadamardFactor h r (0, 0) = fderiv ℝ h (0, 0) (1, 0) := by
  simp [timeHadamardFactor, hr0]

/-- Exact time division, derived from the first-order Taylor integral identity. -/
theorem timeHadamardFactor_identity {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (r : ℝ → ℝ) (p : ℝ × ℝ) :
    h p - h (r p.2, p.2) = timeHadamardFactor h r p * (p.1 - r p.2) := by
  have h := (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)).sub_eq_hadamardFactor_apply
    h (r p.2, p.2) p
  have hp : p - (r p.2, p.2) = (p.1 - r p.2) • (1, (0 : ℝ)) := by
    ext <;> simp
  rw [hp, map_smul] at h
  simpa [timeHadamardFactor, mul_comm] using h

/-- A nonzero time derivative yields a smooth nonvanishing unit and an exact
local factorization through the actual zero-time graph. -/
theorem exists_smooth_time_unit {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ r) (hr0 : r 0 = 0)
    (hgraph : ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0) :
    ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧
      u (0, 0) = fderiv ℝ h (0, 0) (1, 0) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), u p ≠ 0 ∧
        h p = u p * (p.1 - r p.2) := by
  let u := timeHadamardFactor h r
  have hu : ContDiff ℝ ∞ u := timeHadamardFactor_smooth hh hr
  have hu0 : u (0, 0) = fderiv ℝ h (0, 0) (1, 0) := timeHadamardFactor_origin hr0
  refine ⟨u, hu, hu0, ?_⟩
  have hne : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), u p ≠ 0 :=
    hu.continuous.continuousAt.eventually_ne (hu0 ▸ ht)
  have hg : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), h (r p.2, p.2) = 0 :=
    (continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, 0)).eventually hgraph
  filter_upwards [hne, hg] with p hne hg
  refine ⟨hne, ?_⟩
  simpa only [hg, sub_zero] using timeHadamardFactor_identity hh r p

/-- The Hessian coefficient of a scalar function is its ordinary second derivative. -/
theorem scalar_hessian_eq_second_deriv {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    fderiv ℝ (fderiv ℝ r) 0 1 1 = deriv (deriv r) 0 := by
  have hd := ((hr.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) 0).hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  change HasDerivAt (deriv r)
    (fderiv ℝ (fderiv ℝ r) 0 1 1 + fderiv ℝ r 0 0) 0 at hd
  simpa using hd.deriv.symm

/-- Differentiating the actual zero-set equation twice gives the fold Hessian
identity. In particular a nonzero spatial Hessian forces the implicit time graph
to have nonzero second derivative. -/
theorem zero_time_graph_second_deriv {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ r) (hr0 : r 0 = 0)
    (hgraph : ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0) :
    fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1) (0, 1) +
      deriv (deriv r) 0 * fderiv ℝ h (0, 0) (1, 0) = 0 := by
  have hrz := zero_time_graph_deriv_zero hh hr.contDiffAt hr0 hgraph ht hx
  let C : ℝ → ℝ × ℝ := fun x => (r x, x)
  let V : ℝ → ℝ × ℝ := fun x => (deriv r x, 1)
  have hc0 : C 0 = (0, 0) := by simp [C, hr0]
  have hv0 : V 0 = (0, 1) := by simp [V, hrz]
  have hdC : HasDerivAt C (0, 1) 0 := by
    simpa [C, hrz] using ((hr.differentiable (by simp) 0).hasDerivAt.prodMk
      (hasDerivAt_id (0 : ℝ)))
  have hdr : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have hdV : HasDerivAt V (deriv (deriv r) 0, 0) 0 :=
    (hdr.differentiable (by simp) 0).hasDerivAt.prodMk (hasDerivAt_const 0 1)
  have hdDh : HasDerivAt (fun x => fderiv ℝ h (C x))
      (fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1)) 0 := by
    have hD := ((hh.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) (C 0)).hasFDerivAt.comp_hasDerivAt (f := C) 0 hdC
    simpa only [hc0] using! hD
  have hdG := hdDh.clm_apply hdV
  have hGeq : (fun x => fderiv ℝ h (C x) (V x)) = deriv (fun x => h (C x)) := by
    funext x
    exact (((hh.differentiable (by simp) (C x)).hasFDerivAt).comp_hasDerivAt
      (f := C) x ((hr.differentiable (by simp) x).hasDerivAt.prodMk
        (hasDerivAt_id x))).deriv.symm
  have hGzero : (fun x => fderiv ℝ h (C x) (V x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    rw [hGeq]
    have hfg : (fun x => h (C x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := hgraph
    filter_upwards [hfg.deriv] with x hx
    simpa using hx
  have hz := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hGzero
  have he := hdG.unique hz
  rw [hc0, hv0, linear_apply_pair _ (deriv (deriv r) 0, 0)] at he
  simpa using he

/-- The original generic tangency jet makes its smooth zero-time graph a
nondegenerate Morse critical point; nondegeneracy is a conclusion. -/
theorem zero_time_graph_is_morse {h : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hr : ContDiff ℝ ∞ r) (hr0 : r 0 = 0)
    (hgraph : ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0)
    (hxx : fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1) (0, 1) ≠ 0) :
    fderiv ℝ r 0 = 0 ∧ fderiv ℝ (fderiv ℝ r) 0 1 1 ≠ 0 := by
  constructor
  · have hz := zero_time_graph_deriv_zero hh hr.contDiffAt hr0 hgraph ht hx
    ext x
    simp [fderiv_eq_deriv_mul, hz]
  · rw [scalar_hessian_eq_second_deriv hr]
    intro hz
    have he := zero_time_graph_second_deriv hh hr hr0 hgraph ht hx
    rw [hz, zero_mul, add_zero] at he
    exact hxx he

/-- A smooth real function on an open neighbourhood has a globally smooth
representative agreeing on a smaller neighbourhood, constructed with a bump. -/
theorem exists_global_smooth_germ {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs0 : (0 : ℝ) ∈ s) (hf : ContDiffOn ℝ ∞ f s) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (0 : ℝ)] f := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hs0)
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := ε / 4, rOut := ε / 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hbsub : tsupport b ⊆ s := by
    rw [b.tsupport_eq]
    intro x hx
    apply hball
    apply Metric.mem_ball.mpr
    have hx' := Metric.mem_closedBall.mp hx
    exact lt_of_le_of_lt hx' (by change ε / 2 < ε; linarith)
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · exact b.contDiffAt.mul ((hf x hx).contDiffAt (hs.mem_nhds hx))
    · have hx' : x ∉ tsupport b := fun h => hx (hbsub h)
      have hbzero : b =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx'
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hbzero] with y hy
      simp [hy]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp only [hx, Pi.one_apply, one_mul]

/-- A globally smooth representative of the implicit zero-time graph is
constructed from the inverse chart and a cutoff; its smoothness is not assumed. -/
theorem exists_global_smooth_zero_time_graph {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hzero : h (0, 0) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ ContDiff ℝ ∞ r ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), h (r x, x) = 0 := by
  obtain ⟨e, he, he0, hes, het⟩ := exists_timeLevel_chart hh ht
  have heval : e (0, 0) = (0, 0) := by rw [he, hzero]
  have het0 : (0, 0) ∈ e.target := heval ▸ e.map_source he0
  let r₀ : ℝ → ℝ := fun x => (e.symm (0, x)).1
  let V : Set ℝ := {x | (0, x) ∈ e.target}
  have hV : IsOpen V := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hV0 : (0 : ℝ) ∈ V := het0
  have hr₀ : ContDiffOn ℝ ∞ r₀ V := by
    intro x hx
    exact (contDiffAt_fst.comp x
      (((het (0, x) hx).contDiffAt (e.open_target.mem_nhds hx)).comp x
        (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
  obtain ⟨r, hrs, hreq⟩ := exists_global_smooth_germ hV hV0 hr₀
  have heinv : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := congrArg e.symm heval.symm
         _ = (0, 0) := e.left_inv he0
  have hr0 : r 0 = 0 := by
    calc r 0 = r₀ 0 := hreq.self_of_nhds
         _ = 0 := congrArg Prod.fst heinv
  refine ⟨r, hr0, hrs, ?_⟩
  filter_upwards [hV.mem_nhds hV0, hreq] with x hx hxr
  have hi := e.right_inv hx
  rw [he] at hi
  have hs : (e.symm (0, x)).2 = x := congrArg Prod.snd hi
  have hf : h (e.symm (0, x)) = 0 := congrArg Prod.fst hi
  have hp : e.symm (0, x) = (r₀ x, x) := Prod.ext rfl hs
  rw [hp] at hf
  simpa only [hxr] using hf

/-- Actual ordinary-fold preparation from the generic tangency derivatives.
The nonvanishing unit, source chart and quadratic coefficient are all produced
by the proof. This is local analytic preparation, prior to support/gluing. -/
theorem exists_tangency_preparation {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hzero : h (0, 0) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0)
    (hxx : fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1) (0, 1) ≠ 0) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph ℝ ℝ) (u : ℝ × ℝ → ℝ),
      c ≠ 0 ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiff ℝ ∞ u ∧ u (0, 0) = fderiv ℝ h (0, 0) (1, 0) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p.2 ∈ e.source ∧ u p ≠ 0 ∧
        h p = u p * (p.1 - c * (e p.2) ^ 2) := by
  obtain ⟨r, hr0, hr, hgraph⟩ := exists_global_smooth_zero_time_graph hh hzero ht
  obtain ⟨hrcritical, hrsecond⟩ := zero_time_graph_is_morse hh hr hr0 hgraph ht hx hxx
  obtain ⟨c, e, hc, he0, hev, hes, hei, heq⟩ :=
    exists_scalar_morse_chart hr hr0 hrcritical hrsecond
  obtain ⟨u, hus, hu0, hufactor⟩ := exists_smooth_time_unit hh hr hr0 hgraph ht
  refine ⟨c, e, u, hc, he0, hev, hes, hei, hus, hu0, ?_⟩
  have hemem : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p.2 ∈ e.source :=
    (continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × ℝ => p.2) (0, 0)).preimage_mem_nhds
      (e.open_source.mem_nhds he0)
  filter_upwards [hemem, hufactor] with p hp hu
  exact ⟨hp, hu.1, by simpa only [heq p.2 hp] using hu.2⟩

/-- Division by a smooth nonzero vertical unit is an actual partial plane
homeomorphism on the open set where the unit does not vanish. -/
def unitVerticalChart (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun p := (p.1, p.2 / v p.1)
  invFun p := (p.1, p.2 * v p.1)
  source := {p | v p.1 ≠ 0}
  target := {p | v p.1 ≠ 0}
  map_source' := by intro p hp; exact hp
  map_target' := by intro p hp; exact hp
  left_inv' := by intro p hp; change v p.1 ≠ 0 at hp; ext <;> simp [hp]
  right_inv' := by intro p hp; change v p.1 ≠ 0 at hp; ext <;> simp [hp]
  open_source := isOpen_ne.preimage (hv.continuous.comp continuous_fst)
  open_target := isOpen_ne.preimage (hv.continuous.comp continuous_fst)
  continuousOn_toFun := continuousOn_fst.prodMk
    (continuousOn_snd.div (hv.continuous.comp continuous_fst).continuousOn (fun _ hp => hp))
  continuousOn_invFun := (continuous_fst.prodMk
    (continuous_snd.mul (hv.continuous.comp continuous_fst))).continuousOn

/-- Both maps of the variable-unit chart are smooth on their domains. -/
theorem unitVerticalChart_smooth (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :
    ContDiffOn ℝ ∞ (unitVerticalChart v hv) (unitVerticalChart v hv).source ∧
    ContDiffOn ℝ ∞ (unitVerticalChart v hv).symm (unitVerticalChart v hv).target := by
  constructor
  · exact contDiffOn_fst.prodMk (contDiffOn_snd.div
      (hv.comp contDiff_fst).contDiffOn (fun _ hp => hp))
  · exact (contDiff_fst.prodMk (contDiff_snd.mul (hv.comp contDiff_fst))).contDiffOn

/-- The actual plane chart for a prepared tangency at time `t`. -/
def tangencyPlane (e : OpenPartialHomeomorph ℝ ℝ) (c : ℝ) (hc : c ≠ 0)
    (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (unitVerticalChart (fun x => u (t, x)) (hu.comp (contDiff_const.prodMk contDiff_id))).trans
    (foldPlaneChart e (-c) (neg_ne_zero.mpr hc))

@[simp] theorem tangencyPlane_apply (e : OpenPartialHomeomorph ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (p : ℝ × ℝ) :
    tangencyPlane e c hc u hu t p = (e p.1, (p.2 / u (t, p.1)) / (-c)) := rfl

@[simp] theorem tangencyPlane_mem_source (e : OpenPartialHomeomorph ℝ ℝ)
    (c : ℝ) (hc : c ≠ 0) (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (p : ℝ × ℝ) :
    p ∈ (tangencyPlane e c hc u hu t).source ↔ u (t, p.1) ≠ 0 ∧ p.1 ∈ e.source := by
  simp [tangencyPlane, unitVerticalChart]

/-- Each member of the constructed plane-chart family is a genuine local
diffeomorphism, rather than just a coordinate formula. -/
theorem tangencyPlane_smooth (e : OpenPartialHomeomorph ℝ ℝ)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (c : ℝ) (hc : c ≠ 0) (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    ContDiffOn ℝ ∞ (tangencyPlane e c hc u hu t) (tangencyPlane e c hc u hu t).source ∧
    ContDiffOn ℝ ∞ (tangencyPlane e c hc u hu t).symm (tangencyPlane e c hc u hu t).target := by
  have hA := unitVerticalChart_smooth (fun x => u (t, x))
    (hu.comp (contDiff_const.prodMk contDiff_id))
  have hB := foldPlaneChart_smooth e he hei (-c) (neg_ne_zero.mpr hc)
  constructor
  · exact hB.1.comp (hA.1.mono inter_subset_left) inter_subset_right
  · exact hA.2.comp (hB.2.mono inter_subset_left) inter_subset_right

/-- The forward plane coordinates depend smoothly on movie time as well as
position wherever the chart is defined. -/
theorem tangencyPlane_joint_smooth (e : OpenPartialHomeomorph ℝ ℝ)
    (he : ContDiffOn ℝ ∞ e e.source) (c : ℝ) (hc : c ≠ 0)
    (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (t : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ (tangencyPlane e c hc u hu t).source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => tangencyPlane e c hc u hu q.1 q.2) (t, p) := by
  obtain ⟨hpunit, hpe⟩ := (tangencyPlane_mem_source e c hc u hu t p).mp hp
  have heAt := (he p.1 hpe).contDiffAt (e.open_source.mem_nhds hpe)
  change ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) =>
    (e q.2.1, (q.2.2 / u (q.1, q.2.1)) / (-c))) (t, p)
  exact (heAt.comp (t, p) (contDiffAt_fst.comp (t, p) contDiffAt_snd)).prodMk
    (((contDiffAt_snd.comp (t, p) contDiffAt_snd).div
      (hu.contDiffAt.comp (t, p) (contDiffAt_fst.prodMk
        (contDiffAt_fst.comp (t, p) contDiffAt_snd))) hpunit).div_const (-c))

/-- An ordinary scalar tangency is converted to the exact classical RII
polynomials by actual time-dependent plane and source local diffeomorphisms.
No normal form, coordinate chart, or planar equivalence is an input. -/
theorem exists_tangency_normal_form_with_plane_guard {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hzero : h (0, 0) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0)
    (hxx : fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1) (0, 1) ≠ 0) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph ℝ ℝ)
      (P : ℝ → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      c ≠ 0 ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ t, ContDiffOn ℝ ∞ (P t) (P t).source ∧
        ContDiffOn ℝ ∞ (P t).symm (P t).target) ∧
      (∀ t p, p ∈ (P t).source →
        ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (t, p)) ∧
      (∀ᶠ q in 𝓝 ((0, 0) : ℝ × (ℝ × ℝ)), q.2 ∈ (P q.1).source) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        (p.2, 0) ∈ (P p.1).source ∧ (p.2, h p) ∈ (P p.1).source ∧
        P p.1 (p.2, 0) = (e p.2, 0) ∧
        P p.1 (p.2, h p) = (e p.2, (e p.2) ^ 2 - p.1 / c) := by
  obtain ⟨c, e, u, hc, he0, hev, hes, hei, hu, hu0, hprep⟩ :=
    exists_tangency_preparation hh hzero ht hx hxx
  have hplaneGuard : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × (ℝ × ℝ)),
      q.2 ∈ (tangencyPlane e c hc u hu q.1).source := by
    have htend : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q.1,q.2.1))
        (𝓝 ((0,0) : ℝ × (ℝ × ℝ))) (𝓝 ((0,0) : ℝ × ℝ)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (0,0)
    filter_upwards [htend.eventually hprep] with q hq
    exact (tangencyPlane_mem_source e c hc u hu q.1 q.2).mpr ⟨hq.2.1,hq.1⟩
  refine ⟨c, e, tangencyPlane e c hc u hu, hc, he0, hev, hes, hei,
    tangencyPlane_smooth e hes hei c hc u hu,
    tangencyPlane_joint_smooth e hes c hc u hu, hplaneGuard, ?_⟩
  filter_upwards [hprep] with p hp
  have hm0 : (p.2, (0 : ℝ)) ∈ (tangencyPlane e c hc u hu p.1).source :=
    (tangencyPlane_mem_source e c hc u hu p.1 _).mpr ⟨hp.2.1, hp.1⟩
  have hmh : (p.2, h p) ∈ (tangencyPlane e c hc u hu p.1).source :=
    (tangencyPlane_mem_source e c hc u hu p.1 _).mpr ⟨hp.2.1, hp.1⟩
  refine ⟨hm0, hmh, by simp only [tangencyPlane_apply, zero_div], ?_⟩
  rw [tangencyPlane_apply, hp.2.2]
  apply Prod.ext
  · rfl
  dsimp
  field_simp [hc, hp.2.1]
  <;> ring

/-! The original interface is retained exactly for existing callers. -/
theorem exists_tangency_normal_form {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hzero : h (0, 0) = 0)
    (ht : fderiv ℝ h (0, 0) (1, 0) ≠ 0)
    (hx : fderiv ℝ h (0, 0) (0, 1) = 0)
    (hxx : fderiv ℝ (fderiv ℝ h) (0, 0) (0, 1) (0, 1) ≠ 0) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph ℝ ℝ)
      (P : ℝ → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      c ≠ 0 ∧ 0 ∈ e.source ∧ e 0 = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ t, ContDiffOn ℝ ∞ (P t) (P t).source ∧
        ContDiffOn ℝ ∞ (P t).symm (P t).target) ∧
      (∀ t p, p ∈ (P t).source →
        ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (t, p)) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        (p.2, 0) ∈ (P p.1).source ∧ (p.2, h p) ∈ (P p.1).source ∧
        P p.1 (p.2, 0) = (e p.2, 0) ∧
        P p.1 (p.2, h p) = (e p.2, (e p.2) ^ 2 - p.1 / c) := by
  obtain ⟨c,e,P,hc,he0,hev,hes,hei,hPs,hPjoint,_,hnormal⟩ :=
    exists_tangency_normal_form_with_plane_guard hh hzero ht hx hxx
  exact ⟨c,e,P,hc,he0,hev,hes,hei,hPs,hPjoint,hnormal⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.PlanarNormalForms











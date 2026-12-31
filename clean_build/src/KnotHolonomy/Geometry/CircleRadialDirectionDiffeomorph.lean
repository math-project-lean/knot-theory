import KnotHolonomy.Unknotting.CircleRegularity
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Actual normalized radial directions of native smooth Circle curves

The input determinant is computed from the literal angular derivative of f.
The unique positive-real-ray hypothesis is an atomic coordinate condition.
No degree, star-shapedness, desired bijectivity, or inverse smoothness is an
input to the intended radial direction theorem.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Geometry.CircleRadialDirectionDiffeomorph
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The actual planar determinant of the position and its actual angular velocity. -/
def angularDet (f : Circle → ℂ) (θ : ℝ) : ℝ :=
  (f (Circle.exp θ)).re * (deriv (fun t => f (Circle.exp t)) θ).im -
    (f (Circle.exp θ)).im * (deriv (fun t => f (Circle.exp t)) θ).re

/-- The literal radial direction as an actual native unit-circle point. -/
def direction (f : Circle → ℂ) (hnonzero : ∀ z, f z ≠ 0) (z : Circle) : Circle :=
  ⟨‖f z‖⁻¹ • f z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnonzero z))⟩

@[simp] theorem direction_coe (f : Circle → ℂ) (hnonzero : ∀ z, f z ≠ 0) (z : Circle) :
    (direction f hnonzero z : ℂ) = f z / (‖f z‖ : ℂ) := by
  simp [direction, Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- The actual radius function on the original native source is smooth. -/
theorem sourceRadius_contMDiff (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => ‖f z‖) := by
  intro z
  exact (contDiffAt_norm ℝ (hnonzero z)).contMDiffAt.comp z hf.contMDiffAt

/-- Native C∞ regularity of the actual normalization is proved from f≠0. -/
theorem direction_contMDiff (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (direction f hnonzero) := by
  have hn := sourceRadius_contMDiff f hf hnonzero
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z => ‖f z‖⁻¹ • f z) := by
    exact (hn.inv₀ (fun z => norm_ne_zero_iff.mpr (hnonzero z))).smul hf
  exact hc.codRestrict_sphere (fun z => (direction f hnonzero z).property)

/-- The distinguished direction fiber is exactly the literal positive real ray. -/
theorem direction_eq_one_iff (f : Circle → ℂ) (hnonzero : ∀ z, f z ≠ 0) (z : Circle) :
    direction f hnonzero z = 1 ↔ (f z).im = 0 ∧ 0 < (f z).re := by
  have hn : (‖f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnonzero z)
  have hp := norm_pos_iff.mpr (hnonzero z)
  constructor
  · intro h
    have hh : f z = (‖f z‖ : ℂ) := by
      have hc := congrArg (fun w : Circle => (w : ℂ)) h
      rw [direction_coe, Circle.coe_one] at hc
      simpa only [one_mul] using (div_eq_iff hn).mp hc
    rw [hh]
    simp only [Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨trivial, hp⟩
  · rintro ⟨hi, hr⟩
    have hh : f z = ((f z).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    apply Subtype.ext
    rw [direction_coe]
    change f z / (‖f z‖ : ℂ) = 1
    rw [hh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact div_self (by exact_mod_cast hr.ne')

/-- An actual singleton fiber of a Circle covering propagates to every fiber
by literal path monodromy; no degree or global bijection certificate is used. -/
theorem covering_bijective_of_unique_one_fiber (p : Circle → Circle)
    (hcover : IsCoveringMap p) (hUnique : ∃! z, p z = 1) : Bijective p := by
  classical
  obtain ⟨z₀, hz₀, huniq⟩ := hUnique
  have hone : ∀ a b : p ⁻¹' {(1 : Circle)}, a = b := by
    intro a b
    apply Subtype.ext
    exact (huniq a (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using a.property)).trans (huniq b (by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using b.property)).symm
  constructor
  · intro a b hab
    let γ : Path.Homotopic.Quotient (p a) (1 : Circle) := .mk (Circle.path (p a) 1)
    have hinj := (hcover.monodromy_bijective γ).1
    have hsame := hone (hcover.monodromy γ ⟨a, rfl⟩)
      (hcover.monodromy γ ⟨b, by change p b = p a; exact hab.symm⟩)
    exact congrArg Subtype.val (hinj hsame)
  · intro y
    let γ : Path.Homotopic.Quotient (1 : Circle) y := .mk (Circle.path 1 y)
    let w := hcover.monodromy γ ⟨z₀, by change p z₀ = 1; exact hz₀⟩
    exact ⟨w, by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using w.property⟩

/-- The ordinary angular velocity of the actual normalized direction is
nonzero, derived by differentiating normalization and the literal determinant. -/
theorem direction_coe_angular_deriv_ne_zero (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0) (θ : ℝ) :
    deriv (fun t => (direction f hnonzero (Circle.exp t) : ℂ)) θ ≠ 0 := by
  let g : ℝ → ℂ := fun t => f (Circle.exp t)
  let a : ℝ → ℝ := fun t => ‖g t‖⁻¹
  have hgs : ContDiff ℝ ∞ g := (hf.comp contMDiff_circleExp).contDiff
  have has : ContDiffAt ℝ ∞ a θ :=
    ((contDiffAt_norm ℝ (hnonzero (Circle.exp θ))).comp θ hgs.contDiffAt).inv
      (norm_ne_zero_iff.mpr (hnonzero (Circle.exp θ)))
  let v : ℂ := deriv a θ • g θ + a θ • deriv g θ
  have hv : HasDerivAt (fun t => (direction f hnonzero (Circle.exp t) : ℂ)) v θ := by
    rw [show (fun t => (direction f hnonzero (Circle.exp t) : ℂ)) = (a • g) from rfl]
    exact ((has.differentiableAt (by simp)).hasDerivAt.smul
      (hgs.differentiable (by simp) θ).hasDerivAt).congr_deriv (by dsimp [v]; exact add_comm _ _)
  rw [hv.deriv]
  intro hz
  have he : (g θ).re * v.im - (g θ).im * v.re = a θ * angularDet f θ := by
    simp [v, angularDet, g, Complex.real_smul]
    ring
  have hn : a θ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hnonzero (Circle.exp θ)))
  apply mul_ne_zero hn (hdet θ)
  rw [hz] at he
  simpa using he.symm

/-- The actual native Circle differential is injective, obtained from its
ordinary nonzero normalized angular velocity and the native chain rule. -/
theorem direction_mfderiv_injective (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 1) (direction f hnonzero) z) := by
  have hd := direction_contMDiff f hf hnonzero
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z => (direction f hnonzero z : ℂ)) :=
    contMDiff_coe_sphere.comp hd
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have ha := (hc.comp contMDiff_circleExp).contDiff.differentiable (by simp) θ
  have hi := KnotHolonomy.Unknotting.circle_mfderiv_injective_of_hasDerivAt_comp
    (hc.mdifferentiable (by simp) _) ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) _)
    ha.hasDerivAt (direction_coe_angular_deriv_ne_zero f hf hnonzero hdet θ)
  intro u v huv
  apply hi
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ))
      (direction f hnonzero (Circle.exp θ)) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ))).mdifferentiable (by simp) _
  change (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun w : Circle => (w : ℂ)) ∘ direction f hnonzero)
      (Circle.exp θ)) u = (mfderiv (𝓡 1) 𝓘(ℝ, ℂ)
      ((fun w : Circle => (w : ℂ)) ∘ direction f hnonzero) (Circle.exp θ)) v
  rw [mfderiv_comp (Circle.exp θ) hcoe (hd.mdifferentiable (by simp) _)]
  exact congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ))
    (direction f hnonzero (Circle.exp θ))) huv
/-- A genuine native Circle inverse germ, constructed in its actual preferred
charts from the real inverse function theorem and an actual injective differential. -/
theorem circle_inverse_germ (φ : Circle → Circle)
    (hφ : ContMDiff (𝓡 1) (𝓡 1) ∞ φ)
    (hregular : ∀ x, Injective (mfderiv (𝓡 1) (𝓡 1) φ x)) (x : Circle) :
    ∃ e : OpenPartialHomeomorph Circle Circle, x ∈ e.source ∧ EqOn φ e e.source ∧
      ContMDiffAt (𝓡 1) (𝓡 1) ∞ e.symm (φ x) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let A := chartAt E x
  let B := chartAt E (φ x)
  let a : E := A x
  let g : E → E := B ∘ φ ∘ A.symm
  have hmd := hφ.mdifferentiable (by simp) x
  have hgc : ContDiffAt ℝ ∞ g a := by
    simpa [g, a, A, B, E, mfld_simps] using
      (contMDiffAt_iff.mp (hφ x)).2.contDiffAt (by simp)
  have hD : Injective (fderiv ℝ g a) := by
    intro u v huv
    apply (tangentSpaceCastModel (𝓡 1) x).symm.injective
    apply hregular x
    unfold mfderiv
    simp only [hmd, ite_true]
    change (fderivWithin ℝ (writtenInExtChartAt (𝓡 1) (𝓡 1) x φ)
      (Set.range (𝓡 1)) (extChartAt (𝓡 1) x x)) u =
      (fderivWithin ℝ (writtenInExtChartAt (𝓡 1) (𝓡 1) x φ)
      (Set.range (𝓡 1)) (extChartAt (𝓡 1) x x)) v
    simpa [g, a, A, B, E, mfld_simps] using huv
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ g a)
    (LinearMap.ker_eq_bot.mpr hD)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hD))
  have hG : HasFDerivAt g (L : E →L[ℝ] E) a := by
    simpa only [L, ContinuousLinearEquiv.coe_ofBijective] using
      (hgc.differentiableAt (by simp)).hasFDerivAt
  let G := hgc.toOpenPartialHomeomorph g hG (by simp)
  let U : Set Circle := φ ⁻¹' B.source
  have hU : IsOpen U := B.open_source.preimage hφ.continuous
  let A' := A.restrOpen U hU
  let e := A'.trans (G.trans B.symm)
  have hxA : x ∈ A.source := mem_chart_source E x
  have hxB : φ x ∈ B.source := mem_chart_source E (φ x)
  have haG : a ∈ G.source := hgc.mem_toOpenPartialHomeomorph_source hG (by simp)
  have hga : g a = B (φ x) := by
    change B (φ (A.symm (A x))) = B (φ x)
    rw [A.left_inv hxA]
  have hEa : x ∈ e.source := by
    change x ∈ A'.source ∧ A' x ∈ (G.trans B.symm).source
    constructor
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hxA, hxB⟩
    · refine ⟨haG, ?_⟩
      change g a ∈ B.target
      rw [hga]
      exact B.map_source hxB
  refine ⟨e, hEa, ?_, ?_⟩
  · intro y hy
    have hyA : y ∈ A.source := hy.1.1
    have hyB : φ y ∈ B.source := hy.1.2
    change φ y = B.symm (B (φ (A.symm (A y))))
    rw [A.left_inv hyA, B.left_inv hyB]
  · have hAi : ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ A.symm a :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 1) x)
        (A.map_source hxA)
    have hBs : ContMDiffAt (𝓡 1) 𝓘(ℝ, E) ∞ B (φ x) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 1) (φ x)) hxB
    have hGi : ContDiffAt ℝ ∞ G.symm (B (φ x)) := by
      rw [← hga]
      exact hgc.to_localInverse hG (by simp)
    have hback : G.symm (B (φ x)) = a := by
      rw [← hga]
      exact G.left_inv haG
    rw [← hback] at hAi
    have hchain := hAi.comp (φ x) (hGi.contMDiffAt.comp (φ x) hBs)
    simpa only [e, OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.symm_symm, A', OpenPartialHomeomorph.coe_restrOpen_symm,
      Function.comp_assoc] using hchain
/-- The actual normalized direction is a local homeomorphism, from the
constructed native chart inverse germs and its proved differential regularity. -/
theorem direction_isLocalHomeomorph (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0) : IsLocalHomeomorph (direction f hnonzero) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  apply IsLocalHomeomorphOn.mk
  intro x _
  obtain ⟨e, hx, he, _⟩ := circle_inverse_germ (direction f hnonzero)
    (direction_contMDiff f hf hnonzero) (direction_mfderiv_injective f hf hnonzero hdet) x
  exact ⟨e, hx, he⟩

/-- The actual direction is globally bijective, by compact covering and the
literal single positive-real-ray source fiber. -/
theorem direction_bijective (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) : Bijective (direction f hnonzero) := by
  apply covering_bijective_of_unique_one_fiber
  · exact isLocalHomeomorph_iff_isCoveringMap.mp (direction_isLocalHomeomorph f hf hnonzero hdet)
  · obtain ⟨z₀, hz₀, huniq⟩ := hUniqueRay
    refine ⟨z₀, (direction_eq_one_iff f hnonzero z₀).mpr hz₀, ?_⟩
    intro z hz
    exact huniq z ((direction_eq_one_iff f hnonzero z).mp hz)

/-- The actual global inverse of a native smooth regular Circle homeomorphism
is native C∞, by equality with the constructed genuine local inverse germs. -/
theorem circle_homeomorph_symm_contMDiff (H : Circle ≃ₜ Circle)
    (hH : ContMDiff (𝓡 1) (𝓡 1) ∞ H)
    (hregular : ∀ x, Injective (mfderiv (𝓡 1) (𝓡 1) H x)) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ H.symm := by
  intro y
  let x := H.symm y
  obtain ⟨e, hx, he, hs⟩ := circle_inverse_germ H hH hregular x
  have hxy : H x = y := H.apply_symm_apply y
  have hy : y ∈ e.target := by
    rw [← hxy, he hx]
    exact e.map_source hx
  have hEq : H.symm =ᶠ[𝓝 y] e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    apply H.injective
    rw [H.apply_symm_apply, he (e.map_target hz), e.right_inv hz]
  have hsm : ContMDiffAt (𝓡 1) (𝓡 1) ∞ e.symm y := by
    simpa only [hxy] using hs
  exact hEq.contMDiffAt_iff.mpr hsm

/-- The actual topological normalized direction equivalence. -/
def directionHomeomorph (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) : Circle ≃ₜ Circle :=
  (direction_isLocalHomeomorph f hf hnonzero hdet).toHomeomorphOfBijective
    (direction_bijective f hf hnonzero hdet hUniqueRay)

/-- The genuine native C∞ diffeomorphism given by the actual normalized
radial direction. Both inverse laws and native inverse smoothness are proved. -/
def directionDiffeomorph (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := (directionHomeomorph f hf hnonzero hdet hUniqueRay).toEquiv
  contMDiff_toFun := direction_contMDiff f hf hnonzero
  contMDiff_invFun := circle_homeomorph_symm_contMDiff
    (directionHomeomorph f hf hnonzero hdet hUniqueRay)
    (direction_contMDiff f hf hnonzero) (direction_mfderiv_injective f hf hnonzero hdet)

@[simp] theorem directionDiffeomorph_coe_apply (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) (z : Circle) :
    (directionDiffeomorph f hf hnonzero hdet hUniqueRay z : ℂ) = f z / (‖f z‖ : ℂ) :=
  direction_coe f hnonzero z

/-- The literal actual radial function in direction coordinates. -/
def radius (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) (z : Circle) : ℝ :=
  ‖f ((directionDiffeomorph f hf hnonzero hdet hUniqueRay).symm z)‖

theorem radius_positive (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) (z : Circle) :
    0 < radius f hf hnonzero hdet hUniqueRay z :=
  norm_pos_iff.mpr (hnonzero _)

theorem radius_contMDiff (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (radius f hf hnonzero hdet hUniqueRay) :=
  (sourceRadius_contMDiff f hf hnonzero).comp
    (directionDiffeomorph f hf hnonzero hdet hUniqueRay).symm.contMDiff

/-- Exact literal curve reconstruction in the actual inverse direction
coordinates, with the positive native smooth radius just constructed. -/
theorem curve_reconstruction (f : Circle → ℂ)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hnonzero : ∀ z, f z ≠ 0)
    (hdet : ∀ θ, angularDet f θ ≠ 0)
    (hUniqueRay : ∃! z, (f z).im = 0 ∧ 0 < (f z).re) (z : Circle) :
    f ((directionDiffeomorph f hf hnonzero hdet hUniqueRay).symm z) =
      (radius f hf hnonzero hdet hUniqueRay z : ℂ) * (z : ℂ) := by
  let d := directionDiffeomorph f hf hnonzero hdet hUniqueRay
  have he := congrArg (fun w : Circle => (w : ℂ)) (d.apply_symm_apply z)
  rw [directionDiffeomorph_coe_apply] at he
  have hn : (‖f (d.symm z)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnonzero (d.symm z))
  simpa only [radius, d, mul_comm] using (div_eq_iff hn).mp he
end KnotHolonomy.Geometry.CircleRadialDirectionDiffeomorph





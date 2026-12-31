import KnotHolonomy.Geometry.DiskMobius
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Actual smooth angular lifts of nonzero plane curves on open intervals

An actual continuous exponential covering lift is made smooth by its genuine
local logarithm formula. All geometric claims are restricted to the given open
interval. Values outside that interval are arbitrary total-function values.
-/
noncomputable section
open Set Function Filter Topology
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Geometry.SmoothPlaneAngleLift
open KnotHolonomy.Dots.SharedGeometry

/-- The actual complex coordinate linear map from the Euclidean plane. -/
def complexCoordinates : E2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (DiskMobius.coordinate 0) +
    Complex.I • (Complex.ofRealCLM.comp (DiskMobius.coordinate 1))

@[simp] theorem complexCoordinates_re (p : E2) : (complexCoordinates p).re = p 0 := by
  simp [complexCoordinates]

@[simp] theorem complexCoordinates_im (p : E2) : (complexCoordinates p).im = p 1 := by
  simp [complexCoordinates]

theorem complexCoordinates_norm (p : E2) : ‖complexCoordinates p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, DiskMobius.norm_sq_coordinates]
  simp only [complexCoordinates_re, complexCoordinates_im, pow_two]

theorem complexCoordinates_ne_zero (p : E2) (hp : p ≠ 0) : complexCoordinates p ≠ 0 := by
  intro h
  have hn : ‖p‖ = 0 := by simpa [h] using (complexCoordinates_norm p).symm
  exact hp (norm_eq_zero.mp hn)

/-- Actual initial-value exponential covering lift on the contractible interval. -/
theorem exists_continuous_log_lift (g : ℝ → ℂ) (l r t0 : ℝ)
    (hg : ContinuousOn g (Ioo l r)) (hn : ∀ y ∈ Ioo l r, g y ≠ 0)
    (ht0 : t0 ∈ Ioo l r) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Ioo l r) ∧ F t0 = Complex.log (g t0) ∧
      EqOn (Complex.exp ∘ F) g (Ioo l r) := by
  let U := Ioo l r
  let : ContractibleSpace U := (convex_Ioo l r).contractibleSpace ⟨t0, ht0⟩
  let : LocallyPathConnectedSpace U := isOpen_Ioo.locallyPathConnectedSpace
  let gU : C(U, ℂ) := ⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩
  rcases Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts gU
      (a₀ := ⟨t0, ht0⟩) (e₀ := Complex.log (g t0)) (Complex.exp_log (hn t0 ht0))
      (fun y => by change g (y : ℝ) ≠ 0; exact hn (y : ℝ) y.property) with ⟨F, ⟨hinit, hexp⟩, _⟩
  let G : ℝ → ℂ := fun y => if hy : y ∈ U then F ⟨y, hy⟩ else 0
  have hG : U.domRestrict G = F := by
    funext y
    simp [G, y.property]
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hG]
    exact F.continuous
  · calc
      G t0 = F ⟨t0, ht0⟩ := congrFun hG (⟨t0, ht0⟩ : U)
      _ = Complex.log (g t0) := hinit
  · intro y hy
    change Complex.exp (G y) = g y
    calc
      Complex.exp (G y) = Complex.exp (F ⟨y, hy⟩) :=
        congrArg Complex.exp (congrFun hG (⟨y, hy⟩ : U))
      _ = g y := congrFun hexp (⟨y, hy⟩ : U)

/-- Continuity and the actual exponential equation give a genuine local logarithm formula. -/
theorem log_lift_eventually_local_formula (g F : ℝ → ℂ) (l r x : ℝ)
    (hF : ContinuousOn F (Ioo l r)) (hexp : EqOn (Complex.exp ∘ F) g (Ioo l r))
    (hx : x ∈ Ioo l r) :
    F =ᶠ[𝓝 x] (fun y => F x + Complex.log (g y / g x)) := by
  have hc : ContinuousAt F x := (hF x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hi : ContinuousAt (fun y => (F y - F x).im) x :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have hs : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((F x - F x).im) := by
    simp only [sub_self, Complex.zero_im]
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [isOpen_Ioo.mem_nhds hx, hi.eventually hs] with y hy hstrip
  have hlog := Complex.log_exp hstrip.1 hstrip.2.le
  have hey : Complex.exp (F y) = g y := hexp hy
  have hex : Complex.exp (F x) = g x := hexp hx
  rw [Complex.exp_sub, hey, hex] at hlog
  calc
    F y = F x + (F y - F x) := by ring
    _ = F x + Complex.log (g y / g x) := by rw [hlog]

/-- Genuine C-infinity smoothness of a continuous actual exponential lift. -/
theorem log_lift_contDiffOn (g F : ℝ → ℂ) (l r : ℝ)
    (hg : ContDiffOn ℝ ∞ g (Ioo l r)) (hF : ContinuousOn F (Ioo l r))
    (hexp : EqOn (Complex.exp ∘ F) g (Ioo l r)) :
    ContDiffOn ℝ ∞ F (Ioo l r) := by
  intro x hx
  have hgn : g x ≠ 0 := by rw [← hexp hx]; exact Complex.exp_ne_zero _
  have hr : ContDiffAt ℝ ∞ (fun y => g y / g x) x :=
    ((hg x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)).div_const (g x)
  have hslit : g x / g x ∈ Complex.slitPlane := by
    simp [div_self hgn, Complex.mem_slitPlane_iff]
  have hl : ContDiffAt ℝ ∞ Complex.log (g x / g x) :=
    (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  have hlocal : ContDiffAt ℝ ∞ (fun y => F x + Complex.log (g y / g x)) x := by
    simpa only [Function.comp_def] using contDiffAt_const.add (hl.comp x hr)
  exact (hlocal.congr_of_eventuallyEq
    (log_lift_eventually_local_formula g F l r x hF hexp hx)).contDiffWithinAt

/-- The actual local inverse formula also gives the genuine derivative of the lift. -/
theorem log_lift_hasDerivAt (g F : ℝ → ℂ) (l r x : ℝ)
    (hg : ContDiffOn ℝ ∞ g (Ioo l r)) (hF : ContinuousOn F (Ioo l r))
    (hexp : EqOn (Complex.exp ∘ F) g (Ioo l r)) (hx : x ∈ Ioo l r) :
    HasDerivAt F (deriv g x / g x) x := by
  have hgn : g x ≠ 0 := by rw [← hexp hx]; exact Complex.exp_ne_zero _
  have hgd : HasDerivAt g (deriv g x) x :=
    (((hg x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hr := hgd.div_const (g x)
  have hslit : g x / g x ∈ Complex.slitPlane := by
    simp [div_self hgn, Complex.mem_slitPlane_iff]
  have hl := (Complex.hasStrictFDerivAt_log_real hslit).hasFDerivAt.comp_hasDerivAt x hr
  have hlocal : HasDerivAt (fun y => F x + Complex.log (g y / g x)) (deriv g x / g x) x := by
    simpa [hgn] using hl.const_add (F x)
  exact hlocal.congr_of_eventuallyEq (log_lift_eventually_local_formula g F l r x hF hexp hx)

/-- Angular velocity uses the actual vector derivative and its two literal coordinates. -/
def angularVelocity (v : ℝ → E2) (y : ℝ) : ℝ :=
  (v y 0 * (deriv v y) 1 - v y 1 * (deriv v y) 0) / ‖v y‖ ^ 2

/-- The same actual angular velocity written with the literal squared coordinate denominator. -/
theorem angularVelocity_eq_coordinate_ratio (v : ℝ → E2) (y : ℝ) :
    angularVelocity v y =
      (v y 0 * (deriv v y) 1 - v y 1 * (deriv v y) 0) / ((v y 0) ^ 2 + (v y 1) ^ 2) := by
  rw [angularVelocity, DiskMobius.norm_sq_coordinates]
theorem complex_derivative_im (v : ℝ → E2) (y : ℝ) (hv : DifferentiableAt ℝ v y) :
    (deriv (fun x => complexCoordinates (v x)) y / complexCoordinates (v y)).im =
      angularVelocity v y := by
  have hd : deriv (fun x => complexCoordinates (v x)) y = complexCoordinates (deriv v y) := by
    simpa only [Function.comp_def] using
      ((complexCoordinates.hasFDerivAt (x := v y)).comp_hasDerivAt y hv.hasDerivAt).deriv
  rw [hd]
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, complexCoordinates_norm]
  simp only [complexCoordinates_re, complexCoordinates_im, angularVelocity]
  ring

/-- An actual smooth real angle with its initial value, normalization, and actual derivative. -/
theorem exists_smooth_angle_lift (v : ℝ → E2) (l r t0 : ℝ)
    (hv : ContDiffOn ℝ ∞ v (Ioo l r)) (hn : ∀ y ∈ Ioo l r, v y ≠ 0)
    (ht0 : t0 ∈ Ioo l r) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioo l r) ∧
      θ t0 = Complex.arg (complexCoordinates (v t0)) ∧
      ∀ y ∈ Ioo l r,
        Real.cos (θ y) = v y 0 / ‖v y‖ ∧ Real.sin (θ y) = v y 1 / ‖v y‖ ∧
          HasDerivAt θ (angularVelocity v y) y := by
  let g : ℝ → ℂ := fun y => complexCoordinates (v y)
  have hg : ContDiffOn ℝ ∞ g (Ioo l r) := complexCoordinates.contDiff.comp_contDiffOn hv
  rcases exists_continuous_log_lift g l r t0 hg.continuousOn
      (fun y hy => complexCoordinates_ne_zero (v y) (hn y hy)) ht0 with ⟨F, hFc, hinit, hexp⟩
  have hFs := log_lift_contDiffOn g F l r hg hFc hexp
  refine ⟨fun y => (F y).im, Complex.imCLM.contDiff.comp_contDiffOn hFs, ?_, ?_⟩
  · simpa only [Complex.log_im] using congrArg Complex.im hinit
  · intro y hy
    have hnrm : ‖g y‖ ≠ 0 := norm_ne_zero_iff.mpr (complexCoordinates_ne_zero (v y) (hn y hy))
    have he := hexp hy
    change Complex.exp (F y) = g y at he
    have hnorm : Real.exp (F y).re = ‖g y‖ := by rw [← Complex.norm_exp, he]
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    rw [Complex.exp_re, hnorm] at hre
    rw [Complex.exp_im, hnorm] at him
    have hcos : Real.cos (F y).im = v y 0 / ‖v y‖ := by
      apply (eq_div_iff (by simpa only [g, complexCoordinates_norm] using hnrm)).mpr
      simpa only [g, complexCoordinates_re, complexCoordinates_norm, mul_comm] using hre
    have hsin : Real.sin (F y).im = v y 1 / ‖v y‖ := by
      apply (eq_div_iff (by simpa only [g, complexCoordinates_norm] using hnrm)).mpr
      simpa only [g, complexCoordinates_im, complexCoordinates_norm, mul_comm] using him
    refine ⟨hcos, hsin, ?_⟩
    have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      (log_lift_hasDerivAt g F l r y hg hFc hexp hy)
    change HasDerivAt (fun x => (F x).im) (deriv g y / g y).im y at hd
    change HasDerivAt (fun x => (F x).im)
      (deriv (fun x => complexCoordinates (v x)) y / complexCoordinates (v y)).im y at hd
    rw [complex_derivative_im v y
      (((hv y hy).contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp))] at hd
    exact hd

/-- The literal Euclidean radial length in the two actual coordinates. -/
theorem sqrt_coordinates_eq_norm (p : E2) :
    Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) = ‖p‖ := by
  rw [← DiskMobius.norm_sq_coordinates, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p)]

/-- The actual negative-angle linear rotation sends the vector to its positive radial axis. -/
theorem angle_rotation_normalizes (p : E2) (hp : p ≠ 0) (θ : ℝ)
    (hcos : Real.cos θ = p 0 / ‖p‖) (hsin : Real.sin θ = p 1 / ‖p‖) :
    DiskMobius.rotation (Circle.exp (-θ)) p =
      Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) • basis2 0 := by
  have hnorm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [sqrt_coordinates_eq_norm]
  ext i
  fin_cases i
  · change DiskMobius.rotation (Circle.exp (-θ)) p 0 = (‖p‖ • basis2 0) 0
    simp only [DiskMobius.rotation_zero_coordinate, CircleMobius.exp_re, CircleMobius.exp_im,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    simp [basis2]
    field_simp [hnorm]
    nlinarith [DiskMobius.norm_sq_coordinates p]
  · change DiskMobius.rotation (Circle.exp (-θ)) p 1 = (‖p‖ • basis2 0) 1
    simp only [DiskMobius.rotation_one_coordinate, CircleMobius.exp_re, CircleMobius.exp_im,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    simp [basis2]
    ring

/-- Genuine compact-subinterval padding inside the given open interval. -/
theorem exists_interval_padding (l r a b : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r) :
    ∃ p q : ℝ, l < p ∧ p < a ∧ b < q ∧ q < r ∧ p < q ∧ Icc p q ⊆ Ioo l r := by
  refine ⟨(l + a) / 2, (b + r) / 2, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

end KnotHolonomy.Geometry.SmoothPlaneAngleLift



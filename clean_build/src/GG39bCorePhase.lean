import GG39bNativeWeights

/-! A fixed two-member squared partition and its strictly larger nested
supports. These numerical functions do not depend on a chart, a grid translate,
or a requested derivative order. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bPhase

def angle (t : ℝ) : ℝ := (Real.pi/2)*Real.smoothTransition (4*t-1)
def core (t : ℝ) : ℝ := Real.sin (angle t)
def tail (t : ℝ) : ℝ := Real.cos (angle t)
def coreGuard (t : ℝ) : ℝ := Real.smoothTransition (16*t-1)
def tailGuard (t : ℝ) : ℝ := Real.smoothTransition (7-8*t)

theorem angle_smooth : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
theorem core_smooth : ContDiff ℝ ∞ core := Real.contDiff_sin.comp angle_smooth
theorem tail_smooth : ContDiff ℝ ∞ tail := Real.contDiff_cos.comp angle_smooth
theorem coreGuard_smooth : ContDiff ℝ ∞ coreGuard :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem tailGuard_smooth : ContDiff ℝ ∞ tailGuard :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem angle_range (t : ℝ) : angle t∈Icc 0 (Real.pi/2) := by
  constructor
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
theorem core_nonnegative (t : ℝ) : 0≤core t :=
  Real.sin_nonneg_of_nonneg_of_le_pi (angle_range t).1 (by linarith [(angle_range t).2,Real.pi_pos])
theorem tail_nonnegative (t : ℝ) : 0≤tail t :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [(angle_range t).1,Real.pi_pos],(angle_range t).2⟩
theorem square_sum (t : ℝ) : core t^2+tail t^2=1 := Real.sin_sq_add_cos_sq _
theorem core_zero {t : ℝ} (ht : t≤1/4) : core t=0 := by
  simp [core,angle,Real.smoothTransition.zero_of_nonpos (show 4*t-1≤0 by linarith)]
theorem tail_zero {t : ℝ} (ht : 1/2≤t) : tail t=0 := by
  simp [tail,angle,Real.smoothTransition.one_of_one_le (show 1≤4*t-1 by linarith)]
theorem core_one {t : ℝ} (ht : 1/2≤t) : core t=1 := by
  simp [core,angle,Real.smoothTransition.one_of_one_le (show 1≤4*t-1 by linarith)]
theorem tail_one {t : ℝ} (ht : t≤1/4) : tail t=1 := by
  simp [tail,angle,Real.smoothTransition.zero_of_nonpos (show 4*t-1≤0 by linarith)]
theorem coreGuard_zero {t : ℝ} (ht : t≤1/16) : coreGuard t=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem tailGuard_zero {t : ℝ} (ht : 7/8≤t) : tailGuard t=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem coreGuard_range (t : ℝ) : coreGuard t∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem tailGuard_range (t : ℝ) : tailGuard t∈Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

variable {X : Type*} [TopologicalSpace X] (c : X→ℝ) (hc : Continuous c)
include hc
theorem core_support : tsupport (core ∘ c)⊆{x | (1/4 : ℝ)≤c x} := by
  apply closure_minimal _ (isClosed_le continuous_const hc)
  intro x hx
  change (1/4 : ℝ)≤c x
  by_contra hh
  exact hx (core_zero (le_of_lt (lt_of_not_ge hh)))
theorem tail_support : tsupport (tail ∘ c)⊆{x | c x≤(1/2 : ℝ)} := by
  apply closure_minimal _ (isClosed_le hc continuous_const)
  intro x hx
  change c x≤(1/2 : ℝ)
  by_contra hh
  exact hx (tail_zero (le_of_lt (lt_of_not_ge hh)))
theorem coreGuard_support : tsupport (coreGuard ∘ c)⊆{x | (1/16 : ℝ)≤c x} := by
  apply closure_minimal _ (isClosed_le continuous_const hc)
  intro x hx
  change (1/16 : ℝ)≤c x
  by_contra hh
  exact hx (coreGuard_zero (le_of_lt (lt_of_not_ge hh)))
theorem tailGuard_support : tsupport (tailGuard ∘ c)⊆{x | c x≤(7/8 : ℝ)} := by
  apply closure_minimal _ (isClosed_le hc continuous_const)
  intro x hx
  change c x≤(7/8 : ℝ)
  by_contra hh
  exact hx (tailGuard_zero (le_of_lt (lt_of_not_ge hh)))
theorem core_guard_one_nhds : ∀ᶠ x in 𝓝ˢ (tsupport (core ∘ c)),coreGuard (c x)=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have hh := core_support c hc hx
  change (1/4 : ℝ)≤c x at hh
  have ho : IsOpen {y | (1/8 : ℝ)<c y} := isOpen_lt continuous_const hc
  filter_upwards [ho.mem_nhds (show (1/8 : ℝ)<c x by linarith)] with y hy
  exact Real.smoothTransition.one_of_one_le (by change (1/8 : ℝ)<c y at hy;linarith)
theorem tail_guard_one_nhds : ∀ᶠ x in 𝓝ˢ (tsupport (tail ∘ c)),tailGuard (c x)=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have hh := tail_support c hc hx
  change c x≤(1/2 : ℝ) at hh
  have ho : IsOpen {y | c y<(3/4 : ℝ)} := isOpen_lt hc continuous_const
  filter_upwards [ho.mem_nhds (show c x<(3/4 : ℝ) by linarith)] with y hy
  exact Real.smoothTransition.one_of_one_le (by change c y<(3/4 : ℝ) at hy;linarith)

#print axioms square_sum
#print axioms core_guard_one_nhds
#print axioms tail_guard_one_nhds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bPhase

import Unit866Smoke
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03
variable {m : ℕ}

def unit866Curve (X : ℝ → Coord m) (a b : ℝ) : ℝ → Coord m :=
  fun t => X (a+(b-a)*t)

theorem unit866Time_mem (a b : ℝ) (hab : a≤b) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    a+(b-a)*t∈Icc a b := by
  have h0 := mul_nonneg (sub_nonneg.mpr hab) ht.1
  have h1 := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
  constructor <;> linarith

theorem unit866Curve_regular (X : ℝ → Coord m) (a b : ℝ) (hab : a≤b)
    (reg : ∀ t∈Icc a b,ContDiffAt ℝ 1 X t) :
    ∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 (unit866Curve X a b) t := by
  intro t ht
  exact (reg _ (unit866Time_mem a b hab t ht)).comp t (by fun_prop)

theorem unit866Curve_deriv (X : ℝ → Coord m) (a b : ℝ) (hab : a≤b)
    (reg : ∀ t∈Icc a b,ContDiffAt ℝ 1 X t) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    deriv (unit866Curve X a b) t=(b-a) • deriv X (a+(b-a)*t) := by
  have hx := (reg _ (unit866Time_mem a b hab t ht)).differentiableAt (by norm_num)
  have ha : HasDerivAt (fun s : ℝ => a+(b-a)*s) (b-a) t := by
    convert ((hasDerivAt_id t).const_mul (b-a)).const_add a using 1 <;> simp
  exact (hx.hasDerivAt.scomp t ha).deriv

theorem metricSquare_smul866 (g : MetricCoeff m) (p v : Coord m) (c : ℝ) :
    metricSquare g p (c • v)=c^2*metricSquare g p v := by
  simp only [metricSquare,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem unit866Curve_speed (g : MetricCoeff m) (X : ℝ → Coord m) (a b : ℝ) (hab : a≤b)
    (reg : ∀ t∈Icc a b,ContDiffAt ℝ 1 X t) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Real.sqrt (metricSquare g (unit866Curve X a b t) (deriv (unit866Curve X a b) t)) =
      (b-a)*Real.sqrt (metricSquare g (X (a+(b-a)*t)) (deriv X (a+(b-a)*t))) := by
  rw [unit866Curve_deriv X a b hab reg t ht,metricSquare_smul866,
    Real.sqrt_mul (sq_nonneg (b-a)),Real.sqrt_sq (sub_nonneg.mpr hab)]
  rfl
theorem unit866Curve_length (g : MetricCoeff m) (X : ℝ → Coord m) (a b : ℝ)
    (hab : a<b) (reg : ∀ t∈Icc a b,ContDiffAt ℝ 1 X t) :
    pathLength g (unit866Curve X a b) 0 1=pathLength g X a b := by
  let f : ℝ → ℝ := fun t => Real.sqrt (metricSquare g (X t) (deriv X t))
  have hc : b-a≠0 := ne_of_gt (sub_pos.mpr hab)
  have hi := intervalIntegral.integral_comp_add_mul (a:=(0:ℝ)) (b:=1) f hc a
  have hi' : (∫ t in (0:ℝ)..1,f (a+(b-a)*t))=(b-a)⁻¹*(∫ t in a..b,f t) := by
    simpa [smul_eq_mul] using hi
  unfold pathLength
  calc
    _ = ∫ t in (0:ℝ)..1,(b-a)*f (a+(b-a)*t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact unit866Curve_speed g X a b hab.le reg t (by simpa using ht)
    _ = (b-a)*(∫ t in (0:ℝ)..1,f (a+(b-a)*t)) := intervalIntegral.integral_const_mul _ _
    _ = ∫ t in a..b,f t := by rw [hi',←mul_assoc,mul_inv_cancel₀ hc,one_mul]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06

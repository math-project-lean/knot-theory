import RawSlab036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Knot036.NativeGraph
open P043ChannelMeasureTransport P036OriginalTargetDensity NativePositiveWeights P053N12OriginalChannelDifferential
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete

theorem log_bound {X Y : Type*} [TopologicalSpace X] (π : X → Y) (r : X → ℝ)
    (w : ℝ → Y → ℝ) (onto : Function.Surjective π)
    (compact : IsCompact {p | r p ≤ 0})
    (pos : ∀ t p, 0 < w t (π p)) (cts : ∀ t, Continuous (fun p => w t (π p)))
    (out : ∀ t p, 0 < r p → w t (π p) = Real.exp (t * r p)) (t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, w t y ≤ K * Real.exp (t * Real.log (w 1 y)) := by
  have hc : Continuous (fun p => w t (π p) / Real.exp (t * Real.log (w 1 (π p)))) :=
    (cts t).div (continuous_const.mul ((cts 1).log (fun p => (pos 1 p).ne'))).rexp
      (fun _ => (Real.exp_pos _).ne')
  obtain ⟨K,hK⟩ := compact.bddAbove_image hc.continuousOn
  refine ⟨max 1 K, le_max_of_le_left zero_le_one, ?_⟩
  intro y
  obtain ⟨p,rfl⟩ := onto y
  by_cases h : r p ≤ 0
  · exact (div_le_iff₀ (Real.exp_pos _)).mp (le_max_of_le_right (hK ⟨p,h,rfl⟩))
  rw [out t p (lt_of_not_ge h),out 1 p (lt_of_not_ge h),one_mul,Real.log_exp]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)

def curtain : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩

theorem curtain_one {t : ℝ} (h : |t| ≤ 1) : curtain t = 1 := by
  apply curtain.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,curtain] using h

theorem curtain_zero {t : ℝ} (h : 2 ≤ |t|) : curtain t = 0 := by
  apply curtain.zero_of_le_dist
  simpa only [dist_zero_right,Real.norm_eq_abs,curtain] using h

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : ℝ → BaseWeight D.atlas)
  (R : ℝ)

def height (p : D.Base) : ℝ := Real.log ((w 1).val p)
def strip (j : ℕ) (p : D.Base) : ℝ := curtain (height D w p - (R+j))

theorem strip_smooth (j : ℕ) : smoothScalar D (strip D w R j) :=
  fun i => curtain.contDiff.comp_contDiffOn
    ((((w 1).smooth i).log (fun z _ => ((w 1).pos _).ne')).sub contDiffOn_const)

def observe (n : ℕ) : D.SourceCore →ₗ[ℝ] D.SourceSpace 0 :=
  clip D (strip D w R n) (strip_smooth D w R n) (fun _ => curtain.nonneg)

theorem observe_sq (n : ℕ) (a : D.SourceCore) :
    ‖observe D w R n a‖^2 =
      ∫ p, (strip D w R n p)^2 * sourceEnergy D 0 a p ∂D.measure :=
  clip_sq D _ _ _ a

local notation "P" => weighted D B w

theorem observe_bound
    (hg : ∀ t, 0 < t → ∃ K : ℝ, 0 ≤ K ∧ ∀ p,
      (w t).val p ≤ K * Real.exp (t * height D w p))
    (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n s, ‖observe D w R n (liftSource D (w t) s)‖ ≤
      K * Real.exp (t*(n:ℝ)) * ‖(P t).J ((P t).src s)‖ := by
  obtain ⟨K,hK,h⟩ := hg t ht
  have hk : 0 ≤ K * Real.exp (t*(R+2)) := mul_nonneg hK (Real.exp_pos _).le
  refine ⟨_,hk,?_⟩
  intro n s
  refine clip_bound D _ (strip_smooth D w R n) (fun _ => curtain.nonneg) (w t) _
    (mul_nonneg hk (Real.exp_pos _).le) ?_ s
  intro p
  by_cases hz : 2 ≤ |height D w p - (R+n)|
  · rw [strip,curtain_zero hz,zero_mul]
    exact mul_nonneg hk (Real.exp_pos _).le
  have hlt := (abs_lt.mp (lt_of_not_ge hz)).2
  have hm : strip D w R n p ≤ 1 := curtain.le_one
  refine (mul_le_of_le_one_left ((w t).pos p).le hm).trans ((h p).trans ?_)
  rw [mul_assoc K,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hlt]) ht.le)) hK

#print axioms log_bound
#print axioms curtain
#print axioms curtain_one
#print axioms curtain_zero
#print axioms height
#print axioms strip
#print axioms strip_smooth
#print axioms observe
#print axioms observe_sq
#print axioms observe_bound
end Knot036.Tail
end

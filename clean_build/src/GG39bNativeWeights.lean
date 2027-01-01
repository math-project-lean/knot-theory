import GG39bTranslatedSquarePartition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Square normalization and nested guards for the literal GC10 native
weights. The positive thresholds put both supports strictly inside the
original chart region, so every guard has an open plateau around its scalar
support. Smoothness is tested on the supplied genuine native projections. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeWeights
variable {X E α ι : Type*} [TopologicalSpace X] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure WeightData (C : α → E → X) (D : α → Set E) (U : ι → Set X) where
  weight : ι → X → ℝ
  continuous : ∀ i, Continuous (weight i)
  nonnegative : ∀ i x, 0≤weight i x
  sum_one : ∀ x, ∑ i,weight i x=1
  smooth : ∀ i a, ContDiffOn ℝ ∞ (weight i ∘ C a) (D a)
  support : ∀ i, tsupport (weight i)⊆U i

variable {C : α → E → X} {D : α → Set E} {U : ι → Set X}
  (p : WeightData C D U)

def scale : ℝ := (Fintype.card ι : ℝ)+1
theorem scale_pos : 0<scale (ι := ι) := by
  unfold scale
  positivity

def preScalar (i : ι) (x : X) : ℝ :=
  Real.smoothTransition (2*scale (ι := ι)*p.weight i x-1)
def denominator (x : X) : ℝ := ∑ i,preScalar p i x^2
def scalar (i : ι) (x : X) : ℝ := preScalar p i x/Real.sqrt (denominator p x)
def guard (i : ι) (x : X) : ℝ :=
  Real.smoothTransition (8*scale (ι := ι)*p.weight i x-1)

theorem large_weight (x : X) : ∃ i,1/scale (ι := ι)<p.weight i x := by
  by_contra h
  push_neg at h
  have hb : 1≤(Fintype.card ι : ℝ)/scale (ι := ι) := calc
    1=∑ i,p.weight i x := (p.sum_one x).symm
    _≤∑ _i : ι,1/scale (ι := ι) := Finset.sum_le_sum (fun i _ => h i)
    _=(Fintype.card ι : ℝ)/scale (ι := ι) := by simp [div_eq_mul_inv]
  have hh := (le_div_iff₀ (scale_pos (ι := ι))).mp hb
  unfold scale at hh
  linarith

theorem denominator_pos (x : X) : 0<denominator p x := by
  obtain ⟨i,hi⟩ := large_weight p x
  have hw : 1<scale (ι := ι)*p.weight i x := by
    have h := (div_lt_iff₀ (scale_pos (ι := ι))).mp hi
    simpa only [mul_comm] using h
  have hp : preScalar p i x=1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  have hle : preScalar p i x^2≤denominator p x :=
    by
      unfold denominator
      exact Finset.single_le_sum (fun j _ => sq_nonneg (preScalar p j x)) (Finset.mem_univ i)
  rw [hp] at hle
  norm_num at hle
  linarith

theorem preScalar_continuous (i : ι) : Continuous (preScalar p i) :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul (p.continuous i)).sub continuous_const)
theorem denominator_continuous : Continuous (denominator p) :=
  continuous_finset_sum _ (fun i _ => (preScalar_continuous p i).pow 2)
theorem scalar_continuous (i : ι) : Continuous (scalar p i) :=
  (preScalar_continuous p i).div (Real.continuous_sqrt.comp (denominator_continuous p))
    (fun x => Real.sqrt_ne_zero'.mpr (denominator_pos p x))
theorem guard_continuous (i : ι) : Continuous (guard p i) :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul (p.continuous i)).sub continuous_const)

theorem preScalar_smooth (i : ι) (a : α) : ContDiffOn ℝ ∞ (preScalar p i ∘ C a) (D a) :=
  Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul (p.smooth i a)).sub contDiffOn_const)
theorem denominator_smooth (a : α) : ContDiffOn ℝ ∞ (denominator p ∘ C a) (D a) :=
  ContDiffOn.sum (fun i _ => (preScalar_smooth p i a).pow 2)
theorem scalar_smooth (i : ι) (a : α) : ContDiffOn ℝ ∞ (scalar p i ∘ C a) (D a) := by
  intro z hz
  have hpos := denominator_pos p (C a z)
  exact (preScalar_smooth p i a z hz).div
    ((Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt z (denominator_smooth p a z hz))
    (Real.sqrt_ne_zero'.mpr hpos)
theorem guard_smooth (i : ι) (a : α) : ContDiffOn ℝ ∞ (guard p i ∘ C a) (D a) :=
  Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul (p.smooth i a)).sub contDiffOn_const)

theorem scalar_nonnegative (i : ι) (x : X) : 0≤scalar p i x :=
  div_nonneg (Real.smoothTransition.nonneg _) (Real.sqrt_nonneg _)
theorem guard_nonnegative (i : ι) (x : X) : 0≤guard p i x := Real.smoothTransition.nonneg _
theorem guard_le_one (i : ι) (x : X) : guard p i x≤1 := Real.smoothTransition.le_one _

theorem preScalar_support (i : ι) :
    tsupport (preScalar p i)⊆{x | 1≤2*scale (ι := ι)*p.weight i x} := by
  apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul (p.continuous i)))
  intro x hx
  have h : 0<2*scale (ι := ι)*p.weight i x-1 := by
    by_contra hh
    exact hx (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hh))
  change 1≤2*scale (ι := ι)*p.weight i x
  linarith

theorem scalar_tsupport (i : ι) : tsupport (scalar p i)⊆tsupport (preScalar p i) := by
  apply closure_mono
  intro x hx hh
  exact hx (by simp [scalar,hh])

theorem scalar_support (i : ι) : tsupport (scalar p i)⊆U i := by
  intro x hx
  have h := preScalar_support p i (scalar_tsupport p i hx)
  change 1≤2*scale (ι := ι)*p.weight i x at h
  have hp : p.weight i x≠0 := by intro h0;rw [h0,mul_zero] at h;norm_num at h
  exact p.support i (subset_closure hp)

theorem guard_support (i : ι) : tsupport (guard p i)⊆U i := by
  have hs : tsupport (guard p i)⊆{x | 1≤8*scale (ι := ι)*p.weight i x} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul (p.continuous i)))
    intro x hx
    have h : 0<8*scale (ι := ι)*p.weight i x-1 := by
      by_contra hh
      exact hx (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hh))
    change 1≤8*scale (ι := ι)*p.weight i x
    linarith
  intro x hx
  have h := hs hx
  change 1≤8*scale (ι := ι)*p.weight i x at h
  have hp : p.weight i x≠0 := by intro h0;rw [h0,mul_zero] at h;norm_num at h
  exact p.support i (subset_closure hp)

theorem guard_one_nhds (i : ι) :
    ∀ᶠ x in 𝓝ˢ (tsupport (scalar p i)),guard p i x=1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have h := preScalar_support p i (scalar_tsupport p i hx)
  change 1≤2*scale (ι := ι)*p.weight i x at h
  have ho : IsOpen {y | (1/2 : ℝ)<2*scale (ι := ι)*p.weight i y} :=
    isOpen_lt continuous_const (continuous_const.mul (p.continuous i))
  filter_upwards [ho.mem_nhds (by change (1/2 : ℝ)<_;linarith)] with y hy
  apply Real.smoothTransition.one_of_one_le
  change (1/2 : ℝ)<2*scale (ι := ι)*p.weight i y at hy
  nlinarith

theorem square_sum (x : X) : ∑ i,scalar p i x^2=1 := by
  simp only [scalar,div_pow]
  rw [←Finset.sum_div,Real.sq_sqrt (denominator_pos p x).le]
  exact div_self (denominator_pos p x).ne'

#print axioms square_sum
#print axioms scalar_smooth
#print axioms guard_one_nhds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bNativeWeights

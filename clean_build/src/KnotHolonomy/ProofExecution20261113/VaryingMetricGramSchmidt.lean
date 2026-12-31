import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp

open scoped ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false

/- Total coordinate Gram--Schmidt data. This source is an unverified draft. -/
run_cmd Lean.logInfo "METRIC_GRAM:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.VaryingMetricGramSchmidt

universe u

noncomputable section


abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MetricMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The physical bilinear form in the fixed coordinate basis. -/
def metricPair {n : ℕ} (A : MetricMatrix n) (v w : Vec n) : ℝ :=
  ∑ a, ∑ b, A a b * v a * w b

/-- The fixed native coordinate vector; no metric-dependent choice is made. -/
def coordinateVector {n : ℕ} (i : Fin n) : Vec n :=
  EuclideanSpace.single i 1

run_cmd Lean.logInfo "METRIC_GRAM:PAIR_AND_BASIS_NOT_PASS"
/- Total well-founded recursion, using total real division. -/
noncomputable def rawGS {n : ℕ} (A : MetricMatrix n) (i : Fin n) : Vec n :=
  coordinateVector i - ∑ j : Finset.Iio i,
    (metricPair A (rawGS A j) (coordinateVector i) /
      metricPair A (rawGS A j) (rawGS A j)) • rawGS A j
termination_by i
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp j.2)

noncomputable def normalizedFrame {n : ℕ} (A : MetricMatrix n) (i : Fin n) : Vec n :=
  (Real.sqrt (metricPair A (rawGS A i) (rawGS A i)))⁻¹ • rawGS A i

run_cmd Lean.logInfo "METRIC_GRAM:DATA_NOT_PASS"
/- The matrix assumptions and all output theorems are registered separately.
   In particular, this file does not assert positivity, orthogonality, smoothness or PASS. -/

theorem metricPair_full_value {n : ℕ} :
    (metricPair : MetricMatrix n → Vec n → Vec n → ℝ) =
      fun A v w => ∑ a, ∑ b, A a b * v a * w b := rfl

theorem coordinateVector_full_value {n : ℕ} :
    (coordinateVector : Fin n → Vec n) =
      fun i => EuclideanSpace.single i 1 := rfl

theorem normalizedFrame_full_value {n : ℕ} :
    (normalizedFrame : MetricMatrix n → Fin n → Vec n) =
      fun A i => (Real.sqrt (metricPair A (rawGS A i) (rawGS A i)))⁻¹ • rawGS A i := rfl


theorem rawGS_recurrence {n : ℕ} (A : MetricMatrix n) (i : Fin n) :
    rawGS A i = coordinateVector i - ∑ j ∈ Finset.Iio i,
      (metricPair A (rawGS A j) (coordinateVector i) /
        metricPair A (rawGS A j) (rawGS A j)) • rawGS A j := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ, rawGS]
run_cmd Lean.logInfo "METRIC_GRAM:CARRIER_BEGIN_NOT_PASS"
private theorem metricPair_symm {n : ℕ} (A : MetricMatrix n)
    (hsym : ∀ a b, A a b = A b a) (v w : Vec n) :
    metricPair A v w = metricPair A w v := by
  unfold metricPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hsym b a]
  ring

private theorem metricPair_add_left {n : ℕ} (A : MetricMatrix n) (u v w : Vec n) :
    metricPair A (u + v) w = metricPair A u w + metricPair A v w := by
  simp only [metricPair, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem metricPair_smul_left {n : ℕ} (A : MetricMatrix n) (r : ℝ) (v w : Vec n) :
    metricPair A (r • v) w = r * metricPair A v w := by
  simp only [metricPair, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

structure MetricCarrier {n : ℕ} (A : MetricMatrix n)
    (hsym : ∀ a b, A a b = A b a)
    (hpos : ∀ v : Vec n, v ≠ 0 → 0 < metricPair A v v) where
  val : Vec n

namespace MetricCarrier
variable {n : ℕ} (A : MetricMatrix n)
  (hsym : ∀ a b, A a b = A b a)
  (hpos : ∀ v : Vec n, v ≠ 0 → 0 < metricPair A v v)

def equiv : MetricCarrier A hsym hpos ≃ Vec n where
  toFun := val
  invFun := fun x => ⟨x⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
instance : AddCommGroup (MetricCarrier A hsym hpos) := (equiv A hsym hpos).addCommGroup
def addEquiv : MetricCarrier A hsym hpos ≃+ Vec n where
  toEquiv := equiv A hsym hpos
  map_add' := by intro x y; rfl
instance : Module ℝ (MetricCarrier A hsym hpos) := (addEquiv A hsym hpos).module ℝ
def toNative : MetricCarrier A hsym hpos ≃ₗ[ℝ] Vec n :=
  (addEquiv A hsym hpos).linearEquiv ℝ
instance core : InnerProductSpace.Core ℝ (MetricCarrier A hsym hpos) where
  inner x y := metricPair A x.val y.val
  conj_inner_symm x y := by simpa using metricPair_symm A hsym y.val x.val
  re_inner_nonneg x := by
    by_cases hx : x.val = 0
    · simp [hx, metricPair]
    · exact le_of_lt (hpos x.val hx)
  add_left x y z := by
    change metricPair A (x.val + y.val) z.val = _
    exact metricPair_add_left A _ _ _
  smul_left x y r := by
    change metricPair A (r • x.val) y.val = _
    simpa using metricPair_smul_left A r x.val y.val
  definite x hx := by
    apply (equiv A hsym hpos).injective
    change x.val = 0
    by_contra h
    exact (ne_of_gt (hpos x.val h)) hx
instance : NormedAddCommGroup (MetricCarrier A hsym hpos) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ (MetricCarrier A hsym hpos) :=
  InnerProductSpace.ofCore _
@[simp] theorem inner_eq_pair (x y : MetricCarrier A hsym hpos) :
    ⟪x, y⟫_ℝ = metricPair A x.val y.val := rfl
end MetricCarrier

namespace MetricCarrier
variable {n : ℕ} (A : MetricMatrix n)
  (hsym : ∀ a b, A a b = A b a)
  (hpos : ∀ v : Vec n, v ≠ 0 → 0 < metricPair A v v)
@[simp] theorem toNative_apply (x : MetricCarrier A hsym hpos) :
    toNative A hsym hpos x = x.val := rfl
@[simp] theorem toNative_symm_apply (x : Vec n) :
    (toNative A hsym hpos).symm x = ⟨x⟩ := rfl
theorem norm_sq_eq_pair (x : MetricCarrier A hsym hpos) :
    ‖x‖ ^ 2 = metricPair A x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_pair]
def basisVector (i : Fin n) : MetricCarrier A hsym hpos :=
  (toNative A hsym hpos).symm (coordinateVector i)
theorem basisVector_linearIndependent : LinearIndependent ℝ (basisVector A hsym hpos) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have h := congrArg (fun v : MetricCarrier A hsym hpos => (toNative A hsym hpos v) i) hf
  have hz : (0 : MetricCarrier A hsym hpos).val = 0 := (toNative A hsym hpos).map_zero
  simp [basisVector, coordinateVector, Pi.single_apply,
    toNative, addEquiv, equiv] at h
  rw [hz] at h
  simpa using h
end MetricCarrier
run_cmd Lean.logInfo "METRIC_GRAM:CARRIER_END_NOT_PASS"
private theorem rawGS_eq_carrier {n : ℕ} (A : MetricMatrix n)
    (hsym : ∀ a b, A a b = A b a)
    (hpos : ∀ v : Vec n, v ≠ 0 → 0 < metricPair A v v) (i : Fin n) :
    (MetricCarrier.toNative A hsym hpos)
      (InnerProductSpace.gramSchmidt ℝ (MetricCarrier.basisVector A hsym hpos) i) = rawGS A i := by
  induction i using (show WellFounded ((· < ·) : Fin n → Fin n → Prop) from wellFounded_lt).induction with
  | h i ih =>
    have hg := congrArg (MetricCarrier.toNative A hsym hpos)
      (InnerProductSpace.gramSchmidt_def'' ℝ (MetricCarrier.basisVector A hsym hpos) i)
    simp only [map_add, map_sum, map_smul, MetricCarrier.toNative_apply,
      MetricCarrier.inner_eq_pair,
      MetricCarrier.basisVector, MetricCarrier.toNative_symm_apply] at hg
    rw [rawGS_recurrence, eq_sub_iff_add_eq]
    apply Eq.trans ?_ hg.symm
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := ih j (Finset.mem_Iio.mp hj)
    simp only [MetricCarrier.toNative_apply] at hj'
    rw [← hj', ← MetricCarrier.norm_sq_eq_pair]
    simp


 theorem rawGS_ne_zero {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v) :
    ∀ x ∈ U, ∀ i : Fin n, rawGS (G x) i ≠ 0 := by
  intro x hx i hzero
  let e := MetricCarrier.toNative (G x) (hsym x hx) (hpos x hx)
  have hn := InnerProductSpace.gramSchmidt_ne_zero i
    (MetricCarrier.basisVector_linearIndependent (G x) (hsym x hx) (hpos x hx))
  apply hn
  apply e.injective
  rw [map_zero]
  exact (rawGS_eq_carrier (G x) (hsym x hx) (hpos x hx) i).trans hzero

theorem rawGS_positive {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v) :
    ∀ x ∈ U, ∀ i : Fin n, 0 < metricPair (G x) (rawGS (G x) i) (rawGS (G x) i) := by
  intro x hx i
  exact hpos x hx _ (rawGS_ne_zero U G hsym hpos x hx i)

theorem rawGS_orthogonal {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v) :
    ∀ x ∈ U, ∀ i j : Fin n, i ≠ j → metricPair (G x) (rawGS (G x) i) (rawGS (G x) j) = 0 := by
  intro x hx i j hij
  have h := InnerProductSpace.gramSchmidt_orthogonal ℝ
    (MetricCarrier.basisVector (G x) (hsym x hx) (hpos x hx)) hij
  simpa only [MetricCarrier.inner_eq_pair, ← MetricCarrier.toNative_apply,
    rawGS_eq_carrier] using h


private theorem normalizedFrame_eq_carrier {n : ℕ} (A : MetricMatrix n)
    (hsym : ∀ a b, A a b = A b a)
    (hpos : ∀ v : Vec n, v ≠ 0 → 0 < metricPair A v v) (i : Fin n) :
    (MetricCarrier.toNative A hsym hpos)
      (InnerProductSpace.gramSchmidtNormed ℝ (MetricCarrier.basisVector A hsym hpos) i) = normalizedFrame A i := by
  simp only [InnerProductSpace.gramSchmidtNormed, map_smul, norm_eq_sqrt_real_inner,
    MetricCarrier.inner_eq_pair, ← MetricCarrier.toNative_apply, rawGS_eq_carrier, normalizedFrame]
  simp

theorem normalizedFrame_pair {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v) :
    ∀ x ∈ U, ∀ i j : Fin n, metricPair (G x) (normalizedFrame (G x) i) (normalizedFrame (G x) j) = if i = j then 1 else 0 := by
  intro x hx i j
  have h := (orthonormal_iff_ite.mp
    (InnerProductSpace.gramSchmidtNormed_orthonormal
      (MetricCarrier.basisVector_linearIndependent (G x) (hsym x hx) (hpos x hx)))) i j
  simpa only [MetricCarrier.inner_eq_pair, ← MetricCarrier.toNative_apply,
    normalizedFrame_eq_carrier] using h

private theorem metricPair_contDiffOn {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set X) (G : X → MetricMatrix n)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) U)
    (v w : X → Vec n) (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (fun x => metricPair (G x) (v x) (w x)) U := by
  have hv' : ∀ a, ContDiffOn ℝ ∞ (fun x => v x a) U := (contDiffOn_piLp 2).1 hv
  have hw' : ∀ b, ContDiffOn ℝ ∞ (fun x => w x b) U := (contDiffOn_piLp 2).1 hw
  unfold metricPair
  apply ContDiffOn.sum
  intro a ha
  apply ContDiffOn.sum
  intro b hb
  exact ((hsmooth a b).mul (hv' a)).mul (hw' b)


theorem rawGS_smooth {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) U) :
    ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x => rawGS (G x) i) U := by
  intro i
  induction i using (show WellFounded ((· < ·) : Fin n → Fin n → Prop) from wellFounded_lt).induction with
  | h i ih =>
    have heq : (fun x => rawGS (G x) i) =
        fun x => coordinateVector i - ∑ j ∈ Finset.Iio i,
          (metricPair (G x) (rawGS (G x) j) (coordinateVector i) /
            metricPair (G x) (rawGS (G x) j) (rawGS (G x) j)) • rawGS (G x) j := by
      funext x
      exact rawGS_recurrence (G x) i
    rw [heq]
    apply ContDiffOn.sub contDiffOn_const
    apply ContDiffOn.sum
    intro j hj
    have hv := ih j (Finset.mem_Iio.mp hj)
    have hn := metricPair_contDiffOn U G hsmooth (fun x => rawGS (G x) j)
      (fun _ => coordinateVector i) hv contDiffOn_const
    have hd := metricPair_contDiffOn U G hsmooth _ _ hv hv
    exact (hn.div hd (fun x hx => ne_of_gt (rawGS_positive U G hsym hpos x hx j))).smul hv

theorem normalizedFrame_smooth {n : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set X) (G : X → MetricMatrix n)
    (hsym : ∀ x ∈ U, ∀ a b, G x a b = G x b a)
    (hpos : ∀ x ∈ U, ∀ v : Vec n, v ≠ 0 → 0 < metricPair (G x) v v)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) U) :
    ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x => normalizedFrame (G x) i) U := by
  intro i
  have hv := rawGS_smooth U G hsym hpos hsmooth i
  have hd := metricPair_contDiffOn U G hsmooth _ _ hv hv
  have hp : ∀ x ∈ U, metricPair (G x) (rawGS (G x) i) (rawGS (G x) i) ≠ 0 :=
    fun x hx => ne_of_gt (rawGS_positive U G hsym hpos x hx i)
  have hs := hd.sqrt hp
  have hs0 : ∀ x ∈ U, Real.sqrt (metricPair (G x) (rawGS (G x) i) (rawGS (G x) i)) ≠ 0 :=
    fun x hx => ne_of_gt (Real.sqrt_pos.2 (rawGS_positive U G hsym hpos x hx i))
  exact (hs.inv hs0).smul hv

/- Main induction to be attached after pointwise positivity is proved:
   rawGS recurrence; each earlier numerator/denominator uses metricPair_contDiffOn;
   division uses rawGS_positive; finite sum and vector scalar multiplication preserve
   ContDiffOn; normalizedFrame uses sqrt and inverse away from zero. -/

end
end KnotHolonomy.ProofExecution20261113.VaryingMetricGramSchmidt
run_cmd Lean.logInfo "METRIC_GRAM:SOURCE_EOF_NOT_PASS"














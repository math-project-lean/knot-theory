import KnotHolonomy.ProofExecution20261113.GluingAugmentedGeneric
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

universe u v w

open Filter Function
open scoped Topology NNReal

namespace KnotHolonomy.ProofExecution20261113.GluingQuantitativeNonlinearGeneric

noncomputable def correctionMap {X : Type u} {Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Z) (J : Z →L[ℝ] X) (N : X → Z) : X → X :=
  fun x : X => -J (e + N x)

noncomputable def correctionIterate {X : Type u} {Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Z) (J : Z →L[ℝ] X) (N : X → Z) : ℕ → X :=
  fun n : ℕ => (correctionMap e J N)^[n] (0 : X)

private theorem nonlinear_lip
    {X : Type u} {Z : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : Z →L[ℝ] X) (N : X → Z) (M B r0 r : ℝ)
    (hJ : ‖J‖ ≤ M) (hB : 0 ≤ B) (_hr : 0 < r) (hrr0 : r < r0)
    (hN : ∀ x ∈ Metric.closedBall (0 : X) r0,
      ∀ y ∈ Metric.closedBall (0 : X) r0,
        ‖N x - N y‖ ≤ B * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hslope : 2 * M * B * r ≤ (1 / 2 : ℝ))
    (x y : X) (hx : x ∈ Metric.closedBall (0 : X) r)
    (hy : y ∈ Metric.closedBall (0 : X) r) :
    ‖J (N x - N y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg J) hJ
  have hxnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hynorm : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hx0 : x ∈ Metric.closedBall (0 : X) r0 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hxnorm.trans (le_of_lt hrr0)
  have hy0 : y ∈ Metric.closedBall (0 : X) r0 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hynorm.trans (le_of_lt hrr0)
  have hxy := hN x hx0 y hy0
  have hmult : B * (‖x‖ + ‖y‖) ≤ B * (2 * r) := by nlinarith
  calc
    ‖J (N x - N y)‖ ≤ ‖J‖ * ‖N x - N y‖ := J.le_opNorm _
    _ ≤ M * ‖N x - N y‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
    _ ≤ M * (B * (‖x‖ + ‖y‖) * ‖x - y‖) := mul_le_mul_of_nonneg_left hxy hM
    _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      have hcoef : M * (B * (‖x‖ + ‖y‖)) ≤ (1 / 2 : ℝ) := by
        calc
          _ ≤ M * (B * (2 * r)) := mul_le_mul_of_nonneg_left hmult hM
          _ = 2 * M * B * r := by ring
          _ ≤ _ := hslope
      nlinarith [mul_le_mul_of_nonneg_right hcoef (norm_nonneg (x-y))]

private theorem residual_stability
    {X : Type u} {Z : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Z) (A : X →L[ℝ] Z) (J : Z →L[ℝ] X) (N : X → Z)
    (M B r0 r : ℝ) (hJ : ‖J‖ ≤ M) (hB : 0 ≤ B) (hr : 0 < r) (hrr0 : r < r0)
    (hLI : ∀ x : X, J (A x) = x)
    (hN : ∀ x ∈ Metric.closedBall (0 : X) r0,
      ∀ y ∈ Metric.closedBall (0 : X) r0,
        ‖N x - N y‖ ≤ B * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hslope : 2 * M * B * r ≤ (1 / 2 : ℝ))
    (x y : X) (hx : x ∈ Metric.closedBall (0 : X) r)
    (hy : y ∈ Metric.closedBall (0 : X) r) :
    ‖x - y‖ ≤ 2 * M * ‖(e + A x + N x) - (e + A y + N y)‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg J) hJ
  have hlip := nonlinear_lip J N M B r0 r hJ hB hr hrr0 hN hslope x y hx hy
  have hid : x - y = J ((e + A x + N x) - (e + A y + N y)) - J (N x - N y) := by
    simp only [map_sub, map_add, hLI]
    abel
  have hbound : ‖J ((e + A x + N x) - (e + A y + N y))‖ ≤
      M * ‖(e + A x + N x) - (e + A y + N y)‖ :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have ht : ‖x - y‖ ≤ M * ‖(e + A x + N x) - (e + A y + N y)‖ +
      (1 / 2 : ℝ) * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖J ((e + A x + N x) - (e + A y + N y)) - J (N x - N y)‖ := congrArg norm hid
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hbound hlip)
  linarith

theorem quantitativeNonlinearCorrection
    {X : Type u} {Z : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (e : Z) (A : X →L[ℝ] Z) (J : Z →L[ℝ] X) (N : X → Z)
    (M B r0 r : ℝ)
    (hJ : ‖J‖ ≤ M) (hB : 0 ≤ B) (hr : 0 < r) (hrr0 : r < r0)
    (hRI : ∀ z : Z, A (J z) = z) (hLI : ∀ x : X, J (A x) = x)
    (hN0 : N 0 = 0)
    (hN : ∀ x ∈ Metric.closedBall (0 : X) r0,
      ∀ y ∈ Metric.closedBall (0 : X) r0,
        ‖N x - N y‖ ≤ B * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hslope : 2 * M * B * r ≤ (1 / 2 : ℝ))
    (hsmall : M * ‖e‖ ≤ r / 2) :
    ∃ u ∈ Metric.closedBall (0 : X) r,
      u = -J (e + N u) ∧ e + A u + N u = 0 ∧
      ‖u‖ ≤ 2 * M * ‖e‖ ∧
      (∀ v ∈ Metric.closedBall (0 : X) r,
        e + A v + N v = 0 → v = u) ∧
      (∀ x ∈ Metric.closedBall (0 : X) r,
        ∀ y ∈ Metric.closedBall (0 : X) r,
        ‖x - y‖ ≤ 2 * M * ‖(e + A x + N x) - (e + A y + N y)‖) ∧
      Filter.Tendsto (fun n : ℕ => (correctionMap e J N)^[n] (0 : X))
        Filter.atTop (nhds u) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg J) hJ
  have hzero : (0 : X) ∈ Metric.closedBall (0 : X) r := by
    simpa [Metric.mem_closedBall] using le_of_lt hr
  let φ := correctionMap e J N
  have hφlip (x y : X) (hx : x ∈ Metric.closedBall (0 : X) r)
      (hy : y ∈ Metric.closedBall (0 : X) r) :
      ‖φ x - φ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    have hi : φ x - φ y = -J (N x - N y) := by
      dsimp [φ, correctionMap]
      simp only [map_sub, map_add]
      abel
    rw [hi, norm_neg]
    exact nonlinear_lip J N M B r0 r hJ hB hr hrr0 hN hslope x y hx hy
  have hφzero : ‖φ 0‖ ≤ M * ‖e‖ := by
    dsimp [φ, correctionMap]
    simp only [hN0, add_zero, norm_neg]
    exact (J.le_opNorm e).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg e))
  have hself (x : X) (hx : x ∈ Metric.closedBall (0 : X) r) :
      φ x ∈ Metric.closedBall (0 : X) r := by
    have hxnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hh := hφlip x 0 hx hzero
    simp only [sub_zero] at hh
    have hbound : ‖φ x‖ ≤ ‖φ x - φ 0‖ + ‖φ 0‖ := by
      calc
        ‖φ x‖ = ‖(φ x - φ 0) + φ 0‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
    have : ‖φ x‖ ≤ r := by linarith
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  let S := Metric.closedBall (0 : X) r
  let : Nonempty S := ⟨⟨0, hzero⟩⟩
  let : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let f : S → S := fun x => ⟨φ x, hself x x.property⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (φ x) (φ y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : X) (y : X)
    simpa [dist_eq_norm] using hφlip x y x.property y.property
  let uS : S := ContractingWith.fixedPoint f hf
  let u : X := uS
  have huS : IsFixedPt f uS := hf.fixedPoint_isFixedPt
  have hu : u = φ u := by
    exact congrArg Subtype.val huS.eq |>.symm
  have hEq : e + A u + N u = 0 := by
    have ha := congrArg A hu
    dsimp [φ, correctionMap] at ha
    simp only [map_neg, hRI] at ha
    calc
      e + A u + N u = A u + (e + N u) := by abel
      _ = 0 := by rw [ha]; abel
  have huBall : u ∈ Metric.closedBall (0 : X) r := uS.property
  have hres (x y : X) (hx : x ∈ Metric.closedBall (0 : X) r)
      (hy : y ∈ Metric.closedBall (0 : X) r) :=
    residual_stability e A J N M B r0 r hJ hB hr hrr0 hLI hN hslope x y hx hy
  have huNorm : ‖u‖ ≤ 2 * M * ‖e‖ := by
    have hh := hres u 0 huBall hzero
    simpa [hEq, hN0, norm_neg] using hh
  have huUnique (v : X) (hv : v ∈ Metric.closedBall (0 : X) r)
      (hEqv : e + A v + N v = 0) : v = u := by
    have hh := hres v u hv huBall
    rw [hEqv, hEq, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have hIter : ∀ n : ℕ, ((f^[n] (⟨0, hzero⟩ : S) : S) : X) = (φ^[n] (0 : X)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg φ ih
  have hTend : Tendsto (fun n : ℕ => (φ^[n] (0 : X))) atTop (nhds u) := by
    have ht := (continuous_subtype_val.continuousAt.tendsto).comp (hf.tendsto_iterate_fixedPoint ⟨0, hzero⟩)
    change Tendsto (fun n : ℕ => ((f^[n] (⟨0, hzero⟩ : S) : S) : X)) atTop (nhds u) at ht
    simpa only [hIter] using ht
  exact ⟨u, huBall, hu, hEq, huNorm, huUnique, (fun x hx y hy => hres x y hx hy), hTend⟩

theorem capApproximationExponentialEstimate
    {X : Type u} {Z : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (A : X →L[ℝ] Z) (J : Z →L[ℝ] X) (N : X → Z)
    (M B r0 r C sigmaPrime gamma T0 : ℝ)
    (hJ : ‖J‖ ≤ M) (hB : 0 ≤ B) (hr : 0 < r) (hrr0 : r < r0)
    (hRI : ∀ z : Z, A (J z) = z) (hLI : ∀ x : X, J (A x) = x)
    (hN0 : N 0 = 0)
    (hN : ∀ x ∈ Metric.closedBall (0 : X) r0,
      ∀ y ∈ Metric.closedBall (0 : X) r0,
        ‖N x - N y‖ ≤ B * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hslope : 2 * M * B * r ≤ (1 / 2 : ℝ))
    (hC : 0 ≤ C) (hsigma : 0 < sigmaPrime ∧ sigmaPrime < gamma)
    (a : ℝ → X)
    (hentry : ∀ T : ℝ, T0 ≤ T → a T ∈ Metric.closedBall (0 : X) r)
    (hresidual : ∀ T : ℝ, T0 ≤ T →
      ‖A (a T) + N (a T)‖ ≤ C * Real.exp (-sigmaPrime * T)) :
    (∀ T : ℝ, T0 ≤ T →
      ‖a T‖ ≤ (2 * M * C) * Real.exp (-sigmaPrime * T)) ∧
    (∀ x ∈ Metric.closedBall (0 : X) r, A x + N x = 0 → x = 0) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg J) hJ
  have hzero : (0 : X) ∈ Metric.closedBall (0 : X) r := by
    simpa [Metric.mem_closedBall] using le_of_lt hr
  have hst (x : X) (hx : x ∈ Metric.closedBall (0 : X) r) :
      ‖x‖ ≤ 2 * M * ‖A x + N x‖ := by
    simpa [hN0] using residual_stability (0 : Z) A J N M B r0 r hJ hB hr hrr0 hLI hN hslope x 0 hx hzero
  constructor
  · intro T hT
    calc
      ‖a T‖ ≤ 2 * M * ‖A (a T) + N (a T)‖ := hst _ (hentry T hT)
      _ ≤ 2 * M * (C * Real.exp (-sigmaPrime * T)) :=
        mul_le_mul_of_nonneg_left (hresidual T hT) (by positivity)
      _ = (2 * M * C) * Real.exp (-sigmaPrime * T) := by ring
  · intro x hx hz
    have h := hst x hx
    rw [hz, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg x))

theorem contractionFixedPoint_parameter_comparison
    {A : Type u} [MetricSpace A] {q : ℝ≥0}
    {Φ Ψ : A → A} (hΦ : ContractingWith q Φ)
    {u v : A} (hu : IsFixedPt Φ u) (hv : IsFixedPt Ψ v) :
    dist u v ≤ dist (Φ v) (Ψ v) / (1 - (q : ℝ)) := by
  simpa only [hv.eq, dist_comm] using hΦ.dist_le_of_fixedPoint v hu

theorem continuous_contractionFixedPoint_family
    {P : Type w} {A : Type u} [TopologicalSpace P]
    [MetricSpace A] [Nonempty A] [CompleteSpace A]
    {q : ℝ≥0} (Φ : P → A → A)
    (hΦ : ∀ p, ContractingWith q (Φ p))
    (hpar : ∀ x : A, Continuous (fun p => Φ p x)) :
    Continuous (fun p => ContractingWith.fixedPoint (Φ p) (hΦ p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let x₀ := ContractingWith.fixedPoint (Φ p₀) (hΦ p₀)
  have hd : 0 < 1 - (q : ℝ) := (hΦ p₀).one_sub_K_pos
  have he : 0 < ε * (1 - (q : ℝ)) := mul_pos hε hd
  have hnear := (Metric.continuousAt_iff'.mp ((hpar x₀).continuousAt : ContinuousAt (fun p => Φ p x₀) p₀)) _ he
  filter_upwards [hnear] with p hp
  have hc := contractionFixedPoint_parameter_comparison (hΦ p)
    (hΦ p).fixedPoint_isFixedPt (hΦ p₀).fixedPoint_isFixedPt
  apply lt_of_le_of_lt hc
  apply (div_lt_iff₀ hd).2
  exact hp

theorem correction_data_values
    {X : Type u} {Z : Type v}
    [addX : NormedAddCommGroup X] [spaceX : NormedSpace ℝ X]
    [addZ : NormedAddCommGroup Z] [spaceZ : NormedSpace ℝ Z] :
    (@correctionMap X Z addX spaceX addZ spaceZ =
      fun (e : Z) (J : Z →L[ℝ] X) (N : X → Z) =>
        fun x : X => -J (e + N x)) ∧
    (@correctionIterate X Z addX spaceX addZ spaceZ =
      fun (e : Z) (J : Z →L[ℝ] X) (N : X → Z) =>
        fun n : ℕ => (@correctionMap X Z addX spaceX addZ spaceZ e J N)^[n] (0 : X)) := by
  exact ⟨rfl, rfl⟩

end KnotHolonomy.ProofExecution20261113.GluingQuantitativeNonlinearGeneric

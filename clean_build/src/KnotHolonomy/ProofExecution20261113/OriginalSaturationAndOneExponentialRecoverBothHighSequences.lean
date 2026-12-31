import KnotHolonomy.ProofExecution20261113.OriginalOneExponentialPreservesTheReadRelationAndBothCauchyLevels
import KnotHolonomy.ProofExecution20261113.OriginalACompactMovingCoefficientRecoversOneHighCauchySequence
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient

noncomputable section
open Set Filter Topology
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 46000000
set_option synthInstance.maxHeartbeats 900000

open OriginalOneExponentialPreservesTheReadRelationAndBothCauchyLevels
open OriginalACompactMovingCoefficientRecoversOneHighCauchySequence
open private recover_differences from
  KnotHolonomy.ProofExecution20261113.OriginalACompactMovingCoefficientRecoversOneHighCauchySequence

open private fredholm_with_injective_read from
  KnotHolonomy.ProofExecution20261113.OriginalTheWeightedSlotIsTheEntireCompactCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

universe u v w z yu ku

section Orbits

variable {E : Type u} {Y : Type ku} {V : Type yu} {W : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Saturation is needed only on solution orbits. -/
private theorem the_actual_two_rows_determine_one_saturated_equation.{zu}
    {C : Type zu}
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (read : E → C) (R : C → C → Prop) (Sol : C → Prop)
    (hSat : ∀ x, Sol x → ∀ y, R x y → Sol y)
    (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y)
    (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y)
    (Γ : E →L[ℝ] V) (π₂ : Y →L[ℝ] D)
    (hT : ∀ x, q (T x) = -Γ x)
    (hB : ∀ x, q (B x x) = 0)
    (hq : ∀ v, q (σ v) = v) (hπ : ∀ v, π₂ (σ v) = 0)
    (hinj : ∀ y, q y = 0 → π₂ y = 0 → y = 0)
    (hZero : ∀ x, Sol (read x) ↔ π₂ (T x + (1/2:ℝ) • B x x) = 0) :
    let Good := fun x => T x + (1/2:ℝ) • B x x = σ (-Γ x)
    (∀ x, Sol (read x) ↔ Good x) ∧
    (∀ x y, R (read x) (read y) → Good x → Good y) := by
  intro Good
  have heq (x : E) : Sol (read x) ↔ Good x := by
    rw [hZero]
    constructor
    · intro hz
      unfold Good
      apply sub_eq_zero.mp
      apply hinj
      · rw [map_sub, map_add, map_smul, hB, smul_zero, add_zero, hT, hq, sub_self]
      · rw [map_sub, hz, hπ, sub_zero]
    · intro h
      unfold Good at h
      exact (congrArg π₂ h).trans (hπ _)
  exact ⟨heq, fun x y h hx => (heq y).mp (hSat _ ((heq x).mpr hx) _ h)⟩

/-- No covariance of a nonzero value, no inner product and no dense skew
family. This also works for the full gauge with the extra real column. -/
private theorem the_zero_orbit_determines_every_pure_gauge_row.{zu}
    {C : Type zu}
    [CompleteSpace E]
    (read : E → C) (R : C → C → Prop)
    (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y)
    (σ : V →L[ℝ] Y) (Γ : E →L[ℝ] V)
    (hSat : ∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y))
    (d : W →L[ℝ] E) (H : W →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ))
    (hD : ∀ z, (H z (0,1)).1 = -d z)
    (hReal : ∀ z, R (read 0) (read (NormedSpace.exp (H z) (0,1)).1)) :
    ∀ z, T (d z) = σ (-Γ (d z)) := by
  intro z
  let p := fun t : ℝ => NormedSpace.exp (t • H z) (0,1)
  let a := fun t => (p t).1
  have hp₀ : p 0 = (0,1) := by simp [p, NormedSpace.exp_zero]
  have ha₀ : a 0 = 0 := congrArg Prod.fst hp₀
  have hp : HasDerivAt p (H z (p 0)) 0 := by
    have hd := (hasDerivAt_exp_smul_const' (H z) (0:ℝ)).clm_apply
      (hasDerivAt_const (0:ℝ) ((0:E),(1:ℝ)))
    refine hd.congr_deriv ?_
    change H z (p 0) + NormedSpace.exp ((0:ℝ) • H z) (0 : E × ℝ) = H z (p 0)
    rw [map_zero, add_zero]
  have ha : HasDerivAt a (-d z) 0 := by
    refine ((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt 0 hp).congr_deriv ?_
    change (H z (p 0)).1 = -d z
    rw [hp₀, hD]
  let L := T + σ.comp Γ
  have hident (t : ℝ) : L (a t) + (1/2:ℝ) • B (a t) (a t) = 0 := by
    have hr : R (read 0) (read (a t)) := by
      simpa only [map_smul] using hReal (t • z)
    have h := hSat 0 (a t) hr (by simp)
    rw [map_neg] at h
    change T (a t) + σ (Γ (a t)) + _ = 0
    rw [add_right_comm, h, neg_add_cancel]
  have hb := (B.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply ha
  have hl : HasDerivAt (fun t => L (a t) + (1/2:ℝ) • B (a t) (a t)) (L (-d z)) 0 := by
    refine ((L.hasFDerivAt.comp_hasDerivAt 0 ha).add
      (hb.const_smul (1/2:ℝ))).congr_deriv ?_
    change L (-d z) + (1/2:ℝ) • (B (-d z) (a 0) + B (a 0) (-d z)) = _
    simp [ha₀]
  have he : (fun t => L (a t) + (1/2:ℝ) • B (a t) (a t)) = fun _ : ℝ => (0 : Y) :=
    funext hident
  rw [he] at hl
  have hz := hl.unique (hasDerivAt_const (0 : ℝ) (0 : Y))
  rw [map_neg, neg_eq_zero] at hz
  change T (d z) + σ (Γ (d z)) = 0 at hz
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hz

/-- The second arrow is just two applications of the published quarter turn. -/
private theorem the_same_two_literal_quarter_turns_determine_both_high_rows.{zu}
    {C : Type zu}
    (read : E → C) (R : C → C → Prop)
    (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y)
    (σ : V →L[ℝ] Y) (Γ : E →L[ℝ] V)
    (hSat : ∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y))
    (hsym : ∀ u v, B u v = B v u)
    (ρ P : E →L[ℝ] E)
    (hρ : ∀ x, R (read x) (read (ρ x)))
    (hP : P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - ρ.comp ρ))
    (hPP : ∀ x, P (P x) = P x)
    (hBB : ∀ x, P x = 0 → B x x = 0)
    (y : E → E) (hy : ∀ x, P x = 0 → T (y x) = σ (-Γ x))
    (b : E) (hb : T b + (1/2:ℝ) • B b b = σ (-Γ b)) :
    let v := P b
    let h := b - v
    T v + B h v = σ (-Γ v) ∧
    T (h - y h) = -(1/2:ℝ) • B v v := by
  intro v h
  have hp : T (h+v) + (1/2:ℝ) • B (h+v) (h+v) = σ (-Γ (h+v)) := by
    rwa [show h+v = b from sub_add_cancel _ _]
  have hm : T (h-v) + (1/2:ℝ) • B (h-v) (h-v) = σ (-Γ (h-v)) := by
    have e : h-v = ρ (ρ b) := by
      change (b - P b) - P b = _
      rw [hP]
      change (b - (1/2:ℝ) • (b - ρ (ρ b))) - (1/2:ℝ) • (b - ρ (ρ b)) = _
      (module)
    rw [e]
    exact hSat _ _ (hρ (ρ b)) (hSat _ _ (hρ b) hb)
  have hPh : P h = 0 := by
    change P (b - P b) = 0
    rw [map_sub, hPP, sub_self]
  constructor
  · calc
      T v + B h v = (1/2:ℝ) •
          ((T (h+v) + (1/2:ℝ) • B (h+v) (h+v)) -
           (T (h-v) + (1/2:ℝ) • B (h-v) (h-v))) := by
        simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hsym v h]
        (module)
      _ = σ (-Γ v) := by rw [hp, hm]; simp only [map_neg, map_add, map_sub]; (module)
  · calc
      T (h - y h) = (1/2:ℝ) •
          ((T (h+v) + (1/2:ℝ) • B (h+v) (h+v)) +
           (T (h-v) + (1/2:ℝ) • B (h-v) (h-v))) - T (y h) - (1/2:ℝ) • B v v := by
        simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, hBB h hPh]
        (module)
      _ = -(1/2:ℝ) • B v v := by
        rw [hp, hm, hy h hPh]
        simp only [map_neg, map_add, map_sub]
        (module)

end Orbits

/-- The observation need only separate the kernel. In the first use it is
the physical low inclusion. In the second use it is the half-turn P. -/
private theorem the_same_fredholm_bound_works_for_any_observed_kernel
    {E : Type u} {Y : Type ku} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] Y) (hT : T.IsFredholm)
    (J : E →L[ℝ] F) (hker : ∀ x, J x = 0 → T x = 0 → x = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, ‖x‖ ≤ A * (‖T x‖ + ‖J x‖) := by
  let J' := T.prod J
  have hi : Function.Injective J' := by
    intro x y h
    have ht : T x = T y := congrArg Prod.fst h
    have hj : J x = J y := congrArg Prod.snd h
    apply sub_eq_zero.mp
    exact hker _ (by rw [map_sub, hj, sub_self]) (by rw [map_sub, ht, sub_self])
  obtain ⟨D, hD, hb⟩ := fredholm_with_injective_read T J' hT hi
  refine ⟨2 * D, by positivity, ?_⟩
  intro x
  refine (hb x).trans ?_
  have hle : ‖J' x‖ ≤ ‖T x‖ + ‖J x‖ := by
    change ‖(T x, J x)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have h : ‖T x‖ + ‖J' x‖ ≤ 2 * (‖T x‖ + ‖J x‖) := by
    linarith only [hle, norm_nonneg (J x)]
  exact (mul_le_mul_of_nonneg_left h hD.le).trans_eq (by ring)

theorem saturation_and_one_exponential_recover_both_high_sequences :
    ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {V : Type yu}
    {Y : Type ku}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] V)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∀ (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y) (σ : V →L[ℝ] Y),
    (∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y)) →
    (∀ n, T (a n) + (1/2:ℝ) • B (a n) (a n) = σ (-Γ (a n))) →
    (∀ u v, B u v = B v u) →
    ∀ ρ : E →L[ℝ] E, (∀ x, R (read x) (read (ρ x))) →
    P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - ρ.comp ρ) →
    (∀ x, P (P x) = P x) →
    (∀ x, P x = 0 → B x x = 0) →
    ∀ y : E → E, (∀ x, P x = 0 → T (y x) = σ (-Γ x)) →
    (∀ x, P x = 0 → P (y x) = 0) →
    ∀ P₀ : F →L[ℝ] F, (∀ x, ι (P x) = P₀ (ι x)) →
    T.IsFredholm → Function.Injective ι →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ C : F →L[ℝ] E →L[ℝ] Y, (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, B p = C (ι p)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      let v := fun n => P (r n)
      let h := fun n => r n - v n
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (v n) = Γ (P (a N + K (u n) (a N)))) ∧
      (∀ n, T (v n) + B (h n) (v n) = σ (-Γ (v n)) ∧
        T (h n - y (h n)) = -(1/2:ℝ) • B (v n) (v n)) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq v ∧ CauchySeq (fun n => h n - y (h n)) ∧
      CauchySeq (fun n => ι (y (h n))) := by
  intro E F Z X V Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    j ι K K₀ d G P Γ H hH hK hΓ Cg Cd Ck Cl pg pd pk pl hg hd hk hl
    Y' read R hReal a ha T B σ hSat hz hsym ρ hρ hP hPP hBB y hy hPy P₀ hp₀
    hT hi hker C hcomp hb
  obtain ⟨N,u,r,hR,he,haΓ,hj,hlow,hc⟩ :=
    one_exponential_preserves_the_read_relation_and_both_cauchy_levels
      j ι K K₀ d G P Γ H hH hK hΓ Cg Cd Ck Cl pg pd pk pl hg hd hk hl
      Y' read R hReal a ha
  refine ⟨N,u,r,?_⟩
  intro v h
  have rows (n : ℕ) : T (v n) + B (h n) (v n) = σ (-Γ (v n)) ∧
      T (h n - y (h n)) = -(1/2:ℝ) • B (v n) (v n) :=
    the_same_two_literal_quarter_turns_determine_both_high_rows
      read R T B σ Γ hSat hsym ρ P hρ hP hPP hBB y hy (r n)
      (hSat _ _ (hR n) (hz _))
  have hv : CauchySeq (fun n => ι (v n)) := by
    have hv' : (fun n => ι (v n)) = P₀ ∘ (fun n => ι (r n)) :=
      funext fun n => hp₀ (r n)
    rw [hv']
    exact P₀.uniformContinuous.comp_cauchySeq hlow
  have hh : CauchySeq (fun n => ι (h n)) := by
    let L : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - P₀
    have hh' : (fun n => ι (h n)) = L ∘ (fun n => ι (r n)) := by
      funext n
      exact (ι.map_sub (r n) (P (r n))).trans
        (congrArg (fun t => ι (r n) - t) (hp₀ (r n)))
    rw [hh']
    exact L.uniformContinuous.comp_cauchySeq hlow
  have hC : CauchySeq (fun n => B (h n)) := by
    have e : (fun n => B (h n)) = C ∘ (fun n => ι (h n)) :=
      funext fun n => hb (h n)
    rw [e]
    exact C.uniformContinuous.comp_cauchySeq hh
  have hKc (n : ℕ) : IsCompactOperator (B (h n)) := by
    rw [hb]
    exact hcomp _
  have ht : CauchySeq (fun n => T (v n) + B (h n) (v n)) := by
    have e : (fun n => T (v n) + B (h n) (v n)) = (-σ) ∘ (fun n => Γ (v n)) :=
      funext fun n => (rows n).1.trans (σ.map_neg _)
    rw [e]
    exact (-σ).uniformContinuous.comp_cauchySeq hc
  obtain ⟨A, hA, hbound⟩ :=
    the_same_fredholm_bound_works_for_any_observed_kernel T hT ι
      (fun x hx _ => hi (hx.trans (map_zero ι).symm))
  have hvH := a_compact_moving_coefficient_recovers_one_high_cauchy_sequence
    T ι hi A hA hbound (fun n => B (h n)) hKc hC v hv ht
  obtain ⟨v₀, hvl⟩ := cauchySeq_tendsto_of_complete hvH
  have hdif : CauchySeq (fun n => T (h n - y (h n))) := by
    have e : (fun n => T (h n - y (h n))) = fun n => -(1/2:ℝ) • B (v n) (v n) :=
      funext fun n => (rows n).2
    rw [e]
    have hc' : Continuous (fun x : E => -(1/2:ℝ) • B x x) :=
      continuous_const.smul (B.continuous.clm_apply continuous_id)
    exact ((hc'.tendsto v₀).comp hvl).cauchySeq
  have hp : CauchySeq (fun n => P (h n - y (h n))) := by
    have hz' : (fun n => P (h n - y (h n))) = fun _ : ℕ => (0 : E) := by
      funext n
      have he' : P (h n) = 0 := by
        change P (r n - P (r n)) = 0
        rw [map_sub, hPP, sub_self]
      rw [map_sub, he', hPy _ he', sub_zero]
    rw [hz']
    exact cauchySeq_const _
  obtain ⟨D', _, hD'⟩ := the_same_fredholm_bound_works_for_any_observed_kernel T hT P hker
  have hhH := recover_differences T P D' hD' (fun n => h n - y (h n)) hdif hp
  refine ⟨hR,he,haΓ,rows,hj,hlow,hvH,hhH,?_⟩
  obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hh
  obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete hhH
  have e : (fun n => ι (y (h n))) =
      fun n => ι (h n) - ι (h n - y (h n)) := by
    funext n
    rw [ι.map_sub (h n) (y (h n)), sub_sub_cancel]
  rw [e]
  exact (ha₀.sub ((ι.continuous.tendsto b₀).comp hb₀)).cauchySeq

private theorem checkedExpected :
  ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {V : Type yu}
    {Y : Type ku}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] V)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (Cg Cd Ck Cl : ℝ), 0 < Cg → 0 < Cd → 0 < Ck → 0 < Cl →
    (∀ v, ‖j (G v)‖ ≤ Cg * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ Cd * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ Ck * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ Cl * ‖j u‖) →
    ∀ (Y' : Type) (read : E → Y') (R : Y' → Y' → Prop),
    (∀ z x, R (read x) (read (NormedSpace.exp (H z) (x,1)).1)) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∀ (T : E →L[ℝ] Y) (B : E →L[ℝ] E →L[ℝ] Y) (σ : V →L[ℝ] Y),
    (∀ x y : E, R (read x) (read y) →
      T x + (1/2:ℝ) • B x x = σ (-Γ x) →
      T y + (1/2:ℝ) • B y y = σ (-Γ y)) →
    (∀ n, T (a n) + (1/2:ℝ) • B (a n) (a n) = σ (-Γ (a n))) →
    (∀ u v, B u v = B v u) →
    ∀ ρ : E →L[ℝ] E, (∀ x, R (read x) (read (ρ x))) →
    P = (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - ρ.comp ρ) →
    (∀ x, P (P x) = P x) →
    (∀ x, P x = 0 → B x x = 0) →
    ∀ y : E → E, (∀ x, P x = 0 → T (y x) = σ (-Γ x)) →
    (∀ x, P x = 0 → P (y x) = 0) →
    ∀ P₀ : F →L[ℝ] F, (∀ x, ι (P x) = P₀ (ι x)) →
    T.IsFredholm → Function.Injective ι →
    (∀ x, P x = 0 → T x = 0 → x = 0) →
    ∀ C : F →L[ℝ] E →L[ℝ] Y, (∀ b, IsCompactOperator (C b : E → Y)) →
    (∀ p, B p = C (ι p)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      let v := fun n => P (r n)
      let h := fun n => r n - v n
      (∀ n, R (read (a (n+N))) (read (r n))) ∧
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (v n) = Γ (P (a N + K (u n) (a N)))) ∧
      (∀ n, T (v n) + B (h n) (v n) = σ (-Γ (v n)) ∧
        T (h n - y (h n)) = -(1/2:ℝ) • B (v n) (v n)) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq v ∧ CauchySeq (fun n => h n - y (h n)) ∧
      CauchySeq (fun n => ι (y (h n))) := saturation_and_one_exponential_recover_both_high_sequences.{u,v,w,z,yu,ku}

end KnotHolonomy.ProofExecution20261113.OriginalSaturationAndOneExponentialRecoverBothHighSequences

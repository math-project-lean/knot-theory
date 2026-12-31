import Pro002V004.OriginalActualCutoffLocalSlot
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Filter Function
open Pro002V004.OriginalActualCutoffLocalSlot
open scoped Topology BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedCutAndTheTwoActualEndInversesRecoverTheSameNativeSource

section
variable {P : Type} [MeasurableSpace P] {μ : Measure P}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [MeasurableSpace P] in
/-- The bound is needed only on the sharp physical set. No measurable
structure on this set or on the height is needed to choose the sample. -/
private theorem chooseCut (h : P → ℝ) (B : Set P)
    (hB : ∃ b : ℝ, ∀ p ∈ B, h p ≤ b) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, p ∈ B ∨ h p < 3 → h p < (n : ℝ) + 2 := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨N, hN⟩ := exists_nat_gt (max b 3)
  refine ⟨N, ?_⟩
  intro n hn p hp
  have hp' : h p ≤ max b 3 := by
    rcases hp with hp | hp
    · exact le_max_of_le_left (hb p hp)
    · exact le_max_of_le_right hp.le
  have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  exact lt_trans (lt_of_lt_of_le (hp'.trans_lt hN) hcast)
    (lt_add_of_pos_right _ zero_lt_two)

/-- A single a.e. identity suffices for both ends and for their sharp
physical restriction. Only the two representatives at n and N enter. -/
private theorem differenceVanishes
    (value : X →L[ℝ] Lp F 2 μ) (h : P → ℝ) (B : Set P)
    (x : ℕ → X) (z : Lp F 2 μ) (κ : ℕ → P → ℝ)
    (hCut : ∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1)
    (hValue : ∀ n, ⇑(value (x n)) =ᵐ[μ] fun p => κ n p • z p)
    (N : ℕ)
    (hN : ∀ n ≥ N, ∀ p, p ∈ B ∨ h p < 3 → h p < (n : ℝ) + 2)
    (n : ℕ) (hn : N ≤ n) :
    ∀ᵐ p ∂μ, p ∈ B ∨ h p < 3 → value (x n - x N) p = 0 := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (value (x n)) (value (x N)),
    hValue n, hValue N] with p hsub hnval hNval
  intro hp
  change (value (x n) - value (x N)) p = value (x n) p - value (x N) p at hsub
  change value (x n) p = κ n p • z p at hnval
  change value (x N) p = κ N p • z p at hNval
  rw [hsub, hnval, hNval, hCut n p (hN n hn p hp),
    hCut N p (hN N le_rfl p hp), sub_self]

private theorem sharpRestrictionZero
    (value J : X →L[ℝ] Lp F 2 μ) (B : Set P)
    (hJ : ∀ x, (fun p => J x p) =ᵐ[μ] B.indicator (fun p => value x p))
    (v : X) (hv : ∀ᵐ p ∂μ, p ∈ B → value v p = 0) :
    J v = 0 := by
  apply Lp.ext
  refine (hJ v).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero F 2 μ).symm)
  filter_upwards [hv] with p hp
  change B.indicator (fun q => value v q) p = 0
  by_cases h : p ∈ B
  · rw [Set.indicator_of_mem h]
    exact hp h
  · exact Set.indicator_of_notMem h _

omit [MeasurableSpace P] in
/-- The source return uses the square of the actual cutoff. Below height
three we need no formula for either cutoff. -/
private theorem splitValue
    (h : P → ℝ) (χ : Bool → P → ℝ)
    (hEnds : ∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0)
    (p : P) (y : F) (hy : h p < 3 → y = 0) :
    y = χ true p ^ 2 • y + χ false p ^ 2 • y := by
  rcases lt_or_ge (h p) 3 with hp | hp
  · simp [hy hp]
  obtain ⟨e, he, he'⟩ := hEnds p hp
  cases e with
  | false =>
    change χ true p = 0 at he'
    simp [he, he']
  | true =>
    change χ false p = 0 at he'
    simp [he, he']

private theorem twoSourceReturns
    (value : X →L[ℝ] Lp F 2 μ) (hInject : Injective value)
    (h : P → ℝ) (χ : Bool → P → ℝ)
    (hEnds : ∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0)
    (v : X) (hv : ∀ᵐ p ∂μ, h p < 3 → value v p = 0)
    (u : Bool → X)
    (hu : ∀ e, ⇑(value (u e)) =ᵐ[μ] fun p => χ e p ^ 2 • value v p) :
    v = u true + u false := by
  apply hInject
  rw [map_add]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_add (value (u true)) (value (u false))).symm
  filter_upwards [hv, hu true, hu false] with p hp ht hf
  change value v p = value (u true) p + value (u false) p
  rw [ht, hf]
  exact splitValue h χ hEnds p (value v p) hp

section
variable {E Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- In the left row the sharp error is subtracted before applying
the inverse. The right row and compactness are not used here. -/
private theorem returnFromTarget
    (P₀ : X →L[ℝ] Lp F 2 μ)
    (Pi : E →L[ℝ] Y) (Ai : Y →L[ℝ] E)
    (sIn : X →L[ℝ] E) (sOut : E →L[ℝ] X)
    (tIn : Lp F 2 μ →L[ℝ] Y)
    (Jg : X →L[ℝ] Lp F 2 μ) (Dg : Lp F 2 μ →L[ℝ] Y)
    (hLeft : ∀ x, tIn (P₀ x) = Pi (sIn x) - Dg (Jg x))
    (hInv : Ai.comp Pi = ContinuousLinearMap.id ℝ E)
    (v : X) (hZero : Jg v = 0) :
    (sOut.comp (Ai.comp tIn)) (P₀ v) = sOut (sIn v) := by
  have hImage : tIn (P₀ v) = Pi (sIn v) := by
    rw [hLeft, hZero, map_zero, sub_zero]
  have hRestore : Ai (Pi (sIn v)) = sIn v := by
    exact congrArg (fun A : E →L[ℝ] E => A (sIn v)) hInv
  change sOut (Ai (tIn (P₀ v))) = _
  rw [hImage, hRestore]

end

/-- Summing continuous linear maps before passing to the limit fixes a
single operator on the entire target, including the eventual limit. -/
private theorem sumRecovers
    (P₀ : X →L[ℝ] Lp F 2 μ)
    (T : Bool → Lp F 2 μ →L[ℝ] X)
    (v : X) (u : Bool → X)
    (hv : v = u true + u false)
    (hT : ∀ e, T e (P₀ v) = u e) :
    v = (∑ e : Bool, T e) (P₀ v) := by
  rw [Fintype.sum_bool, add_apply, hT true, hT false]
  exact hv

private theorem anchoredIdentity
    (P₀ : X →L[ℝ] Lp F 2 μ)
    (R : Lp F 2 μ →L[ℝ] X) (a b : X)
    (h : b - a = R (P₀ (b - a))) :
    b = a + R (P₀ b - P₀ a) := by
  rw [← map_sub, ← h, add_comm a, sub_add_cancel]

/-- The fixed base point supplies an actual candidate in X. Thus the
limit argument needs only continuity of R, P₀ and value. -/
private theorem anchoredLimit
    (value P₀ : X →L[ℝ] Lp F 2 μ)
    (R : Lp F 2 μ →L[ℝ] X)
    (x : ℕ → X) (z f : Lp F 2 μ)
    (hP : Tendsto (fun n => P₀ (x n)) atTop (𝓝 f))
    (hV : Tendsto (fun n => value (x n)) atTop (𝓝 z))
    (N : ℕ)
    (hTail : ∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N))) :
    let w := x N + R (f - P₀ (x N))
    Tendsto x atTop (𝓝 w) ∧ P₀ w = f ∧ value w = z := by
  intro w
  have hd : Tendsto (fun n => P₀ (x n) - P₀ (x N)) atTop
      (𝓝 (f - P₀ (x N))) :=
    hP.sub tendsto_const_nhds
  have hR : Tendsto (fun n => R (P₀ (x n) - P₀ (x N))) atTop
      (𝓝 (R (f - P₀ (x N)))) :=
    (R.continuous.tendsto _).comp hd
  have hw : Tendsto (fun n => x N + R (P₀ (x n) - P₀ (x N))) atTop (𝓝 w) :=
    tendsto_const_nhds.add hR
  have hx : Tendsto x atTop (𝓝 w) := by
    apply hw.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hTail n hn).symm
  exact ⟨hx, tendsto_nhds_unique ((P₀.continuous.tendsto w).comp hx) hP,
    tendsto_nhds_unique ((value.continuous.tendsto w).comp hx) hV⟩

end

theorem one_fixed_cut_and_the_two_actual_end_inverses_recover_the_same_native_source :
    ∀ (P : Type) [MeasurableSpace P] (μ : Measure P),
      let F := EuclideanSpace ℝ (Fin 12)
      let H := Lp F 2 μ
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (value P₀ : X →L[ℝ] H), Injective value →
      ∀ (h : P → ℝ) (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
      ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
      ∀ (XL YL : Bool → Type)
        [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
        [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
        (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
        (sIn : ∀ e, X →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] X)
        (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
        (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
        (Jg : Bool → X →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
        (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
        (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
          (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
        (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
        let R := ∑ e : Bool, (sOut e).comp ((Ai e).comp (tIn e))
        ∀ (x : ℕ → X) (z f : H) (κ : ℕ → P → ℝ),
          (∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1) →
          (∀ n, ⇑(value (x n)) =ᵐ[μ] fun p => κ n p • z p) →
          Tendsto (fun n => P₀ (x n)) atTop (𝓝 f) →
          Tendsto (fun n => value (x n)) atTop (𝓝 z) →
          ∃ N : ℕ,
            let w := x N + R (f - P₀ (x N))
            (∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N))) ∧
            Tendsto x atTop (𝓝 w) ∧ P₀ w = f ∧ value w = z := by
  intro P _ μ F H X _ _ value P₀ hInject h B hB χ hEnds XL YL _ _ _ _
    Pi Ai sIn sOut tIn tOut readL readN Jg Jh Dg Dh rows hInv R
    x z f κ hCut hValue hP hV
  obtain ⟨N, hN⟩ := chooseCut h B hB
  have hTail : ∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N)) := by
    intro n hn
    apply anchoredIdentity P₀ R
    let v := x n - x N
    have hv : ∀ᵐ p ∂μ, p ∈ B ∨ h p < 3 → value v p = 0 :=
      differenceVanishes value h B x z κ hCut hValue N hN n hn
    have hBody : ∀ᵐ p ∂μ, p ∈ B → value v p = 0 := by
      filter_upwards [hv] with p hp
      exact fun hmem => hp (Or.inl hmem)
    have hLow : ∀ᵐ p ∂μ, h p < 3 → value v p = 0 := by
      filter_upwards [hv] with p hp
      exact fun hlt => hp (Or.inr hlt)
    let u : Bool → X := fun e => sOut e (sIn e v)
    have hu : ∀ e, ⇑(value (u e)) =ᵐ[μ] fun p => χ e p ^ 2 • value v p := by
      intro e
      exact (rows e).2.2.2.2.2.2.1 v
    have hSplit : v = u true + u false :=
      twoSourceReturns value hInject h χ hEnds v hLow u hu
    let T : Bool → H →L[ℝ] X := fun e => (sOut e).comp ((Ai e).comp (tIn e))
    have hT : ∀ e, T e (P₀ v) = u e := by
      intro e
      have hZero : Jg e v = 0 :=
        sharpRestrictionZero value (Jg e) B (rows e).1 v hBody
      exact returnFromTarget P₀ (Pi e) (Ai e) (sIn e) (sOut e)
        (tIn e) (Jg e) (Dg e) (rows e).2.2.2.2.2.2.2.2.1 (hInv e) v hZero
    exact sumRecovers P₀ T v u hSplit hT
  exact ⟨N, hTail, anchoredLimit value P₀ R x z f hP hV N hTail⟩

private theorem checkedExpected :
  ∀ (P : Type) [MeasurableSpace P] (μ : Measure P),
      let F := EuclideanSpace ℝ (Fin 12)
      let H := Lp F 2 μ
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (value P₀ : X →L[ℝ] H), Injective value →
      ∀ (h : P → ℝ) (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
      ∀ (χ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ e p = 1 ∧ χ (!e) p = 0) →
      ∀ (XL YL : Bool → Type)
        [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
        [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
        (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
        (sIn : ∀ e, X →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] X)
        (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
        (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
        (Jg : Bool → X →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
        (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
        (∀ e, LocalRows μ value P₀ (χ e) B (Pi e) (sIn e) (sOut e) (tIn e)
          (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
        (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
        let R := ∑ e : Bool, (sOut e).comp ((Ai e).comp (tIn e))
        ∀ (x : ℕ → X) (z f : H) (κ : ℕ → P → ℝ),
          (∀ (n : ℕ) (p : P), h p < (n : ℝ) + 2 → κ n p = 1) →
          (∀ n, ⇑(value (x n)) =ᵐ[μ] fun p => κ n p • z p) →
          Tendsto (fun n => P₀ (x n)) atTop (𝓝 f) →
          Tendsto (fun n => value (x n)) atTop (𝓝 z) →
          ∃ N : ℕ,
            let w := x N + R (f - P₀ (x N))
            (∀ n ≥ N, x n = x N + R (P₀ (x n) - P₀ (x N))) ∧
            Tendsto x atTop (𝓝 w) ∧ P₀ w = f ∧ value w = z := one_fixed_cut_and_the_two_actual_end_inverses_recover_the_same_native_source

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedCutAndTheTwoActualEndInversesRecoverTheSameNativeSource

import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition
import Mathlib.Logic.Function.Iterate

/-!
Finite period/inverse facts for the SAME original cap deck map. The positive
clock is the original meridian convention, not a new generator hypothesis.
These algebraic statements do not construct a topology, an action instance,
or a new chart. No faithful/free-action or primitive-character input occurs.
SOURCE-ONLY typed draft: actual elaboration and generated owners UNKNOWN.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function

namespace KnotHolonomy.ContractRevision20261114.ActualCapFilledPositiveDeckPeriod074
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceSubgroupDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Period divides n on EVERY complement-cover point; no base-fibre restriction.
The n=0 statement is just the zeroth iterate, so no positivity input is needed. -/
theorem capPositiveDeck_iterate_period (n : ℕ) :
    (capPositiveDeck x d n : CapCyclicComplementCover x d n →
      CapCyclicComplementCover x d n)^[n] = id := by
  let a : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) ⧸
      capCyclicSubgroup x d n :=
    ((capPositiveMeridianClass x d)⁻¹ :
      FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d))
  have ha : a ^ n = 1 := by
    change (((capPositiveMeridianClass x d)⁻¹ ^ n :
      FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
        FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) ⧸
          capCyclicSubgroup x d n) = 1
    apply (QuotientGroup.eq_one_iff _).2
    rw [capCyclicSubgroup_mem_iff, map_pow, map_inv, capLinkingCharacter_positive]
    change (n : ℤ) ∣ n • (-(1 : ℤ))
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    exact dvd_neg.mpr (dvd_refl (n : ℤ))
  have hiter (k : ℕ) (e : CapCyclicComplementCover x d n) :
      (capPositiveDeck x d n : CapCyclicComplementCover x d n →
        CapCyclicComplementCover x d n)^[k] e = a ^ k • e := by
    induction k generalizing e with
    | zero => simp only [Function.iterate_zero_apply, pow_zero, one_smul]
    | succ k ih =>
        rw [Function.iterate_succ_apply, ih]
        change a ^ k • (a • e) = a ^ (k + 1) • e
        rw [pow_succ, mul_smul]
  funext e
  rw [hiter, ha, one_smul] <;> rfl

/-- Literal inverse on the full carrier, including the fixed axis.
This supplies both inverse identities without adding continuity assumptions. -/
theorem capFilledPositiveDeck_inverse (n : ℕ) :
    LeftInverse (Sum.map (capPositiveDeck x d n).symm id)
        (capFilledPositiveDeck x d n) ∧
      RightInverse (Sum.map (capPositiveDeck x d n).symm id)
        (capFilledPositiveDeck x d n) := by
  constructor
  · intro z
    cases z with
    | inl e => exact congrArg Sum.inl ((capPositiveDeck x d n).symm_apply_apply e)
    | inr p => rfl
  · intro z
    cases z with
    | inl e => exact congrArg Sum.inl ((capPositiveDeck x d n).apply_symm_apply e)
    | inr p => rfl

/-- The actual filled positive deck has n-th iterate id, with the axis fixed.
This is not a claim of exact order n, faithfulness, or a free filled action. -/
theorem capFilledPositiveDeck_iterate_period (n : ℕ) :
    (capFilledPositiveDeck x d n)^[n] = id := by
  have hinl (k : ℕ) (e : CapCyclicComplementCover x d n) :
      (capFilledPositiveDeck x d n)^[k] (Sum.inl e) =
        Sum.inl ((capPositiveDeck x d n : CapCyclicComplementCover x d n →
          CapCyclicComplementCover x d n)^[k] e) := by
    induction k generalizing e with
    | zero => rfl
    | succ k ih =>
        change (capFilledPositiveDeck x d n)^[k]
          (capFilledPositiveDeck x d n (Sum.inl e)) = _
        change (capFilledPositiveDeck x d n)^[k]
          (Sum.inl (capPositiveDeck x d n e)) = _
        rw [ih] <;> rfl
  funext z
  cases z with
  | inl e =>
      rw [hinl]
      exact congrArg Sum.inl (congrFun (capPositiveDeck_iterate_period x d n) e)
  | inr p =>
      exact Function.iterate_fixed (capFilledPositiveDeck_axis x d n p) n

end KnotHolonomy.ContractRevision20261114.ActualCapFilledPositiveDeckPeriod074

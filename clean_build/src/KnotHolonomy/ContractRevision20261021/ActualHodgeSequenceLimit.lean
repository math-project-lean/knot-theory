import KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
import KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit

/-!
SOURCE ONLY. One actual alternating-core sequence has one Cauchy Hodge
image in the NEW complete finite jet space. The image limit remains in
the literal alternating-core closure. A comparison of two such sequences
proves independence from the chosen approximation, including all jets.

The only old helpers used here are abstract normed-space Cauchy and limit
inequalities. They carry no old coefficient vector or geometric witness.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualHodgeSequenceLimit
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.ContractRevision20261020.NativeLinearSequenceLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance hodgeSequenceMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem hodgeCoreJet_cauchy (k : ℕ) (a : ℕ → TwoFormCore S k)
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u)) :
    CauchySeq (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n))) :=
  nativeLinearSequence_cauchy
    (fun n => twoFormCoreJet S k (a n))
    (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)))
    u ha ((k + 1 : ℕ) : ℝ≥0∞) (by simp)
    (fun n m => hodgeCoreJet_difference_norm_bound S hS k (a n) (a m))

theorem hodgeCoreJet_sequence_limit (k : ℕ) (u : TwoFormSobolev S k)
    (a : ℕ → TwoFormCore S k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u.val)) :
    ∃ v : TwoFormSobolev S k,
      Tendsto (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)))
        atTop (𝓝 v.val) ∧
      ‖v.val‖ₑ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ‖u.val‖ₑ := by
  let output := fun n => hodgeTwoFormCore S hS k (a n)
  let seq := fun n => twoFormCoreJet S k (output n)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (hodgeCoreJet_cauchy S hS k a u.val ha)
  have hmem : v ∈ twoFormSobolevSubmodule S k := by
    change v ∈ closure (Set.range (twoFormCoreJet S k))
    apply isClosed_closure.mem_of_tendsto hv
    exact Eventually.of_forall
      (fun n => subset_closure (mem_range_self (output n)))
  refine ⟨⟨v, hmem⟩, hv, ?_⟩
  exact nativeLinearSequence_limit_norm
    (fun n => twoFormCoreJet S k (a n)) seq u.val v ha hv
    ((k + 1 : ℕ) : ℝ≥0∞) (by simp)
    (fun n => hodgeCoreJet_norm_bound S hS k (a n))

/-- Two arbitrary alternating-core sequences approximating the same
input have the same Hodge limit. No sequence is chosen after a chart,
component, test function, or physical representative has been fixed. -/
theorem hodgeCoreJet_limit_unique (k : ℕ)
    (a b : ℕ → TwoFormCore S k)
    (u v w : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 2 k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u))
    (hb : Tendsto (fun n => twoFormCoreJet S k (b n)) atTop (𝓝 u))
    (hav : Tendsto (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)))
      atTop (𝓝 v))
    (hbw : Tendsto (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (b n)))
      atTop (𝓝 w)) : v = w := by
  have hbound := nativeLinearSequence_limit_norm
    (fun n => twoFormCoreJet S k (a n) - twoFormCoreJet S k (b n))
    (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)) -
      twoFormCoreJet S k (hodgeTwoFormCore S hS k (b n)))
    (u - u) (v - w) (ha.sub hb) (hav.sub hbw)
    ((k + 1 : ℕ) : ℝ≥0∞) (by simp)
    (fun n => hodgeCoreJet_difference_norm_bound S hS k (a n) (b n))
  have hzero : ‖v - w‖ₑ = 0 := le_antisymm (by simpa using hbound) bot_le
  exact sub_eq_zero.mp (enorm_eq_zero.mp hzero)

#print axioms hodgeCoreJet_cauchy
#print axioms hodgeCoreJet_sequence_limit
#print axioms hodgeCoreJet_limit_unique
end KnotHolonomy.ContractRevision20261021.ActualHodgeSequenceLimit

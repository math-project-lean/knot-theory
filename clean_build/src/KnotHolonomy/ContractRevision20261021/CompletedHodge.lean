import KnotHolonomy.ContractRevision20261021.ActualHodgeSequenceLimit

/-!
SOURCE ONLY. A bounded real-linear Hodge map on the literal closure of
the actual alternating NEW two-form core. One whole-core sequence defines
the value, and the previous difference estimate proves that every other
whole-core sequence has that same image limit. Addition and scalar
multiplication use sums and scalar multiples of those same sequences.

The map is not asserted on the whole arbitrary rank-two tensor carrier.
Its physical NEW zero-jet identification and its self-dual target map are
separate subsequent statements, not premises of this construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CompletedHodge
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.ContractRevision20261021.ActualHodgeSequenceLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance completedHodgeMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- A whole-core sequence, selected from the actual alternating closure
before all jets, charts, test functions, or physical representatives. -/
def chosenTwoFormCoreSequence (k : ℕ) (u : TwoFormSobolev S k) : ℕ → TwoFormCore S k :=
  Classical.choose (twoFormSobolev_core_sequence S k u)

theorem chosenTwoFormCoreSequence_tendsto (k : ℕ) (u : TwoFormSobolev S k) :
    Tendsto (fun n => twoFormCoreJet S k (chosenTwoFormCoreSequence S k u n))
      atTop (𝓝 u.val) :=
  Classical.choose_spec (twoFormSobolev_core_sequence S k u)

def completedHodgeValue (k : ℕ) (u : TwoFormSobolev S k) : TwoFormSobolev S k :=
  Classical.choose (hodgeCoreJet_sequence_limit S hS k u
    (chosenTwoFormCoreSequence S k u) (chosenTwoFormCoreSequence_tendsto S k u))

theorem completedHodgeValue_selected_tendsto (k : ℕ) (u : TwoFormSobolev S k) :
    Tendsto (fun n => twoFormCoreJet S k
      (hodgeTwoFormCore S hS k (chosenTwoFormCoreSequence S k u n)))
      atTop (𝓝 (completedHodgeValue S hS k u).val) :=
  (Classical.choose_spec (hodgeCoreJet_sequence_limit S hS k u
    (chosenTwoFormCoreSequence S k u) (chosenTwoFormCoreSequence_tendsto S k u))).1

theorem completedHodgeValue_enorm_bound (k : ℕ) (u : TwoFormSobolev S k) :
    ‖(completedHodgeValue S hS k u).val‖ₑ ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ‖u.val‖ₑ :=
  (Classical.choose_spec (hodgeCoreJet_sequence_limit S hS k u
    (chosenTwoFormCoreSequence S k u) (chosenTwoFormCoreSequence_tendsto S k u))).2

/-- The same limit is obtained from every genuine alternating-core
approximation of the input. This explicitly discharges the choice of
sequence made in completedHodgeValue. -/
theorem completedHodgeValue_tendsto (k : ℕ) (u : TwoFormSobolev S k)
    (a : ℕ → TwoFormCore S k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u.val)) :
    Tendsto (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)))
      atTop (𝓝 (completedHodgeValue S hS k u).val) := by
  obtain ⟨v, hv, _⟩ := hodgeCoreJet_sequence_limit S hS k u a ha
  have he : v.val = (completedHodgeValue S hS k u).val :=
    hodgeCoreJet_limit_unique S hS k a (chosenTwoFormCoreSequence S k u)
      u.val v.val (completedHodgeValue S hS k u).val ha
      (chosenTwoFormCoreSequence_tendsto S k u) hv
      (completedHodgeValue_selected_tendsto S hS k u)
  simpa only [he] using hv

theorem completedHodgeValue_add (k : ℕ) (u v : TwoFormSobolev S k) :
    completedHodgeValue S hS k (u + v) =
      completedHodgeValue S hS k u + completedHodgeValue S hS k v := by
  let a := chosenTwoFormCoreSequence S k u
  let b := chosenTwoFormCoreSequence S k v
  have hinput : Tendsto (fun n => twoFormCoreJet S k (twoFormCoreAdd S k (a n) (b n)))
      atTop (𝓝 (u + v).val) := by
    simpa only [twoFormCoreJet_add, Submodule.coe_add, a, b] using
      (chosenTwoFormCoreSequence_tendsto S k u).add
        (chosenTwoFormCoreSequence_tendsto S k v)
  have houtput : Tendsto
      (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k
        (twoFormCoreAdd S k (a n) (b n))))
      atTop (𝓝 ((completedHodgeValue S hS k u).val +
        (completedHodgeValue S hS k v).val)) := by
    simpa only [hodgeCoreJet_add] using
      (completedHodgeValue_selected_tendsto S hS k u).add
        (completedHodgeValue_selected_tendsto S hS k v)
  apply Subtype.ext
  exact tendsto_nhds_unique
    (completedHodgeValue_tendsto S hS k (u + v)
      (fun n => twoFormCoreAdd S k (a n) (b n)) hinput) houtput

theorem completedHodgeValue_smul (k : ℕ) (c : ℝ) (u : TwoFormSobolev S k) :
    completedHodgeValue S hS k (c • u) = c • completedHodgeValue S hS k u := by
  let a := chosenTwoFormCoreSequence S k u
  have hinput : Tendsto (fun n => twoFormCoreJet S k (twoFormCoreSmul S k c (a n)))
      atTop (𝓝 (c • u).val) := by
    simpa only [twoFormCoreJet_smul, Submodule.coe_smul, a] using
      (chosenTwoFormCoreSequence_tendsto S k u).const_smul c
  have houtput : Tendsto
      (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k
        (twoFormCoreSmul S k c (a n))))
      atTop (𝓝 (c • (completedHodgeValue S hS k u).val)) := by
    simpa only [hodgeCoreJet_smul] using
      (completedHodgeValue_selected_tendsto S hS k u).const_smul c
  apply Subtype.ext
  exact tendsto_nhds_unique
    (completedHodgeValue_tendsto S hS k (c • u)
      (fun n => twoFormCoreSmul S k c (a n)) hinput) houtput

def completedHodgeLinearMap (k : ℕ) : TwoFormSobolev S k →ₗ[ℝ] TwoFormSobolev S k where
  toFun := completedHodgeValue S hS k
  map_add' := completedHodgeValue_add S hS k
  map_smul' := completedHodgeValue_smul S hS k

theorem completedHodgeValue_norm_bound (k : ℕ) (u : TwoFormSobolev S k) :
    ‖completedHodgeValue S hS k u‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖u‖ := by
  change ‖(completedHodgeValue S hS k u).val‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖u.val‖
  have h := ENNReal.toReal_mono (by finiteness)
    (completedHodgeValue_enorm_bound S hS k u)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_enorm] using h

/-- The completed map uses the inherited NEW full finite-jet norm on
the actual alternating-core closure. -/
def completedHodge (k : ℕ) : TwoFormSobolev S k →L[ℝ] TwoFormSobolev S k :=
  (completedHodgeLinearMap S hS k).mkContinuous ((k + 1 : ℕ) : ℝ)
    (completedHodgeValue_norm_bound S hS k)

theorem completedHodge_of_core (k : ℕ) (a : TwoFormCore S k) :
    completedHodge S hS k (twoFormCoreInclusion S k a) =
      twoFormCoreInclusion S k (hodgeTwoFormCore S hS k a) := by
  apply Subtype.ext
  exact tendsto_nhds_unique
    (completedHodgeValue_tendsto S hS k (twoFormCoreInclusion S k a)
      (fun _ => a) tendsto_const_nhds) tendsto_const_nhds

/-- Every whole-core sequence gives the value of the same completed
continuous linear map, not merely the selected sequence used to define it. -/
theorem completedHodge_of_core_sequence (k : ℕ) (u : TwoFormSobolev S k)
    (a : ℕ → TwoFormCore S k)
    (ha : Tendsto (fun n => twoFormCoreJet S k (a n)) atTop (𝓝 u.val)) :
    Tendsto (fun n => twoFormCoreJet S k (hodgeTwoFormCore S hS k (a n)))
      atTop (𝓝 (completedHodge S hS k u).val) :=
  completedHodgeValue_tendsto S hS k u a ha

#print axioms chosenTwoFormCoreSequence_tendsto
#print axioms completedHodgeValue_tendsto
#print axioms completedHodgeValue_add
#print axioms completedHodgeValue_smul
#print axioms completedHodgeValue_norm_bound
#print axioms completedHodge
#print axioms completedHodge_of_core
#print axioms completedHodge_of_core_sequence
end KnotHolonomy.ContractRevision20261021.CompletedHodge

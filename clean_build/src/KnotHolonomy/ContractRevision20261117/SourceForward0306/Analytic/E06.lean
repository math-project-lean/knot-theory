import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Commutation

/-! Production approximant family for fixed E06. The same functions are the
future L2/finite-Sobolev convergence targets. No convergence assertion or
E03 carrier identification is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifierApproximation
open NativeCompactTestStages NativeMollifiers

def approximationRadius (margin : ℝ) (n : ℕ) : ℝ := margin / ((n : ℝ) + 1)

theorem approximationRadius_pos (margin : ℝ) (hm : 0 < margin) (n : ℕ) :
    0 < approximationRadius margin n := by unfold approximationRadius; positivity

theorem approximationRadius_le (margin : ℝ) (hm : 0 < margin) (n : ℕ) :
    approximationRadius margin n ≤ margin := by
  unfold approximationRadius
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Actual smooth approximants on a prescribed chart margin. -/
def stageApproximation (d r : ℕ) (margin : ℝ) (hm : 0 < margin)
    (K L : Set (NativeE d)) (f : testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, margin ≤ ‖x-z‖) (n : ℕ) : testStage d r L :=
  smoothStage d r (approximationRadius margin n) (approximationRadius_pos margin hm n)
    K L f (fun x hx z hz => (approximationRadius_le margin hm n).trans (hmargin x hx z hz))

theorem stageApproximation_value (d r : ℕ) (margin : ℝ) (hm : 0 < margin)
    (K L : Set (NativeE d)) (f : testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, margin ≤ ‖x-z‖) (n : ℕ) (x : NativeE d) :
    (stageApproximation d r margin hm K L f hmargin n).val x =
      smoothTest d r (approximationRadius margin n) (approximationRadius_pos margin hm n) f x := rfl

/-- Every finite derivative requested by the Sobolev slot remains supported
inside the SAME margin. Its N+length bound is the actual E05 bound. -/
def finiteSlotApproximation (d r : ℕ) (margin : ℝ) (hm : 0 < margin)
    (K L : Set (NativeE d)) (hL : IsCompact L) (f : testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, margin ≤ ‖x-z‖)
    (vs : List (NativeE d)) (n : ℕ) : testStage d r L :=
  repeatedDirectionalStage d r L hL vs (stageApproximation d r margin hm K L f hmargin n)

theorem finiteSlotApproximation_budget (d r : ℕ) (margin : ℝ) (hm : 0 < margin)
    (K L : Set (NativeE d)) (hL : IsCompact L) (f : testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, margin ≤ ‖x-z‖)
    (vs : List (NativeE d)) (n N : ℕ) :
    jetMax N (finiteSlotApproximation d r margin hm K L hL f hmargin vs n) ≤
      (vs.map (fun v => ‖v‖)).prod *
        jetMax (N+vs.length) (stageApproximation d r margin hm K L f hmargin n) :=
  repeatedDirectionalStage_bound d r L hL vs _ N

#print axioms stageApproximation
#print axioms finiteSlotApproximation_budget
end NativeMollifierApproximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306

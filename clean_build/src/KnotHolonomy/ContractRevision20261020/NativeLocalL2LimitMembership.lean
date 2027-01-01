import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits

/-! The local L² class of the limit is a consequence of actual L² convergence,
not an assumption attached to the prospective weak derivative witness. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

theorem nativeLocallyL2_of_eLpNorm_sub_tendsto
    (U : Set (Model n)) (sequence : ℕ → Model n → ℝ) (limit : Model n → ℝ)
    (hsequence : ∀ N, LocallyL2 U (sequence N))
    (hconv : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (sequence N - limit) 2 (volume.restrict C)) atTop (𝓝 0)) :
    LocallyL2 U limit := by
  intro C hC hCU
  have hsmall : ∀ᶠ N : ℕ in atTop,
      eLpNorm (sequence N - limit) 2 (volume.restrict C) < 1 :=
    (tendsto_order.mp (hconv C hC hCU)).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := hsmall.exists
  have hdiff : MemLp (sequence N - limit) 2 (volume.restrict C) :=
    hN.trans (by simp : (1 : ℝ≥0∞) < ⊤)
  rw [show limit = sequence N - (sequence N - limit) by abel]
  exact (hsequence N C hC hCU).sub hdiff

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

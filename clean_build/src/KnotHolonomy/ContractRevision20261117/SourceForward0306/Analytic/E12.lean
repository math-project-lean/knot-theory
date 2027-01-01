import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10Bounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets

/-- The matrix field has only the requested finite regularity m. Compact
finite derivative constants are produced, never received as a desired bound. -/
theorem finiteMatrixJetBound (d r s m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hP : ContDiffOn ℝ m P U) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n P U x‖ ≤ C := by
  have hb : ∀ n : Fin (m + 1), ∃ C : ℝ, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n.val P U x‖ ≤ C := by
    intro n
    exact hK.exists_bound_of_continuousOn
      ((hP.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.le_of_lt_succ n.isLt) hU.uniqueDiffOn).mono hKU)
  choose C hC using hb
  let S : ℝ := ∑ n : Fin (m + 1), |C n|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ => abs_nonneg (C n))
  refine ⟨S + 1, by linarith, ?_⟩
  intro n hn x hx
  let a : Fin (m + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have ha : |C a| ≤ S :=
    Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ a)
  have hh := hC a x hx
  have hca := le_abs_self (C a)
  change ‖iteratedFDerivWithin ℝ n P U x‖ ≤ C a at hh
  linarith

theorem finiteMatrixLeibnizBound (d r s m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hP : ContDiffOn ℝ m P U) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m, ∀ x ∈ K,
      ∀ f : NativeE d → NativeE r, ContDiffOn ℝ m f U →
      ‖iteratedFDerivWithin ℝ n (fun y => P y (f y)) U x‖ ≤
        C * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ (n - j) f U x‖ := by
  obtain ⟨C, hC, hbound⟩ := finiteMatrixJetBound d r s m U K hU hK hKU P hP
  refine ⟨C, hC, ?_⟩
  intro n hn x hx f hf
  have hraw := norm_iteratedFDerivWithin_clm_apply hP hf hU.uniqueDiffOn
    (hKU hx) (n := n) (by exact_mod_cast hn)
  apply hraw.trans
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C *
        ‖iteratedFDerivWithin ℝ (n - j) f U x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hbound j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn) x hx
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem finiteMatrixDifferenceBound (d r s m : ℕ) (U K : Set (NativeE d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (P : NativeE d → NativeE r →L[ℝ] NativeE s)
    (hP : ContDiffOn ℝ m P U) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ m, ∀ x ∈ K,
      ∀ f g : NativeE d → NativeE r,
      ContDiffOn ℝ m f U → ContDiffOn ℝ m g U →
      ‖iteratedFDerivWithin ℝ n (fun y => P y (f y) - P y (g y)) U x‖ ≤
        C * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ (n - j) (fun y => f y - g y) U x‖ := by
  obtain ⟨C, hC, hbound⟩ := finiteMatrixLeibnizBound d r s m U K hU hK hKU P hP
  refine ⟨C, hC, ?_⟩
  intro n hn x hx f g hf hg
  have h := hbound n hn x hx (fun y => f y - g y) (hf.sub hg)
  simpa only [map_sub] using h

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteMatrixJetBound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteMatrixLeibnizBound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.finiteMatrixDifferenceBound

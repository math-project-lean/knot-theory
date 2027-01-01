import FourierWeightedReal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace P038.FourierCompletionEnergy

private def reverseWordEquiv (d n : ℕ) : (Fin n → Fin d) ≃ (Fin n → Fin d) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp

theorem tensorWeakBlock_sum_norm_sq (d r n : ℕ) (c : TensorCoefficientHilbert d r n) :
    (∑ a : Fin n → Fin d, ‖tensorWeakBlockCLM d r n a c‖^2) = ‖c‖^2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  change (∑ a : Fin n → Fin d, ∑ j : Fin r, ‖c (fun i => a i.rev,j)‖^2) =
    ∑ v : (Fin n → Fin d) × Fin r, ‖c v‖^2
  rw [Fintype.sum_prod_type]
  exact (reverseWordEquiv d n).sum_comp (fun a => ∑ j : Fin r, ‖c (a,j)‖^2)

theorem tensorWeakBlockL2_sum_norm_sq (d r n : ℕ)
    (v : Lp (TensorCoefficientHilbert d r n) 2 (volume : Measure (NativeE d))) :
    (∑ a : Fin n → Fin d,
      ‖(tensorWeakBlockCLM d r n a).compLpL 2 volume v‖^2) = ‖v‖^2 := by
  simp_rw [FourierCoefficientMap.lp_norm_sq_eq_integral volume]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    have h : ∀ a : Fin n → Fin d,
        (fun x : NativeE d => (tensorWeakBlockCLM d r n a).compLpL 2 volume v x) =ᵐ[volume]
          (fun x => tensorWeakBlockCLM d r n a (v x)) :=
      fun a => (tensorWeakBlockCLM d r n a).coeFn_compLpL v
    filter_upwards [ae_all_iff.2 h] with x hx
    simp_rw [hx]
    exact tensorWeakBlock_sum_norm_sq d r n (v x)
  · intro a ha
    exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable ((tensorWeakBlockCLM d r n a).compLpL 2 volume v))).1
      (Lp.memLp _)

/-- Ordered weak-slot energy is exactly the original finite tensor graph energy. -/
theorem completedWeakJet_energy (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    (∑ a : JetIndex d m, ‖(completedWeakJet d r m u).slot a‖^2) =
      ∑ n : Fin (m+1), ‖completedGraphJets d r m u n‖^2 := by
  change (∑ a : JetIndex d m, ‖completedWeakSlot d r m a u‖^2) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro n hn
  change (∑ a : Fin n.val → Fin d,
    ‖(tensorWeakBlockCLM d r n.val a).compLpL 2 volume (completedGraphJets d r m u n)‖^2) = _
  exact tensorWeakBlockL2_sum_norm_sq d r n.val _

theorem completedWeakJet_energy_bounds (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    ‖u‖^2 ≤ (∑ a : JetIndex d m, ‖(completedWeakJet d r m u).slot a‖^2) ∧
      (∑ a : JetIndex d m, ‖(completedWeakJet d r m u).slot a‖^2) ≤ (m+1 : ℕ)*‖u‖^2 := by
  rw [completedWeakJet_energy,← completedGraphJets_norm d r m u]
  exact ⟨matrixJetTarget_norm_sq_le_sum d r m _,matrixJetTarget_sum_le_norm_sq d r m _⟩

end P038.FourierCompletionEnergy

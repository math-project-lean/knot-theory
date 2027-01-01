import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01TaylorLocal
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem finiteTaylorSeries_congr_jets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (N : ℕ) {f g : E → F}
    {P Q : E → FormalMultilinearSeries ℝ E F}
    (hf : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) f P S)
    (hfg : EqOn g f S) (hPQ : ∀ m ≤ N, ∀ x ∈ S, Q x m = P x m) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) g Q S := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [hPQ 0 (Nat.zero_le _) x hx, hf.zero_eq x hx, hfg hx]
  · intro m hm x hx
    have hmN : m < N := by exact_mod_cast hm
    have hm1 : m.succ ≤ N := Nat.succ_le_of_lt hmN
    rw [hPQ m.succ hm1 x hx]
    exact (hf.fderivWithin m hm x hx).congr
      (fun y hy => hPQ m (Nat.le_of_lt hmN) y hy)
      (hPQ m (Nat.le_of_lt hmN) x hx)
  · intro m hm
    have hmN : m ≤ N := by exact_mod_cast hm
    exact (hf.cont m hm).congr (fun x hx => hPQ m hmN x hx)

theorem taylorSeries_const_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {n : WithTop ℕ∞} {f : E → F}
    {P : E → FormalMultilinearSeries ℝ E F}
    (hf : HasFTaylorSeriesUpToOn n f P S) (a : ℝ) :
    HasFTaylorSeriesUpToOn n (fun x => a • f x) (fun x k => a • P x k) S := by
  have h := HasFTaylorSeriesUpToOn.continuousLinearMap_comp
    (a • ContinuousLinearMap.id ℝ F) hf
  convert h using 1
  · rfl

#print axioms finiteTaylorSeries_congr_jets
#print axioms taylorSeries_const_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

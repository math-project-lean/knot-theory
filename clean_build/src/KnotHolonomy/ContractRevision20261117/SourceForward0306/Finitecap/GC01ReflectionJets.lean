import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReflectionWeights
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem multilinear_selected_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (s : Finset (Fin m)) (a : ℝ) (u w : Fin m → E) :
    f (s.piecewise (fun i => a • u i) w) = a ^ s.card • f (s.piecewise u w) := by
  classical
  have heq : s.piecewise (fun i => a • u i) w =
      (fun i => (if i ∈ s then a else 1) • s.piecewise u w i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise,hi]
  rw [heq, f.map_smul_univ]
  congr 1
  simp [Finset.prod_ite]

/-- Every mixed normal/tangential jet up to order N is reproduced by the
actual finite reflection weights, not merely the pure normal derivatives. -/
theorem reflectionWeights_multilinear_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N m : ℕ) (hm : m ≤ N)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (u w : Fin m → E) :
    (∑ j : Fin (N+1), reflectionWeights N j •
      f (fun i => reflectionNode N j • u i + w i)) = f (u+w) := by
  classical
  have hexp (j : Fin (N+1)) :
      f (fun i => reflectionNode N j • u i + w i) =
      ∑ s : Finset (Fin m), (reflectionNode N j) ^ s.card • f (s.piecewise u w) := by
    rw [show (fun i => reflectionNode N j • u i + w i) =
      (fun i => reflectionNode N j • u i) + w from rfl, f.map_add_univ]
    exact Finset.sum_congr rfl (fun s _ => multilinear_selected_smul f s _ u w)
  simp_rw [hexp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, f.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.card < N+1 := lt_of_le_of_lt
    (le_trans (Finset.card_le_univ s) (by simpa using hm)) (Nat.lt_succ_self N)
  rw [← Finset.sum_smul, reflectionWeights_moments N ⟨s.card,hs⟩, one_smul]

#print axioms multilinear_selected_smul
#print axioms reflectionWeights_multilinear_jet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06ClassicalReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

/-- Explicit order adapter: weak_step appends the newest direction, while
stock iteratedFDeriv places the newest direction first. No covariant
symmetry or curvature cancellation is asserted. -/
def reverseBasisTuple (d n : ℕ) (a : Fin n → Fin d) : Fin n → NativeE d :=
  fun i => EuclideanSpace.basisFun (Fin d) ℝ (a i.rev)

theorem reverseBasisTuple_snoc (d n : ℕ) (a : Fin n → Fin d) (j : Fin d) :
    reverseBasisTuple d (n+1) (Fin.snoc a j) =
      Fin.cons (EuclideanSpace.basisFun (Fin d) ℝ j) (reverseBasisTuple d n a) := by
  funext i
  simp only [reverseBasisTuple,Fin.snoc_rev]
  exact Fin.cases rfl (fun _ => rfl) i

theorem fderiv_reverseJetCoefficient (d r n : ℕ) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ ∞ f) (a : Fin n → Fin d) (j : Fin d) (x : NativeE d) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (reverseBasisTuple d n a)) x
      (EuclideanSpace.basisFun (Fin d) ℝ j) =
      iteratedFDeriv ℝ (n+1) f x (reverseBasisTuple d (n+1) (Fin.snoc a j)) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := n)
      (by exact_mod_cast (ENat.coe_lt_top n)) hf) x
  rw [NativeFiniteJets.fderiv_orderedEvaluation _ x _ hd,
    reverseBasisTuple_snoc,iteratedFDeriv_succ_apply_left]
  rfl

def zeroJetIndex (d m : ℕ) : JetIndex d m := ⟨⟨0,Nat.zero_lt_succ m⟩,Fin.elim0⟩

theorem smoothWeakJet_ordered_readback (d r m : ℕ) (S : SmoothWeakJetRealization d r m)
    (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) (x : NativeE d) :
    S.representative ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩ x =
      iteratedFDeriv ℝ n (S.representative (zeroJetIndex d m)) x (reverseBasisTuple d n a) := by
  induction n generalizing x with
  | zero =>
    have ha : a = (Fin.elim0 : Fin 0 → Fin d) := Subsingleton.elim _ _
    subst a
    rw [iteratedFDeriv_zero_apply]
    rfl
  | succ n ih =>
    have hlt : n < m := Nat.lt_of_succ_le hn
    have hn0 : n ≤ m := Nat.le_of_lt hlt
    let a0 : Fin n → Fin d := Fin.init a
    let j : Fin d := a (Fin.last n)
    have hs : Fin.snoc a0 j = a := Fin.snoc_init_self a
    have hstep := smoothWeakJet_derivative_readback d r m S ⟨n,hlt⟩ a0 j x
    have hh : S.representative ⟨⟨n,Nat.lt_succ_of_le hn0⟩,a0⟩ =
        (fun y => iteratedFDeriv ℝ n (S.representative (zeroJetIndex d m)) y (reverseBasisTuple d n a0)) := by
      funext y
      exact ih hn0 a0 y
    rw [hs,hh] at hstep
    have hder := fderiv_reverseJetCoefficient d r n (S.representative (zeroJetIndex d m))
      (S.smooth (zeroJetIndex d m)) a0 j x
    rw [hs] at hder
    exact hstep.trans hder

/-- Actual mollified weak-jet producer, with its slot order made explicit. -/
theorem smoothTest_orderedJet_readback (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) (x : NativeE d) :
    smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x =
      iteratedFDeriv ℝ n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x
        (reverseBasisTuple d n a) :=
  smoothWeakJet_ordered_readback d r m (smoothWeakJetApproximation d r m ε hε J) n hn a x

end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smoothWeakJet_ordered_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smoothTest_orderedJet_readback

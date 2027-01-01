import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers
universe v

def reverseIndexEquiv (d n : ℕ) : (Fin n → Fin d) ≃ (Fin n → Fin d) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

/-- The explicit reversal changes neither the actual full ordered coefficient
energy nor any choice of actual metric frame. No symmetry of T is used. -/
theorem reverse_orderedCoefficientEnergy (d n : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : Fin d → NativeE d) (T : NativeOrdered d n W) :
    (∑ a : Fin n → Fin d, ‖T (fun j => e (a j.rev))‖^2) =
      NativeFiniteJets.orderedCoefficientEnergy e T := by
  unfold NativeFiniteJets.orderedCoefficientEnergy
  apply Fintype.sum_equiv (reverseIndexEquiv d n)
  intro a
  rfl

theorem smoothWeakJet_orderedEnergy_readback (d r m : ℕ) (S : SmoothWeakJetRealization d r m)
    (n : ℕ) (hn : n ≤ m) (x : NativeE d) :
    (∑ a : Fin n → Fin d, ‖S.representative ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩ x‖^2) =
      NativeFiniteJets.orderedCoefficientEnergy (EuclideanSpace.basisFun (Fin d) ℝ)
        (iteratedFDeriv ℝ n (S.representative (zeroJetIndex d m)) x) := by
  calc
    _ = ∑ a : Fin n → Fin d,
      ‖iteratedFDeriv ℝ n (S.representative (zeroJetIndex d m)) x (reverseBasisTuple d n a)‖^2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [smoothWeakJet_ordered_readback d r m S n hn a x]
    _ = _ := reverse_orderedCoefficientEnergy d n (NativeE r) _ _

theorem smoothTest_orderedEnergy_readback (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) (x : NativeE d) :
    (∑ a : Fin n → Fin d, ‖smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x‖^2) =
      NativeFiniteJets.orderedCoefficientEnergy (EuclideanSpace.basisFun (Fin d) ℝ)
        (iteratedFDeriv ℝ n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x) :=
  smoothWeakJet_orderedEnergy_readback d r m (smoothWeakJetApproximation d r m ε hε J) n hn x

end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.reverse_orderedCoefficientEnergy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smoothTest_orderedEnergy_readback

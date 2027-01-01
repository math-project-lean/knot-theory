import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06ClassicalIBP
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem smoothWeakJet_pairing_readback (d r m : ℕ) (S : SmoothWeakJetRealization d r m)
    (a : JetIndex d m) (φ : compactTests d r) :
    weakTestPair d r (S.jet.slot a) φ =
      ∫ x : NativeE d, inner ℝ (S.representative a x) (φ.val x) := by
  apply integral_congr_ae
  filter_upwards [S.ae_readback a] with x hx
  change inner ℝ (S.jet.slot a x) (φ.val x) = _
  rw [hx]

/-- Classical directional derivatives are produced from the actual weak-step
laws and smooth representatives by IBP plus the fundamental lemma. No
classical/weak dictionary is assumed as a new field. -/
theorem smoothWeakJet_derivative_readback (d r m : ℕ) (S : SmoothWeakJetRealization d r m)
    (n : Fin m) (a : Fin n.val → Fin d) (j : Fin d) (x : NativeE d) :
    S.representative ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩ x =
      fderiv ℝ (S.representative ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩) x
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  let lo : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
  let hi : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩
  let v := EuclideanSpace.basisFun (Fin d) ℝ j
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (S.representative lo)) := (S.smooth lo).fderiv_right (by simp)
  have hd : Continuous (fun y => fderiv ℝ (S.representative lo) y v) :=
    hfd.continuous.clm_apply continuous_const
  have hae : S.representative hi =ᵐ[volume] (fun y => fderiv ℝ (S.representative lo) y v) := by
    apply ae_eq_of_compact_test_pairing d r _ _
      ((S.smooth hi).continuous.locallyIntegrable) hd.locallyIntegrable
    intro φ
    calc
      _ = weakTestPair d r (S.jet.slot hi) φ := (smoothWeakJet_pairing_readback d r m S hi φ).symm
      _ = -weakTestPair d r (S.jet.slot lo) (directionalCompactTest d r v φ) :=
        S.jet.weak_step n a j φ
      _ = -(∫ y : NativeE d, inner ℝ (S.representative lo y) ((directionalCompactTest d r v φ).val y)) := by
        rw [smoothWeakJet_pairing_readback]
      _ = _ := (smooth_compact_directional_ibp d r (S.representative lo) (S.smooth lo) v φ).symm
  have heq := ((S.smooth hi).continuous.ae_eq_iff_eq volume hd).mp hae
  exact congrFun heq x

/-- Actual E06 production consumer: each constructed mollified weak-jet slot
is the literal classical derivative of its preceding constructed slot. -/
theorem smoothTest_weakJet_derivative (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : Fin m) (a : Fin n.val → Fin d) (j : Fin d) (x : NativeE d) :
    smoothTest d r ε hε (J.slot ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩) x =
      fderiv ℝ (smoothTest d r ε hε (J.slot ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩)) x
        (EuclideanSpace.basisFun (Fin d) ℝ j) :=
  smoothWeakJet_derivative_readback d r m (smoothWeakJetApproximation d r m ε hε J) n a j x

end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smoothWeakJet_derivative_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeEuclideanL2.smoothTest_weakJet_derivative

import P053FirstJetNormAlgebra
import P053CompactQuadraticControl
import GeometryFlatJetEnergy
/-! The ordinary value and first derivative are controlled by the literal
original ordered Fourier jet energy, including every basis direction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness
namespace P053.FirstJetCoercivity
variable (d r : ℕ)
theorem norm_sq_bound : ∃ c : ℝ, 0 < c ∧ ∀ w : ((NativeE r) × ((NativeE d) →L[ℝ] (NativeE r))), ‖w‖^2 ≤ c * energy d r w := by
  obtain ⟨c,hc,h⟩ := CompactQuadraticControl.norm_sq_bound
    (Set.univ : Set Unit) isCompact_univ (fun (_ : Unit) (w : ((NativeE r) × ((NativeE d) →L[ℝ] (NativeE r)))) => energy d r w)
    (by
      unfold energy
      apply Continuous.continuousOn
      apply Continuous.add
      · exact continuous_snd.fst.norm.pow 2
      · apply continuous_finset_sum
        intro j _
        exact (continuous_snd.snd.clm_apply continuous_const).norm.pow 2)
    (by
      intro _ _ w hw
      exact lt_of_le_of_ne (energy_nonneg d r w)
        (Ne.symm (mt (energy_eq_zero d r w) hw)))
    (by intro _ _ a w; exact energy_scale d r a w)
  exact ⟨c,hc,fun w => h () (Set.mem_univ _) w⟩
theorem value_le_flat (f : (NativeE d) → (NativeE r)) (z : (NativeE d)) :
    ‖f z‖^2 ≤ P038.FlatJetEnergy.energy d r 1 f z := by
  have h := Finset.single_le_sum
    (f := fun a : JetIndex d 1 =>
      ‖iteratedFDeriv ℝ a.1.val f z (reverseBasisTuple d a.1.val a.2)‖^2)
    (s := Finset.univ) (fun _ _ => sq_nonneg _) (Finset.mem_univ (zeroJetIndex d 1))
  simpa only [P038.FlatJetEnergy.energy,zeroJetIndex,iteratedFDeriv_zero_apply] using h
theorem derivative_le_flat (f : (NativeE d) → (NativeE r)) (z : (NativeE d)) (j : Fin d) :
    ‖fderiv ℝ f z ((EuclideanSpace.basisFun (Fin d) ℝ) j)‖^2 ≤ P038.FlatJetEnergy.energy d r 1 f z := by
  let a : JetIndex d 1 := ⟨⟨1,by decide⟩,fun _ => j⟩
  have h := Finset.single_le_sum
    (f := fun a : JetIndex d 1 =>
      ‖iteratedFDeriv ℝ a.1.val f z (reverseBasisTuple d a.1.val a.2)‖^2)
    (s := Finset.univ) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  simpa only [P038.FlatJetEnergy.energy,a,iteratedFDeriv_one_apply,reverseBasisTuple] using h
theorem energy_le_flat (f : (NativeE d) → (NativeE r)) (z : (NativeE d)) :
    energy d r (f z,fderiv ℝ f z) ≤
      (d+1 : ℕ) * P038.FlatJetEnergy.energy d r 1 f z := by
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
    derivative_le_flat d r f z j)
  have h0 := value_le_flat d r f z
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold energy
  push_cast
  nlinarith
#print axioms norm_sq_bound
#print axioms energy_le_flat
end P053.FirstJetCoercivity

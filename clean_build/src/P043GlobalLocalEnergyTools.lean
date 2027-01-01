import P043NativeMultiplierEnergy


/-! Locality and zero-field facts for the literal all-slot covariant
energy. They hold for the actual connection, with no support premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalLocalEnergyTools
open P043NativeTensorAlgebra P026TensorAllSlots
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (G : E→E→L[ℝ]E→L[ℝ]E) (A : E→E→L[ℝ]V→L[ℝ]V)

theorem jet_const_zero (q m : ℕ) (z : E) :
    jet G A (fun _=>(0 : Tensor q E V)) m z=0 := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [jet_succ,show jet G A (fun _=>(0 : Tensor q E V)) m=(fun _=>0) from funext ih]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [derivative_apply]
    simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply,
      ContinuousMultilinearMap.zero_apply,map_zero,Finset.sum_const_zero,add_zero,sub_zero]

theorem energy_congrOn {q d : ℕ} (s t : E→Tensor q E V)
    {U : Set E} (hU : IsOpen U) (h : EqOn s t U) (m : ℕ)
    (e : Fin d→E) (z : E) (hz : z∈U) :
    jetEnergy G A s m e z=jetEnergy G A t m e z := by
  unfold jetEnergy
  apply Finset.sum_congr rfl
  intro k hk
  rw [jet_congrOn G A s t hU h k hz]

theorem energy_zero_on_open {q d : ℕ} (s : E→Tensor q E V)
    {U : Set E} (hU : IsOpen U) (h : ∀z∈U,s z=0) (m : ℕ)
    (e : Fin d→E) (z : E) (hz : z∈U) : jetEnergy G A s m e z=0 := by
  rw [energy_congrOn G A s (fun _=>0) hU h m e z hz]
  unfold jetEnergy coefficientEnergy
  simp only [jet_const_zero,ContinuousMultilinearMap.zero_apply,norm_zero,
    zero_pow (by decide : 2≠0),Finset.sum_const_zero]

#print axioms energy_zero_on_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalLocalEnergyTools

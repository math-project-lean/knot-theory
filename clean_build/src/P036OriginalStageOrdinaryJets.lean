import P036OriginalCovariantCoefficientBound
import P036OriginalDeckGraphSmoothing

/-! The finite ordinary coefficient budget of an ACTUAL original native
chart stage is the sum of its original E03/E12 L2 slot energies. The
classical functions, graph cores, L2 representatives and integrals are
identified explicitly. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalStageOrdinaryJets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeChartWeakJets NativeFiniteJets NativeCompactTestStages
open NativeWeakJetFaithfulness NativeEuclideanL2
open P036OriginalCoefficientSmoothing P036OriginalDeckGraphSmoothing
open KnotHolonomy.P036OriginalCovariantCoefficientBound
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedCovariantBasisRecurrence
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable {q : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) q)
variable (i : OriginalNativeChart S) (Q : Set (NativeE 4))
  (hQ : IsCompact Q) (hQU : Q ⊆ (originalNativeAtlas S).domain i) (m : ℕ)

def coefficientCore (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) : SchwartzGraphCore 4 3 m := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let w : Fin q → NativeE 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)
  exact compactGraphCore 4 3 m (coefficientField R i w 1 Q hQ hQU s)
    (coefficientField_smooth R i w 1 Q hQ hQU s)
    (coefficientField_compact R i w 1 Q hQ hQU s)

@[simp] theorem coefficientCore_value (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (x : NativeE 4) :
    schwartzReadout 4 3 m (coefficientCore S R i Q hQ hQU m s a) x =
      originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a x := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  simp only [coefficientCore, compactGraphCore_readout, coefficientField_value, one_smul]
  rfl

def coefficientSlot (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (n : Fin (m+1)) :
    Lp (TensorCoefficientHilbert 4 3 n) 2 (volume : Measure (NativeE 4)) :=
  completedGraphJets 4 3 m
    (coefficientCore S R i Q hQ hQU m s a : SchwartzGraphCompletion 4 3 m) n

theorem coefficientSlot_ae (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (n : Fin (m+1)) :
    (coefficientSlot S R i Q hQ hQU m s a n :
      NativeE 4 → TensorCoefficientHilbert 4 3 n) =ᵐ[volume]
      fun x => tensorCoefficientCLM 4 3 n
        (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a) x) := by
  have h := graphCore_slot_ae 4 3 m (coefficientCore S R i Q hQ hQU m s a) n
  have hv : (schwartzReadout 4 3 m (coefficientCore S R i Q hQ hQU m s a) :
      NativeE 4 → NativeE 3) = originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a :=
    funext (coefficientCore_value S R i Q hQ hQU m hS s a)
  rw [hv] at h
  exact h

include hQ hQU in
theorem ordinaryCoefficient_memLp (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (n : Fin (m+1)) :
    MemLp (fun x => tensorCoefficientCLM 4 3 n
      (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a) x)) 2 volume := by
  have h := schwartzCoefficient_memLp 4 3 n
    (schwartzReadout 4 3 m (coefficientCore S R i Q hQ hQU m s a))
  have hv : (schwartzReadout 4 3 m (coefficientCore S R i Q hQ hQU m s a) :
      NativeE 4 → NativeE 3) = originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a :=
    funext (coefficientCore_value S R i Q hQ hQU m hS s a)
  rw [hv] at h
  exact h

include hQ hQU in
theorem ordinaryCoefficient_sq_integrable (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (n : Fin (m+1)) :
    Integrable (fun x => ‖tensorCoefficientCLM 4 3 n
      (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a) x)‖ ^ 2)
      volume := by
  have h := ordinaryCoefficient_memLp S R i Q hQ hQU m hS s a n
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem coefficientSlot_norm_sq (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q)
    (a : Fin q → Fin 4) (n : Fin (m+1)) :
    ‖coefficientSlot S R i Q hQ hQU m s a n‖ ^ 2 =
      ∫ x, ‖tensorCoefficientCLM 4 3 n
        (iteratedFDeriv ℝ n (originalOrderedCovariantBasisCoefficient S hS i q R s.val 0 a) x)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientSlot_ae S R i Q hQ hQU m hS s a n] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

include hQ hQU in
theorem ordinarySquareBudget_integrable (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q) :
    Integrable (ordinarySquareBudget S hS i q R m s.val) volume := by
  exact integrable_finset_sum Finset.univ (fun a ha =>
    integrable_finset_sum Finset.univ (fun n hn =>
      ordinaryCoefficient_sq_integrable S R i Q hQ hQU m hS s a n))

def coefficientEnergy (s : nativeChartStage R.toNativeLinearTransport i Q) : ℝ :=
  ∑ a : Fin q → Fin 4, ∑ n : Fin (m+1), ‖coefficientSlot S R i Q hQ hQU m s a n‖ ^ 2

theorem ordinarySquareBudget_integral (hS : S.GeometryConditions)
    (s : nativeChartStage R.toNativeLinearTransport i Q) :
    (∫ x, ordinarySquareBudget S hS i q R m s.val x) =
      coefficientEnergy S R i Q hQ hQU m s := by
  unfold ordinarySquareBudget coefficientEnergy
  rw [integral_finset_sum Finset.univ (fun a ha =>
    integrable_finset_sum Finset.univ (fun n hn =>
      ordinaryCoefficient_sq_integrable S R i Q hQ hQU m hS s a n))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finset_sum Finset.univ (fun n hn =>
    ordinaryCoefficient_sq_integrable S R i Q hQ hQU m hS s a n)]
  exact Finset.sum_congr rfl (fun n hn =>
    (coefficientSlot_norm_sq S R i Q hQ hQU m hS s a n).symm)

theorem coefficientCore_sub
    (s t : nativeChartStage R.toNativeLinearTransport i Q) (a : Fin q → Fin 4) :
    coefficientCore S R i Q hQ hQU m (s-t) a =
      coefficientCore S R i Q hQ hQU m s a - coefficientCore S R i Q hQ hQU m t a := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  apply SchwartzMap.ext
  intro x
  change coefficientField R i (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))
      1 Q hQ hQU (s-t) x =
    coefficientField R i (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))
      1 Q hQ hQU s x -
    coefficientField R i (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))
      1 Q hQ hQU t x
  simp only [coefficientField_value, one_smul]
  let w : Fin q → NativeE 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j)
  let C : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] NativeE 3 :=
    Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i
  change C (s.val.val i x w - t.val.val i x w) = C (s.val.val i x w) - C (t.val.val i x w)
  exact C.map_sub _ _

theorem coefficientEnergy_tendsto_zero
    (s : ℕ → nativeChartStage R.toNativeLinearTransport i Q)
    (hs : ∀ a : Fin q → Fin 4,
      Tendsto (fun j => (coefficientCore S R i Q hQ hQU m (s j) a :
        SchwartzGraphCompletion 4 3 m)) atTop (𝓝 0)) :
    Tendsto (fun j => coefficientEnergy S R i Q hQ hQU m (s j)) atTop (𝓝 0) := by
  have hn (a : Fin q → Fin 4) (n : Fin (m+1)) :
      Tendsto (fun j => ‖coefficientSlot S R i Q hQ hQU m (s j) a n‖ ^ 2) atTop (𝓝 0) := by
    have h := (((continuous_apply n).comp (completedGraphJets 4 3 m).continuous).tendsto 0).comp (hs a)
    simpa only [coefficientSlot, Function.comp_apply, map_zero, Pi.zero_apply, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2
  have hsum := tendsto_finset_sum Finset.univ (fun a ha =>
    tendsto_finset_sum Finset.univ (fun n hn' => hn a n))
  simpa only [coefficientEnergy, Finset.sum_const_zero] using hsum

#print axioms coefficientSlot_ae
#print axioms ordinarySquareBudget_integral
#print axioms coefficientEnergy_tendsto_zero
end KnotHolonomy.P036OriginalStageOrdinaryJets


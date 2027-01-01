import RellichOriginalStageTransport
import GeometryLocalizedCompletion

/-! The exact original Fourier compactness theorem on closed localized
physical completions. The only inputs are the already proved actual E15
maps, their original core readbacks, and the original order map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.LocalizedCompletion P038.RellichLocalJetNorm P038.RellichOriginalStageTransport
namespace P038.RellichLocalizedCompletion
universe u v w
variable {W : Type u} [AddCommGroup W] [Module ℝ W]
  {H0 : Type v} [NormedAddCommGroup H0] [NormedSpace ℝ H0] [CompleteSpace H0]
  {H1 : Type w} [NormedAddCommGroup H1] [NormedSpace ℝ H1] [CompleteSpace H1]
  (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
  (J0 : W →ₗ[ℝ] H0) (J1 : W →ₗ[ℝ] H1)
  (T0 : W →ₗ[ℝ] SchwartzGraphCompletion d r m)
  (T1 : W →ₗ[ℝ] SchwartzGraphCompletion d r (m+1))
  (e0 : closedStage J0 ≃L[ℝ] closedStage T0)
  (e1 : closedStage J1 ≃L[ℝ] closedStage T1)
  (he0 : ∀ s, e0 (stageInsertion J0 s) = stageInsertion T0 s)
  (he1 : ∀ s, e1 (stageInsertion J1 s) = stageInsertion T1 s)
  (field : W → SchwartzMap (NativeE d) (NativeE r))
  (hf0 : ∀ s, T0 s = ((show SchwartzGraphCore d r m from field s) : SchwartzGraphCompletion d r m))
  (hf1 : ∀ s, T1 s = ((show SchwartzGraphCore d r (m+1) from field s) : SchwartzGraphCompletion d r (m+1)))
  (D : closedStage J1 →L[ℝ] closedStage J0)
  (hD : ∀ s, D (stageInsertion J1 s) = stageInsertion J0 s)

def localizeLow : closedStage J0 →L[ℝ] SchwartzGraphCompletion d r m :=
  (closedStage T0).subtypeL.comp e0.toContinuousLinearMap

def localizeHigh : closedStage J1 →L[ℝ] SchwartzGraphCompletion d r (m+1) :=
  (closedStage T1).subtypeL.comp e1.toContinuousLinearMap

include he0 in
theorem localizeLow_core (s : W) : localizeLow d r m J0 T0 e0 (stageInsertion J0 s) = T0 s :=
  congrArg Subtype.val (he0 s)

include he1 in
theorem localizeHigh_core (s : W) : localizeHigh d r m J1 T1 e1 (stageInsertion J1 s) = T1 s :=
  congrArg Subtype.val (he1 s)

theorem localizeLow_lower (u : closedStage J0) :
    ‖u‖ ≤ ‖e0.symm.toContinuousLinearMap‖ * ‖localizeLow d r m J0 T0 e0 u‖ := by
  change ‖u‖ ≤ ‖e0.symm.toContinuousLinearMap‖ * ‖e0 u‖
  have h := e0.symm.toContinuousLinearMap.le_opNorm (e0 u)
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using h

include hK he0 he1 hf0 hf1 hD in
theorem orderDrop_isCompact (hSupport : ∀ s, tsupport (field s) ⊆ K) : IsCompactOperator D := by
  apply compact_original_orderDrop d r m K hK
    (stageInsertion J1) (stageInsertion_dense J1)
    (stageInsertion J0) (stageInsertion_dense J0)
    (localizeHigh d r m J1 T1 e1) (localizeLow d r m J0 T0 e0)
    ⟨‖e0.symm.toContinuousLinearMap‖,ContinuousLinearMap.opNorm_nonneg e0.symm.toContinuousLinearMap⟩
    (localizeLow_lower d r m J0 T0 e0)
    (fun s => (show SchwartzGraphCore d r m from field s))
  · intro s
    exact (localizeLow_core d r m J0 T0 e0 he0 s).trans (hf0 s)
  · exact hSupport
  · intro s
    rw [hD s,localizeLow_core d r m J0 T0 e0 he0,localizeHigh_core d r m J1 T1 e1 he1,hf0,hf1]
    exact sameSchwartz_core_order d r m K hK (field s)

include he0 he1 hf0 hf1 hD in
theorem orderDrop_zeroth (u : closedStage J1) :
    completedWeakSlot d r (m+1) (zeroJetIndex d (m+1)) (localizeHigh d r m J1 T1 e1 u) =
      completedWeakSlot d r m (zeroJetIndex d m) (localizeLow d r m J0 T0 e0 (D u)) := by
  refine DenseRange.induction_on (stageInsertion_dense J1)
    (p := fun v => completedWeakSlot d r (m+1) (zeroJetIndex d (m+1)) (localizeHigh d r m J1 T1 e1 v) =
      completedWeakSlot d r m (zeroJetIndex d m) (localizeLow d r m J0 T0 e0 (D v))) u ?_ ?_
  · exact isClosed_eq
      ((completedWeakSlot d r (m+1) (zeroJetIndex d (m+1))).continuous.comp (localizeHigh d r m J1 T1 e1).continuous)
      ((completedWeakSlot d r m (zeroJetIndex d m)).continuous.comp ((localizeLow d r m J0 T0 e0).continuous.comp D.continuous))
  · intro s
    rw [hD s,localizeLow_core d r m J0 T0 e0 he0,localizeHigh_core d r m J1 T1 e1 he1,hf0,hf1]
    exact (completedWeakJet_zero_core d r (m+1) (show SchwartzGraphCore d r (m+1) from field s)).trans
      (completedWeakJet_zero_core d r m (show SchwartzGraphCore d r m from field s)).symm

include he0 he1 hf0 hf1 hD in
theorem orderDrop_injective : Function.Injective D := by
  intro u v h
  apply e1.injective
  apply Subtype.ext
  apply completedWeakH0_injective d r (m+1)
  change completedWeakSlot d r (m+1) (zeroJetIndex d (m+1)) (localizeHigh d r m J1 T1 e1 u) =
    completedWeakSlot d r (m+1) (zeroJetIndex d (m+1)) (localizeHigh d r m J1 T1 e1 v)
  rw [orderDrop_zeroth d r m J0 J1 T0 T1 e0 e1 he0 he1 field hf0 hf1 D hD,
    orderDrop_zeroth d r m J0 J1 T0 T1 e0 e1 he0 he1 field hf0 hf1 D hD,h]

#print axioms orderDrop_isCompact
#print axioms orderDrop_injective
end P038.RellichLocalizedCompletion

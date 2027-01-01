import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07ActualJetL2
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2 NativeMollifiers NativeMollifierApproximation
variable (d : ℕ)

/-- Dimension-general finite model adapter: actual d=3 and d=4 native
charts consume this without identifying either with the original cone. -/
def modelOrderedSlotDecoder (r q : ℕ) (a : Fin q → Fin d) :
    NativeE r →L[ℝ] NativeOrdered d q (NativeE r) :=
  (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear d q (NativeE r))).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin d => NativeE r) a)

def modelOrderedCoefficientL2 (r q : ℕ) (u : (Fin q → Fin d) → ChartL2 d r) :
    Lp (NativeOrdered d q (NativeE r)) 2 (volume : Measure (NativeE d)) :=
  ∑ a, (modelOrderedSlotDecoder d r q a).compLpL 2 volume (u a)

theorem modelOrderedSlotDecoder_sum (r n : ℕ) (c : (Fin n → Fin d) → NativeE r) :
    (∑ a, modelOrderedSlotDecoder d r n a (c a)) = actualModelTensorFromCoefficients c := by
  classical
  change (∑ a, (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear d n (NativeE r)))
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n → Fin d => NativeE r) a) (c a))) = _
  rw [← map_sum]
  have hh : (∑ a : Fin n → Fin d,
      (ContinuousLinearMap.single ℝ (fun _ : Fin n → Fin d => NativeE r) a) (c a)) = c := by
    funext a
    simp
  rw [hh]
  rfl

def modelWeakJetOrderedCoefficients (r m : ℕ) (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) :
    (Fin n → Fin d) → ChartL2 d r :=
  fun a => J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,reverseIndexEquiv d n a⟩

def modelMollifiedJetL2 (r m : ℕ) (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m)
    (ε : ℝ) (hε : 0 < ε) : Lp (NativeOrdered d n (NativeE r)) 2 (volume : Measure (NativeE d)) :=
  modelOrderedCoefficientL2 d r n (fun a => l2Mollify d r ε hε (modelWeakJetOrderedCoefficients d r m J n hn a))

/-- SAME classical derivative tensor as the finite L2 coefficient producer,
with the append/first-slot reversal made explicit and cancelled exactly. -/
theorem modelMollifiedJetL2_ae (r m : ℕ) (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    (modelMollifiedJetL2 d r m J n hn ε hε : NativeE d → NativeOrdered d n (NativeE r)) =ᵐ[volume]
      (fun x => iteratedFDeriv ℝ n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x) := by
  have hk : ∀ a : Fin n → Fin d,
      (((modelOrderedSlotDecoder d r n a).compLpL 2 volume
        (l2Mollify d r ε hε (modelWeakJetOrderedCoefficients d r m J n hn a))) : NativeE d → NativeOrdered d n (NativeE r)) =ᵐ[volume]
      (fun x => modelOrderedSlotDecoder d r n a
        (smoothTest d r ε hε (modelWeakJetOrderedCoefficients d r m J n hn a) x)) := by
    intro a
    filter_upwards [(modelOrderedSlotDecoder d r n a).coeFn_compLpL
      (l2Mollify d r ε hε (modelWeakJetOrderedCoefficients d r m J n hn a)),
      l2Mollify_ae_smoothTest d r ε hε (modelWeakJetOrderedCoefficients d r m J n hn a)] with x hx hy
    rw [hx,hy]
  have hh := finiteLpSum_readback Finset.univ _ _ hk
  filter_upwards [hh] with x hx
  unfold modelMollifiedJetL2 modelOrderedCoefficientL2
  rw [hx,modelOrderedSlotDecoder_sum d]
  apply actualModelTensor_ext_basis
  intro a
  rw [actualModelTensorFromCoefficients_basis]
  change smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,reverseIndexEquiv d n a⟩) x = _
  rw [smoothTest_orderedJet_readback d r m ε hε J n hn]
  congr 1
  funext j
  simp [reverseBasisTuple,reverseIndexEquiv]

theorem modelMollifiedJetL2_tendsto (r m : ℕ) (J : WeakJetData d r m)
    (n : ℕ) (hn : n ≤ m) (margin : ℝ) (hm : 0 < margin) :
    Tendsto (fun l => modelMollifiedJetL2 d r m J n hn (approximationRadius margin l)
      (approximationRadius_pos margin hm l)) atTop
      (𝓝 (modelOrderedCoefficientL2 d r n (modelWeakJetOrderedCoefficients d r m J n hn))) := by
  unfold modelMollifiedJetL2 modelOrderedCoefficientL2
  apply tendsto_finset_sum
  intro a _
  exact ((modelOrderedSlotDecoder d r n a).compLpL 2 volume).continuous.tendsto _ |>.comp
    (l2Mollify_tendsto d r margin hm (modelWeakJetOrderedCoefficients d r m J n hn a))

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.modelMollifiedJetL2_ae
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.modelMollifiedJetL2_tendsto

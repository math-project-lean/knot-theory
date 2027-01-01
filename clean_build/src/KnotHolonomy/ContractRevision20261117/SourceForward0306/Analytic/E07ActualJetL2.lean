import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07LiteralJets
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07DecodedReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06JetOrderEnergy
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

theorem literalOrderedSlotDecoder_sum (r n : ℕ) (c : (Fin n → Fin 4) → NativeE r) :
    (∑ a, literalOrderedSlotDecoder r n a (c a)) = actualModelTensorFromCoefficients c := by
  classical
  change (∑ a, (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear 4 n (NativeE r)))
    ((ContinuousLinearMap.single ℝ (fun _ : Fin n → Fin 4 => NativeE r) a) (c a))) = _
  rw [← map_sum]
  have hh : (∑ a : Fin n → Fin 4,
      (ContinuousLinearMap.single ℝ (fun _ : Fin n → Fin 4 => NativeE r) a) (c a)) = c := by
    funext a
    simp
  rw [hh]
  rfl

def weakJetOrderedCoefficients (r m : ℕ) (J : WeakJetData 4 r m) (n : ℕ) (hn : n ≤ m) :
    (Fin n → Fin 4) → ChartL2 4 r :=
  fun a => J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,reverseIndexEquiv 4 n a⟩

def actualMollifiedJetL2 (r m : ℕ) (J : WeakJetData 4 r m) (n : ℕ) (hn : n ≤ m)
    (ε : ℝ) (hε : 0 < ε) : Lp (NativeOrdered 4 n (NativeE r)) 2 (volume : Measure (NativeE 4)) :=
  literalOrderedCoefficientL2 r n (fun a => l2Mollify 4 r ε hε (weakJetOrderedCoefficients r m J n hn a))

/-- SAME classical derivative tensor as the finite L2 coefficient producer,
with the append/first-slot reversal made explicit and cancelled exactly. -/
theorem actualMollifiedJetL2_ae (r m : ℕ) (J : WeakJetData 4 r m) (n : ℕ) (hn : n ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    (actualMollifiedJetL2 r m J n hn ε hε : NativeE 4 → NativeOrdered 4 n (NativeE r)) =ᵐ[volume]
      (fun x => iteratedFDeriv ℝ n (smoothTest 4 r ε hε (J.slot (zeroJetIndex 4 m))) x) := by
  have hk : ∀ a : Fin n → Fin 4,
      (((literalOrderedSlotDecoder r n a).compLpL 2 volume
        (l2Mollify 4 r ε hε (weakJetOrderedCoefficients r m J n hn a))) : NativeE 4 → NativeOrdered 4 n (NativeE r)) =ᵐ[volume]
      (fun x => literalOrderedSlotDecoder r n a
        (smoothTest 4 r ε hε (weakJetOrderedCoefficients r m J n hn a) x)) := by
    intro a
    filter_upwards [(literalOrderedSlotDecoder r n a).coeFn_compLpL
      (l2Mollify 4 r ε hε (weakJetOrderedCoefficients r m J n hn a)),
      l2Mollify_ae_smoothTest 4 r ε hε (weakJetOrderedCoefficients r m J n hn a)] with x hx hy
    rw [hx,hy]
  have hh := finiteLpSum_readback Finset.univ _ _ hk
  filter_upwards [hh] with x hx
  unfold actualMollifiedJetL2 literalOrderedCoefficientL2
  rw [hx,literalOrderedSlotDecoder_sum]
  apply actualModelTensor_ext_basis
  intro a
  rw [actualModelTensorFromCoefficients_basis]
  change smoothTest 4 r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,reverseIndexEquiv 4 n a⟩) x = _
  rw [smoothTest_orderedJet_readback 4 r m ε hε J n hn]
  congr 1
  funext j
  simp [reverseBasisTuple,reverseIndexEquiv]

theorem literal_actualJet_smoothing_tendsto (r m : ℕ) (J : WeakJetData 4 r m)
    (n : ℕ) (hn : n ≤ m) (ν : ℕ) (k : ℤ) (margin : ℝ) (hm : 0 < margin) :
    Tendsto (fun l => literalTensorPullback (NativeE r) n ν k
      (actualMollifiedJetL2 r m J n hn (approximationRadius margin l) (approximationRadius_pos margin hm l)))
      atTop (𝓝 (literalTensorPullback (NativeE r) n ν k
        (literalOrderedCoefficientL2 r n (weakJetOrderedCoefficients r m J n hn)))) :=
  literalTensor_coefficientSmoothing_tendsto r n ν k margin hm (weakJetOrderedCoefficients r m J n hn)

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.actualMollifiedJetL2_ae
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literal_actualJet_smoothing_tendsto

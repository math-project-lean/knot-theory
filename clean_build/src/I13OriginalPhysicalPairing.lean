import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13ConditionalNativeGraphs
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02CompleteNativeReadback

/-! Pointwise and integrated weight transfer for the literal original I03
source and genuine exterior target. Every cutoff, density, measure and cyclic
divisor is the one in I03; no global multiplier estimate or partition
identification is an input to these identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalPhysicalPairing
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

theorem ordered_pairing_weight_transfer {q : ℕ} (g : NativeMetricData A)
    (i : A.Chart) (x : A.Model) (c : ℝ)
    (s t : NativeOrdered A.dimension q (V i)) :
    nativeOrderedPairing g i x (c • s) t =
      nativeOrderedPairing g i x s (c • t) := by
  simp only [nativeOrderedPairing, ContinuousMultilinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_right]

theorem zero_jet_weight_transfer {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (w : BaseWeight A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (i : A.Chart) (x : A.Model) :
    nativeJetPairing C g (coreEquiv R.toNativeLinearTransport w s) t 0 i x =
      nativeJetPairing C g s (coreEquiv R.toNativeLinearTransport w t) 0 i x := by
  simp only [nativeJetPairing, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    orderedCovariantTensorJet]
  change nativeOrderedPairing g i x (w.val (A.projection i x) • s.val i x) (t.val i x) =
    nativeOrderedPairing g i x (s.val i x) (w.val (A.projection i x) • t.val i x)
  exact ordered_pairing_weight_transfer g i x (w.val (A.projection i x)) (s.val i x) (t.val i x)

theorem local_pairing_weight_transfer {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (w : BaseWeight A) (i : A.Chart) (cutoff density : A.Model → ℝ)
    (μ : Measure A.Model) [IsFiniteMeasureOnCompacts μ]
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) :
    localJetPairing C g 0 i cutoff density μ (coreEquiv R.toNativeLinearTransport w s) t =
      localJetPairing C g 0 i cutoff density μ s (coreEquiv R.toNativeLinearTransport w t) := by
  unfold localJetPairing
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  unfold localizedChartEnergy
  by_cases hx : x ∈ A.domain i
  · simp only [Set.indicator_of_mem hx, zero_jet_weight_transfer R C g w s t i x]
  · simp only [Set.indicator_of_notMem hx]

variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀ a, IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a x, 0 ≤ cutoff a x)
  (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)

theorem finite_pairing_weight_transfer {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (w : BaseWeight A)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) :
    (finiteNativeJetPreInner (Rq := R) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      (coreEquiv R.toNativeLinearTransport w s) t =
    (finiteNativeJetPreInner (Rq := R) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      s (coreEquiv R.toNativeLinearTransport w t) := by
  change (∑ a, localJetPairing C g 0 (chart a) (cutoff a) (density a) (μ a) _ _) =
    ∑ a, localJetPairing C g 0 (chart a) (cutoff a) (density a) (μ a) _ _
  apply Finset.sum_congr rfl
  intro a _
  exact local_pairing_weight_transfer R C g w (chart a) (cutoff a) (density a) (μ a) s t

theorem alternating_ordered_weight (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (w : BaseWeight A) (s : ActualNativeCores.SelfDual A V B Ra H) :
    alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w s).val) =
      coreEquiv R2.toNativeLinearTransport w (alternatingCoreToOrdered Ra R2 s.val) := by
  apply NativeCompactCore.ext
  intro i x
  change (w.val (A.projection i x) • s.val.val i x).toContinuousMultilinearMap =
    w.val (A.projection i x) • (s.val.val i x).toContinuousMultilinearMap
  rfl

theorem genuine_pairing_weight_transfer (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (w : BaseWeight A)
    (s t : ActualNativeCores.Target A V B Ra H R0) :
    (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner (targetEquiv R0 Ra H w s) t =
    (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s (targetEquiv R0 Ra H w t) := by
  change
    (finiteNativeJetPreInner (Rq := R0) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      (coreEquiv R0.toNativeLinearTransport w s.1) t.1 + (1/2 : ℝ) *
    (finiteNativeJetPreInner (Rq := R2) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w s.2).val))
      (alternatingCoreToOrdered Ra R2 t.2.val) =
    (finiteNativeJetPreInner (Rq := R0) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s.1
      (coreEquiv R0.toNativeLinearTransport w t.1) + (1/2 : ℝ) *
    (finiteNativeJetPreInner (Rq := R2) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner
      (alternatingCoreToOrdered Ra R2 s.2.val)
      (alternatingCoreToOrdered Ra R2 ((sdEquiv Ra H w t.2).val))
  rw [alternating_ordered_weight, alternating_ordered_weight,
    finite_pairing_weight_transfer C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 w,
    finite_pairing_weight_transfer C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R2 w]

variable (L : NativeAtlasLaws A)

theorem source_distribution_core_weight (R1 : NativeOrderedTensorData A V B 1)
    (w : BaseWeight A) (m : ℕ) (s : ActualNativeCores.Source A V B R1) :
    conditionalSourcePhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      L R1 w m (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden s) =
    sourcePhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      L R1 (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden (coreEquiv R1.toNativeLinearTransport w s)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change inner ℝ
    (nativeSourceOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      R1 0 m (Nat.zero_le m) (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden s))
    (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (coreEquiv R1.toNativeLinearTransport w t)) =
    inner ℝ (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (coreEquiv R1.toNativeLinearTransport w s))
    (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden t)
  rw [nativeSourceOrderMap_core, nativeSourceCoreInsertion_inner, nativeSourceCoreInsertion_inner]
  exact (finite_pairing_weight_transfer C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden R1 w s t).symm

theorem target_distribution_core_weight (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (w : BaseWeight A) (m : ℕ)
    (s : ActualNativeCores.Target A V B Ra H R0) :
    conditionalTargetPhysical C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      L R0 Ra R2 H w m (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden s) =
    targetPhysicalDistributionEmbedding C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      L R0 Ra R2 H (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden (targetEquiv R0 Ra H w s)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change inner ℝ
    (genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
      R0 Ra R2 H 0 m (Nat.zero_le m) (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden s))
    (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (targetEquiv R0 Ra H w t)) =
    inner ℝ (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden (targetEquiv R0 Ra H w s))
    (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden t)
  rw [genuineTargetOrderMap_core, genuineTargetCoreInsertion_inner, genuineTargetCoreInsertion_inner]
  exact (genuine_pairing_weight_transfer C g chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H w s t).symm

end I13OriginalPhysicalPairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306

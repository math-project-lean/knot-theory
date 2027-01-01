import I13OriginalGlobalPhysicalReadback

/-! The literal finite I03 insertions and graph transports read the same
global pairing field as the global physical completion. Every original
chart, cutoff, density, chart measure and cyclic divisor is retained.
This identifies the field and its chart readbacks, without identifying
different completed spaces or adding a global finite-cover assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalFiniteGlobalReadback
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

theorem local_pairing_global_field {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (m : ℕ) (i : A.Chart) (cutoff density : A.Model → ℝ)
    (μ : Measure A.Model) [IsFiniteMeasureOnCompacts μ]
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) :
    localJetPairing C g m i cutoff density μ s t =
      (A.order i : ℝ)⁻¹ * ∫ x, localizedChartEnergy (A.domain i) cutoff density
        (fun x => globalJetPairingField L C g hA hΓ hCov m ν s t (A.projection i x)) x ∂μ := by
  unfold localJetPairing
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ A.domain i
  · simp only [localizedChartEnergy, Set.indicator_of_mem hx,
      globalJetPairingField_read L C g hA hΓ hCov m ν s t i x hx]
  · simp only [localizedChartEnergy, Set.indicator_of_notMem hx]

variable {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀ a, IsFiniteMeasureOnCompacts (μ a)]
  (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
  (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀ a x, 0 ≤ cutoff a x)
  (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)

theorem finite_pairing_global_field {q : ℕ} (R : NativeOrderedTensorData A V B q)
    (m : ℕ)
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) :
    (finiteNativeJetPreInner (Rq := R) C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s t =
      ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => globalJetPairingField L C g hA hΓ hCov m ν s t (A.projection (chart a) x)) x
        ∂(μ a) := by
  change (∑ a, localJetPairing C g m (chart a) (cutoff a) (density a) (μ a) s t) = _
  apply Finset.sum_congr rfl
  intro a _
  exact local_pairing_global_field L C g hA hΓ hCov ν R m (chart a) (cutoff a) (density a) (μ a) s t

section Source
variable (R1 : NativeOrderedTensorData A V B 1)
local notation "I" => nativeSourceCoreInsertion R1 C g
local notation "F" => globalJetPairingField (R := R1) L C g hA hΓ hCov

theorem source_I03_inner_global_field (m : ℕ) (s t : ActualNativeCores.Source A V B R1) :
    inner ℝ (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s)
      (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) =
      ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F m ν s t (A.projection (chart a) x)) x ∂(μ a) := by
  rw [nativeSourceCoreInsertion_inner]
  exact finite_pairing_global_field L C g hA hΓ hCov ν chart cutoff density μ
    hc hcompact hsub hd hcut hden R1 m s t

theorem source_I03_weighted_core_global_field (w : BaseWeight A) (m : ℕ)
    (s t : ActualNativeCores.Source A V B R1) :
    (I13OriginalWeightedTransport.sourceTransport C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden L R1 w m
      (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s)).val.2.val t =
      ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F 0 ν (coreEquiv R1.toNativeLinearTransport w s) t (A.projection (chart a) x)) x
        ∂(μ a) := by
  rw [I13OriginalWeightedTransport.source_core_application]
  change inner ℝ (I 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
    (coreEquiv R1.toNativeLinearTransport w s))
    (I 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) = _
  exact source_I03_inner_global_field L C g hA hΓ hCov ν chart cutoff density μ
    hc hcompact hsub hd hcut hden R1 0 _ t

end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "T" => ActualNativeCores.Target A V B Ra H R0
local notation "I" => genuineTargetCoreInsertion R0 Ra R2 H C g
local notation "F0" => globalJetPairingField (R := R0) L C g hA hΓ hCov
local notation "F2" => globalJetPairingField (R := R2) L C g hA hΓ hCov
local notation "J2" => alternatingCoreToOrdered Ra R2

theorem target_I03_inner_global_field (m : ℕ) (s t : T) :
    inner ℝ (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s)
      (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) =
      (∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F0 m ν s.1 t.1 (A.projection (chart a) x)) x ∂(μ a)) +
      (1/2 : ℝ) * ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F2 m ν (J2 s.2.val) (J2 t.2.val) (A.projection (chart a) x)) x ∂(μ a) := by
  rw [genuineTargetCoreInsertion_inner]
  change
    (finiteNativeJetPreInner (Rq := R0) C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s.1 t.1 + (1/2 : ℝ) *
    (finiteNativeJetPreInner (Rq := R2) C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner (J2 s.2.val) (J2 t.2.val) = _
  rw [finite_pairing_global_field L C g hA hΓ hCov ν chart cutoff density μ
      hc hcompact hsub hd hcut hden R0 m s.1 t.1,
    finite_pairing_global_field L C g hA hΓ hCov ν chart cutoff density μ
      hc hcompact hsub hd hcut hden R2 m (J2 s.2.val) (J2 t.2.val)]

theorem target_I03_weighted_core_global_field (w : BaseWeight A) (m : ℕ) (s t : T) :
    (I13OriginalWeightedTransport.targetTransport C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden L R0 Ra R2 H w m
      (I m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s)).val.2.val t =
      (∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F0 0 ν (coreEquiv R0.toNativeLinearTransport w s.1) t.1
            (A.projection (chart a) x)) x ∂(μ a)) +
      (1/2 : ℝ) * ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
        localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
          (fun x => F2 0 ν (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val))
            (J2 t.2.val) (A.projection (chart a) x)) x ∂(μ a) := by
  rw [I13OriginalWeightedTransport.target_core_application]
  change inner ℝ (I 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
    (targetEquiv R0 Ra H w s))
    (I 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden t) = _
  rw [target_I03_inner_global_field L C g hA hΓ hCov ν chart cutoff density μ
    hc hcompact hsub hd hcut hden R0 Ra R2 H 0 (targetEquiv R0 Ra H w s) t]
  change _ + (1/2 : ℝ) * ∑ a, (A.order (chart a) : ℝ)⁻¹ * ∫ x,
    localizedChartEnergy (A.domain (chart a)) (cutoff a) (density a)
      (fun x => F2 0 ν (J2 ((sdEquiv Ra H w s.2).val)) (J2 t.2.val)
        (A.projection (chart a) x)) x ∂(μ a) = _
  rw [I13OriginalPhysicalPairing.alternating_ordered_weight]
  rfl

end Target
end I13OriginalFiniteGlobalReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306

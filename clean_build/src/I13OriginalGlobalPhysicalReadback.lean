import I13OriginalGlobalTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalPhysicalPartitionReadback

/-! Physical readback of the global weighted transports. Every finite
partition below is constructed for the support of the particular compact
core pairing. All partitioned measures come from the same physical μ. -/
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
namespace I13OriginalGlobalPhysicalReadback
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets NativePositiveWeights NativePhysicalWeakAction NativeSobolevInclusions
open NativeCompactTestStages I13OriginalGlobalPairing I13OriginalGlobalTransport
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]

section Source
variable (R1 : NativeOrderedTensorData A V B 1)
local notation "Form" => globalFiniteJetPreInner (R := R1) L C g hA hΓ hCov
local notation "U" => sourceTransport L C g hA hΓ hCov μ R1
local notation "F" => globalJetPairingField (R := R1) L C g hA hΓ hCov

theorem source_core_integral (w : BaseWeight A) (m : ℕ)
    (s t : ActualNativeCores.Source A V B R1) :
    (U w m (coreInsertion (Form m μ) s)).val.2.val t =
      ∫ p, F 0 μ (coreEquiv R1.toNativeLinearTransport w s) t p ∂μ := by
  rw [source_core_weight, sourceRealization_core]

theorem source_core_norm_sq (w : BaseWeight A) (m : ℕ)
    (s : ActualNativeCores.Source A V B R1) :
    ‖U w m (coreInsertion (Form m μ) s)‖^2 = ∫ p, F m μ s s p ∂μ := by
  rw [source_norm, coreInsertion_norm_sq]
  rfl

theorem source_core_physical_partition (w : BaseWeight A) (m : ℕ)
    (s t : ActualNativeCores.Source A V B R1) :
    ∃ (S : Set M) (J : Finset S) (P : S → CompactChartPatch A)
      (Q : PhysicalPartition J P),
      IsCompact S ∧ tsupport (F 0 μ (coreEquiv R1.toNativeLinearTransport w s) t) ⊆ S ∧
      (U w m (coreInsertion (Form m μ) s)).val.2.val t =
        ∑ a : J, ∫ p, F 0 μ (coreEquiv R1.toNativeLinearTransport w s) t p
          ∂(partitionedMeasure Q μ a) := by
  obtain ⟨S,J,P,Q,hS,hF,hread⟩ := globalJetPairingField_has_physicalPartition L C g hA hΓ hCov
    0 μ (coreEquiv R1.toNativeLinearTransport w s) t
  refine ⟨S,J,P,Q,hS,hF,?_⟩
  rw [source_core_integral]
  exact hread

end Source

section Target
variable (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
local notation "T" => ActualNativeCores.Target A V B Ra H R0
local notation "Form" => globalExteriorFiniteJetPreInner L C g hA hΓ hCov
local notation "U" => targetTransport L C g hA hΓ hCov μ R0 Ra R2 H
local notation "F0" => globalJetPairingField (R := R0) L C g hA hΓ hCov
local notation "F2" => globalJetPairingField (R := R2) L C g hA hΓ hCov
local notation "J2" => alternatingCoreToOrdered Ra R2

theorem target_core_integral (w : BaseWeight A) (m : ℕ) (s t : T) :
    (U w m (coreInsertion (Form m μ R0 Ra R2 H) s)).val.2.val t =
      (∫ p, F0 0 μ (coreEquiv R0.toNativeLinearTransport w s.1) t.1 p ∂μ) +
      (1/2 : ℝ) * ∫ p, F2 0 μ (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val))
        (J2 t.2.val) p ∂μ := by
  rw [target_core_weight, targetRealization_core]
  change _ + (1/2 : ℝ) *
    (∫ p, F2 0 μ (J2 ((sdEquiv Ra H w s.2).val)) (J2 t.2.val) p ∂μ) = _
  rw [I13OriginalPhysicalPairing.alternating_ordered_weight]
  rfl

theorem target_core_norm_sq (w : BaseWeight A) (m : ℕ) (s : T) :
    ‖U w m (coreInsertion (Form m μ R0 Ra R2 H) s)‖^2 =
      (∫ p, F0 m μ s.1 s.1 p ∂μ) +
      (1/2 : ℝ) * ∫ p, F2 m μ (J2 s.2.val) (J2 s.2.val) p ∂μ := by
  rw [target_norm, coreInsertion_norm_sq]
  rfl

theorem target_core_physical_partition (w : BaseWeight A) (m : ℕ) (s t : T) :
    ∃ (S : Set M) (J : Finset S) (P : S → CompactChartPatch A)
      (Q : PhysicalPartition J P), IsCompact S ∧
      tsupport (F0 0 μ (coreEquiv R0.toNativeLinearTransport w s.1) t.1) ⊆ S ∧
      tsupport (F2 0 μ (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val)) (J2 t.2.val)) ⊆ S ∧
      (U w m (coreInsertion (Form m μ R0 Ra R2 H) s)).val.2.val t =
        ∑ a : J, ((∫ p, F0 0 μ (coreEquiv R0.toNativeLinearTransport w s.1) t.1 p
          ∂(partitionedMeasure Q μ a)) + (1/2 : ℝ) *
          ∫ p, F2 0 μ (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val)) (J2 t.2.val) p
            ∂(partitionedMeasure Q μ a)) := by
  classical
  let f0 := F0 0 μ (coreEquiv R0.toNativeLinearTransport w s.1) t.1
  let f2 := F2 0 μ (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val)) (J2 t.2.val)
  let S := tsupport f0 ∪ tsupport f2
  have h0 : IsCompact (tsupport f0) :=
    (globalJetPairingField_spec L C g hA hΓ hCov 0 μ _ _).2.1
  have h2 : IsCompact (tsupport f2) :=
    (globalJetPairingField_spec L C g hA hΓ hCov 0 μ _ _).2.1
  have hS : IsCompact S := h0.union h2
  have hs0 : tsupport f0 ⊆ S := Set.subset_union_left
  have hs2 : tsupport f2 ⊆ S := Set.subset_union_right
  obtain ⟨J,P,_,⟨Q⟩⟩ := physicalCompactPartition L hS
  refine ⟨S,J,P,Q,hS,hs0,hs2,?_⟩
  rw [target_core_integral]
  have hr0 := globalJetPairingField_physicalPartition L C g hA hΓ hCov 0 μ
    (coreEquiv R0.toNativeLinearTransport w s.1) t.1 Q hS.isClosed.measurableSet hs0
  have hr2 := globalJetPairingField_physicalPartition L C g hA hΓ hCov 0 μ
    (coreEquiv R2.toNativeLinearTransport w (J2 s.2.val)) (J2 t.2.val) Q hS.isClosed.measurableSet hs2
  change (∫ p, f0 p ∂μ) = _ at hr0
  change (∫ p, f2 p ∂μ) = _ at hr2
  change (∫ p, f0 p ∂μ) + (1/2 : ℝ) * ∫ p, f2 p ∂μ = _
  rw [hr0,hr2,Finset.sum_add_distrib,Finset.mul_sum]

end Target
end I13OriginalGlobalPhysicalReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306

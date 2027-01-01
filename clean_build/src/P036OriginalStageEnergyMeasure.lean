import P036OriginalCompactChartMeasure
import P036OriginalStageSupport

/-! Exact global-to-local energy identity for an actual original compact
native chart stage. The unchanged original pairing field vanishes outside
the stage's projected support and is integrated through the original
normalized chart measure. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalStageEnergyMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeCompactTestStages
open KnotHolonomy.P036OriginalTargetSpace
open KnotHolonomy.P036OriginalCompactChartMeasure
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
variable {q : ℕ}
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) q)

theorem pairingField_spec (m : ℕ) (s t : Core S q R) :
    Continuous (pairingField S hS m s t) ∧
      HasCompactSupport (pairingField S hS m s t) ∧
      Integrable (pairingField S hS m s t) (originalFullMeasure S) ∧
      ∀ i x, x ∈ (originalNativeAtlas S).domain i →
        pairingField S hS m s t ((originalNativeAtlas S).projection i x) =
          nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS) s t m i x := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact P036OriginalJetPairing.field_spec
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s t

theorem pairingField_nonneg (m : ℕ) (s : Core S q R) (p : Completion.Ambient d) :
    0 ≤ pairingField S hS m s s p := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact P036OriginalJetPairing.field_nonneg
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s p

variable (i : OriginalNativeChart S) (Q : Set (NativeE 4))
  (hQ : IsCompact Q) (hQU : Q ⊆ (originalNativeAtlas S).domain i)
variable (s : nativeChartStage R.toNativeLinearTransport i Q)

include hQ hQU in
theorem stageJet_zero (n : ℕ) (j : OriginalNativeChart S) (x : NativeE 4)
    (hx : x ∈ (originalNativeAtlas S).domain j)
    (hp : (originalNativeAtlas S).projection j x ∉ (originalNativeAtlas S).projection i '' Q) :
    orderedCovariantTensorJet (originalNativeConnection S hS) s.val n j x = 0 := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  have hproj : IsCompact ((originalNativeAtlas S).projection i '' Q) :=
    hQ.image_of_continuousOn (((originalNativeAtlas S).projection_continuous i).mono hQU)
  have h := orderedCovariantJetReadout_preserves_support
    (originalNativeConnection S hS) s.val ((originalNativeAtlas S).projection i '' Q)
    hproj s.property.2 n j x hx hp
  apply ContinuousMultilinearMap.ext
  intro v
  rw [orderedCovariantTensorJet_eq_raw (originalNativeConnection S hS) s.val
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS) n j x hx v]
  exact h v

include hQ hQU in
theorem stagePairingField_zero (m : ℕ) (p : Completion.Ambient d)
    (hp : p ∉ (originalNativeAtlas S).projection i '' Q) :
    pairingField S hS m s.val s.val p = 0 := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  obtain ⟨j,x,hx,rfl⟩ := (originalNativeAtlas S).covers p
  rw [(pairingField_spec S hS R m s.val s.val).2.2.2 j x hx]
  unfold nativeJetPairing
  apply Finset.sum_eq_zero
  intro n hn
  rw [stageJet_zero S hS R i Q hQ hQU s n j x hx hp]
  simp [nativeOrderedPairing]

include hQ hQU in
theorem stageInner_eq_restrictedIntegral (m : ℕ) :
    (orderedForm S hS m q R).inner s.val s.val =
      ∫ p in (originalNativeAtlas S).projection i '' Q,
        pairingField S hS m s.val s.val p ∂originalFullMeasure S := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  have hproj : IsCompact ((originalNativeAtlas S).projection i '' Q) :=
    hQ.image_of_continuousOn (((originalNativeAtlas S).projection_continuous i).mono hQU)
  change (∫ p, pairingField S hS m s.val s.val p ∂originalFullMeasure S) = _
  rw [← integral_indicator hproj.measurableSet]
  congr 1
  funext p
  by_cases hp : p ∈ (originalNativeAtlas S).projection i '' Q
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, stagePairingField_zero S hS R i Q hQ hQU s m p hp]

include hQ hQU in
/-- SAME original global inner product equals the integral of the SAME
native finite covariant energy in the actual compact chart measure. -/
theorem stageInner_eq_chartIntegral (m : ℕ) (D : CompactChartMeasure S i Q) :
    (orderedForm S hS m q R).inner s.val s.val =
      ∫ x, nativeJetPairing (originalNativeConnection S hS) (originalNativeMetric S hS)
        s.val s.val m i x ∂D.measure := by
  rw [stageInner_eq_restrictedIntegral S hS R i Q hQ hQU s m, ← D.map_actual]
  rw [integral_map D.measurableProjection
    (pairingField_spec S hS R m s.val s.val).1.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [D.ae_mem] with x hx
  exact (pairingField_spec S hS R m s.val s.val).2.2.2 i x (D.domain_subset hx)

#print axioms stagePairingField_zero
#print axioms stageInner_eq_chartIntegral
end KnotHolonomy.P036OriginalStageEnergyMeasure


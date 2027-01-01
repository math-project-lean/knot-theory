import GeometryStageInstances
import P053RetainedConnection
import P053I06NativeMaps

/-! The actual retained normalized adjoint, calibrated to the original
I02 connection on S. Neither native Pdag covariance nor reconstruction
commutation is an input. The I06 inverse maps retain the original density
and the genuine SD target. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets P038Geometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

namespace P053.ConnectionEquality
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : (A).Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C D : LocalConnectionCoefficients A V) (i : (A).Chart) (z : (A).Model)
  (hc : C.coefficient i z = D.coefficient i z)
  (hΓ : C.christoffel i z = D.christoffel i z)

include hc hΓ

theorem orderedCovariantTensor_eq {q : ℕ} (T : (A).Model → NativeOrdered (A).dimension q (V i)) :
    orderedCovariantTensor C i T z = orderedCovariantTensor D i T z := by
  ext a
  simp only [orderedCovariantTensor_apply,hc,hΓ]

theorem nativeNormalizedAdjoint_eq (g : NativeMetricData A)
    (f : (A).Model → V i × NativeAlternating (A).dimension 2 (V i)) :
    nativeNormalizedAdjoint g C i f z = nativeNormalizedAdjoint g D i f z := by
  unfold nativeNormalizedAdjoint
  rw [orderedCovariantTensor_eq C D i z hc hΓ,
    orderedCovariantTensor_eq C D i z hc hΓ]
end P053.ConnectionEquality

namespace P053.RetainedNativeAdjoint
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
local instance retainedColourNorm : NormedAddCommGroup ASDAdjoint.AdjointModel := inferInstance
local instance retainedColourInner : InnerProductSpace ℝ ASDAdjoint.AdjointModel := inferInstance
local instance retainedColourSpace : NormedSpace ℝ ASDAdjoint.AdjointModel :=
  (inferInstance : InnerProductSpace ℝ ASDAdjoint.AdjointModel).toNormedSpace
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
variable (L : NativeAtlasLaws (originalNativeAtlas S))
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))

@[instance_reducible] private def retainedSourceAddGroup :=
  letI := S.completion.ambientT2
  P038.StageInstances.linearCoreAddGroup (A := originalNativeAtlas S)
    (F := fun (_ : OriginalNativeChart S) => NativeOrdered 4 1 ASDAdjoint.AdjointModel)
    R1.toNativeLinearTransport
attribute [local instance] retainedSourceAddGroup

@[instance_reducible] private def retainedScalarAddGroup :=
  letI := S.completion.ambientT2
  P038.StageInstances.scalarCoreAddGroup R0
attribute [local instance] retainedScalarAddGroup

@[instance_reducible] private def retainedSelfDualAddGroup :=
  letI := S.completion.ambientT2
  P038.StageInstances.selfDualAddGroup Ra H
attribute [local instance] retainedSelfDualAddGroup

@[instance_reducible] private def retainedTargetAddGroup :=
  (inferInstance : AddCommGroup
    (ActualNativeCores.Scalar (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) R0 ×
      ActualNativeCores.SelfDual (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) Ra H))
attribute [local instance] retainedTargetAddGroup


def coreAdjoint : (ActualNativeCores.Target (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) Ra H R0) →ₗ[ℝ] (ActualNativeCores.Source (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) R1) := by
  letI := S.completion.ambientT2
  exact DeckConnection.coreAdjoint (originalNativeAtlas S) L (OriginalNativeColour S) (originalNativeAdjoint S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS) R0 Ra R1 H (originalUnifiedCoefficient_smooth S hS) (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS)

/-- Readback in the original reference and original metric Christoffel
coefficient, with all covariant slots and normalisation factors present. -/
theorem coreAdjoint_original (a : (ActualNativeCores.Target (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) Ra H R0)) (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).Model) (hz : z ∈ ((originalNativeAtlas S)).domain i) :
    letI := S.completion.ambientT2
    (coreAdjoint S hS L R0 Ra R1 H a).val i z =
      nativeNormalizedAdjoint (originalNativeMetric S hS) (originalNativeConnection S hS) i
        (fun y => ((a.1.val i y) Fin.elim0,a.2.val.val i y)) z := by
  letI := S.completion.ambientT2
  exact (DeckConnection.coreAdjoint_readback (originalNativeAtlas S) L (OriginalNativeColour S) (originalNativeAdjoint S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS) R0 Ra R1 H (originalUnifiedCoefficient_smooth S hS) (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS) a i z hz).trans
    (ConnectionEquality.nativeNormalizedAdjoint_eq (P053.DeckConnection.actualConnection (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)) (originalNativeConnection S hS) i z rfl
      (RetainedConnection.original_tangent S hS i z hz) (originalNativeMetric S hS) _)

variable (targetFrame : letI := S.completion.ambientT2
  ∀ i, ∀ z : ((originalNativeAtlas S)).domain i,
  NativeChartLocalization.genuineTargetFibre H (originalNativeMetric S hS) (originalNativeAdjoint S) i z ≃L[ℝ] NativeE 12)

def originalI06 : letI := S.completion.ambientT2
    I06Data (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) H (originalNativeMetric S hS) := by
  letI := S.completion.ambientT2
  exact I06.actual (fun _ => 12) (fun _ => 12)
    (fun i z => actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z) targetFrame

theorem source_on_domain (i : ((originalNativeAtlas S)).Chart) (z : ((originalNativeAtlas S)).Model) (hz : z ∈ ((originalNativeAtlas S)).domain i) :
    letI := S.completion.ambientT2
    I07I06FibreMaps.source (originalI06 S hS H targetFrame) i z =
      Real.sqrt (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z) •
        (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).toContinuousLinearMap := by
  letI := S.completion.ambientT2
  rw [show I07I06FibreMaps.source (originalI06 S hS H targetFrame) i z =
      I07I06FibreMaps.sourceAt (originalI06 S hS H targetFrame) i ⟨z,hz⟩ from
        I07I06FibreMaps.source_on_chart _ i ⟨z,hz⟩]
  rfl

theorem source_smooth (i : ((originalNativeAtlas S)).Chart) :
    letI := S.completion.ambientT2
    ContDiffOn ℝ ∞ (I07I06FibreMaps.source (originalI06 S hS H targetFrame) i) (((originalNativeAtlas S)).domain i) := by
  letI := S.completion.ambientT2
  letI : IsBoundedSMul ℝ (NativeOrdered 4 1 ((OriginalNativeColour S) i) →L[ℝ] NativeE 12) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := NativeOrdered 4 1 ((OriginalNativeColour S) i) →L[ℝ] NativeE 12)
  letI : IsBoundedSMul ℝ
      (NativeOrdered (originalNativeAtlas S).dimension 1 (OriginalNativeColour S i) →L[ℝ]
        NativeE ((originalNativeAtlas S).dimension * 3)) := by
    change IsBoundedSMul ℝ (NativeOrdered 4 1 (OriginalNativeColour S i) →L[ℝ] NativeE 12)
    infer_instance
  have hs : ContDiffOn ℝ ∞ (fun z =>
      Real.sqrt (NativeChartWeakJets.nativeMetricDensity (originalNativeMetric S hS) i z) •
        (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).toContinuousLinearMap) (((originalNativeAtlas S)).domain i) :=
    ((I06956.metricDensity_smooth (originalNativeMetric S hS) i).sqrt
      (fun z hz => (I06956.metricDensity_positive (originalNativeMetric S hS) i z hz).ne')).smul
        (actualSourceFrame_smooth (originalNativeMetric S hS) (originalNativeAdjoint S) i)
  apply hs.congr
  intro z hz
  exact source_on_domain S hS H targetFrame i z hz

#print axioms coreAdjoint_original
#print axioms source_smooth
end P053.RetainedNativeAdjoint

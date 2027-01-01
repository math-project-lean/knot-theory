import GeometryTargetChartCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.StageInstances
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}

@[instance_reducible] def linearCoreAddGroup
    {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport A F) : AddCommGroup (NativeCompactCore.Core A F R) := by
  letI (i : A.Chart) : AddCommGroup (F i) := (inferInstance : NormedAddCommGroup (F i)).toAddCommGroup
  exact Submodule.addCommGroup _

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V}

@[instance_reducible] def scalarCoreAddGroup (R0 : NativeOrderedTensorData A V Adj 0) :
    AddCommGroup (ActualNativeCores.Scalar A V Adj R0) := linearCoreAddGroup R0.toNativeLinearTransport

@[instance_reducible] def selfDualAddGroup (Ra : NativeAlternatingTensorData A V Adj 2) (H : NativeHodgeTwoData A V) :
    AddCommGroup (ActualNativeCores.SelfDual A V Adj Ra H) := by
  letI : AddCommGroup (NativeCompactCore.Core A (fun j => NativeAlternating A.dimension 2 (V j)) Ra.toNativeLinearTransport) :=
    linearCoreAddGroup Ra.toNativeLinearTransport
  exact Submodule.addCommGroup _

@[instance_reducible] def orderedAddGroup {q : ℕ} (Rq : NativeOrderedTensorData A V Adj q) (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (P038.RawChartCore.Stage Rq i K) := by
  letI : AddCommGroup (NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport) :=
    linearCoreAddGroup Rq.toNativeLinearTransport
  exact Submodule.addCommGroup _

@[instance_reducible] def orderedModule {q : ℕ} (Rq : NativeOrderedTensorData A V Adj q) (i : A.Chart) (K : Set A.Model) :
    Module ℝ (P038.RawChartCore.Stage Rq i K) := inferInstance

@[instance_reducible] def targetAddGroup
    (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
    (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (P038.TargetChartCore.Stage R0 Ra R2 H i K) := by
  letI : AddCommGroup (ActualNativeCores.Scalar A V Adj R0) := scalarCoreAddGroup R0
  letI : AddCommGroup (ActualNativeCores.SelfDual A V Adj Ra H) := selfDualAddGroup Ra H
  exact Submodule.addCommGroup _

@[instance_reducible] def targetModule
    (R0 : NativeOrderedTensorData A V Adj 0) (Ra : NativeAlternatingTensorData A V Adj 2)
    (R2 : NativeOrderedTensorData A V Adj 2) (H : NativeHodgeTwoData A V) (i : A.Chart) (K : Set A.Model) :
    Module ℝ (P038.TargetChartCore.Stage R0 Ra R2 H i K) := inferInstance
end P038.StageInstances

import P053NativeTargetLocalizedReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
namespace P053.NativeTargetLocalizedValueReadback
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
  (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
local notation "Core" => ActualNativeCores.Target A V B Ra H R0
local instance : AddCommGroup Core := inferInstance
local instance (i : A.Chart) (K : Set A.Model) :
    AddCommGroup (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetAddGroup R0 Ra R2 H i K
local instance (i : A.Chart) (K : Set A.Model) :
    Module ℝ (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetModule R0 Ra R2 H i K
variable (i : A.Chart) (K : Set A.Model) (rho : M → ℝ)
  (hrho : ∀ j, ContDiffOn ℝ ∞ (fun z => rho (A.projection j z)) (A.domain j))
  (hcoord : ∀ z ∈ A.domain i, z ∉ K → rho (A.projection i z) = 0)
  (hsupp : tsupport rho ⊆ A.projection i '' K)


theorem nativeField_localize_of_value (a : Core) (z : A.Model)
    (c : ℝ) (hc : rho (A.projection i z) = c) :
    P038.TargetChartCore.nativeField R0 Ra R2 H i K
      (NativeTargetLocalizedStage.localize R0 Ra R2 H i K rho hrho hcoord hsupp a) z =
      c • (a.1.val i z, a.2.val.val i z) := by
  exact (NativeTargetLocalizedReadback.nativeField_localize R0 Ra R2 H i K rho hrho hcoord hsupp a z).trans
    (congrArg (fun r : ℝ => r • (a.1.val i z, a.2.val.val i z)) hc)

#print axioms nativeField_localize_of_value
end P053.NativeTargetLocalizedValueReadback

import P053RetainedTargetMatrices
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
variable (i : (originalNativeAtlas S).Chart) (K : Set (NativeE 4)) (hK : IsCompact K) (hKU : K ⊆ (originalNativeAtlas S).domain i)
  (c : NativeCutoff (originalNativeAtlas S) i K) (m : ℕ)
local notation "J" => physicalInsertion S hS i K m
local notation "T" => rawChart S hS i K hK hKU m

local notation "Rm" => matrix S hS i
local notation "Sm" => inverseMatrix S hS i
local notation "hRm" => matrix_smooth S hS i
local notation "hSm" => inverseMatrix_smooth S hS i

def chartCore : Stage S hS i K →ₗ[ℝ]
    SchwartzGraphCompletion 4 12 m :=
  (P038.ChartMatrixTransport.multiplier c Rm hRm m).toLinearMap.comp
    (rawChart S hS i K hK hKU m)

theorem chartCore_inverse (s : Stage S hS i K) :
    P038.ChartMatrixTransport.multiplier c Sm hSm m
      (chartCore S hS i K hK hKU c m s) = T s :=
  P038.ChartMatrixTransport.multiplier_core_inverse c Rm Sm hRm hSm m
    (P038.TargetChartCore.schwartz (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K hK hKU
      (fixedCoordinates S hS i) s)
    (P038.TargetChartCore.field_zero_outside (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K
      (fixedCoordinates S hS i) s)
    (fun z hz => matrix_inverse_on_core S hS i K s z (hKU hz))

#print axioms chartCore_inverse
end P053.RetainedTargetLocalized

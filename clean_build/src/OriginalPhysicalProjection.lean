import JetOutput
import K036OutgoingMixed
import CapSupport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 12288

namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P036OriginalGlobalNormalization
open KnotHolonomy.P036OriginalDifferentialCore
open NativeFiniteJets NativePositiveWeights NativeInvariantSmoothing NativeTargetJets

open KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalPhysicalSelfDualOutput
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open ASDAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega₁ : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega₁) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (w : BaseWeight (originalNativeAtlas S)) (s : OriginalCore S 1 R1)

local notation "Hodge" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "Output" => Analytic.A07.targetCore S hS R0 Ra
local notation "Op" => Knot036.Atlas.runLinear (KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra w) s


theorem original_projected_physical :
    let t : Output := Knot036.Atlas.runLinear (KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra w) s
    (physicalTensor S R0 t.1 =
      fun q => -((w.val q.val)⁻¹ • nativeTensorTraceLast S.metricData.metric (weightedFirst S R1 w s) q)) ∧
    (physicalTensor S R2 (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val) =
      fun q => Real.sqrt 2 • ((w.val q.val)⁻¹ •
        KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeTensorSelfDualOutput S.bundle S.metricData.metric (weightedFirst S R1 w s) q)) := by
  let t : Output := (Op)
  let B := physicalTensorLinear S R0
  let J := OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 (Hodge)
  let C := (physicalTensorLinear S R2).comp J
  have hScalar := scalar_physical S hS R0 R1 R2 Ra w s
  have hTwo := two_physical S hS R0 R1 R2 Ra w s
  have hNeg : -B t.1 =
      fun q => (w.val q.val)⁻¹ • nativeTensorTraceLast S.metricData.metric (weightedFirst S R1 w s) q := by
    have hLinear := B.map_neg t.1
    k036_done hLinear.symm.trans hScalar
  have hScaled : (Real.sqrt 2)⁻¹ • C t.2 =
      fun q => (w.val q.val)⁻¹ •
        KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeTensorSelfDualOutput S.bundle S.metricData.metric (weightedFirst S R1 w s) q := by
    have hLinear := C.map_smul ((Real.sqrt 2)⁻¹) t.2
    k036_done hLinear.symm.trans hTwo
  have hCancel := congrArg (fun T : CovariantTensor S.bundle 0 => -T) hNeg
  rw [neg_neg] at hCancel
  have hCancel₂ := congrArg (fun T : CovariantTensor S.bundle 2 => Real.sqrt 2 • T) hScaled
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hUnit := smul_inv_smul₀ hn (C t.2)
  refine ⟨?_, ?_⟩
  · k036_done hCancel
  · k036_done hUnit.symm.trans hCancel₂

#print axioms original_projected_physical

end Knot036.Cutoff
end

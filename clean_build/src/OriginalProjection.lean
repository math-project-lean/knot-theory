import JetOutput
import K036TargetAllOrders
import K036PhysicalDiagonals
import K036IncomingDeep
import K036OutgoingDeep
import K036OutgoingMixed
import NeckPieces
import K036PhysicalMixed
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

open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.TargetProjection

private theorem normalize_two {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : V}
    (h : (Real.sqrt 2)⁻¹ • a = b) : a = Real.sqrt 2 • b := by
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h' := congrArg (fun c : V => Real.sqrt 2 • c) h
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at h'
  exact h'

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


theorem original_projected (i : OriginalNativeChart S) (x : Model 4)
    (hx : x ∈ (originalNativeAtlas S).domain i) :
    let t : Output := Knot036.Atlas.runLinear (KnotHolonomy.P036OriginalDifferentialCore.operatorCore S hS R0 R1 R2 Ra w) s
    (t.1.val i x Fin.elim0, t.2.val.val i x) =
      project (originalNativeMetric S hS) (Hodge) i x
        ((w.val ((originalNativeAtlas S).projection i x))⁻¹ •
          orderedCovariantTensor (originalNativeConnection S hS) i
            ((coreEquiv R1.toNativeLinearTransport w s).val i) x) := by
  let t : Output := (Op)
  let c := (w.val ((originalNativeAtlas S).projection i x))⁻¹
  let dt := orderedCovariantTensor (originalNativeConnection S hS) i
    ((coreEquiv R1.toNativeLinearTransport w s).val i) x
  let trace := metricTrace (originalNativeMetric S hS) i x dt
  let sd := nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S) (Hodge) i x
    (realAlternationLinear 4 2 (OriginalNativeColour S i) dt)
  have hr₀ := operatorCore_scalar_native S hS R0 R1 R2 Ra w s i x hx
  have hr₂ := operatorCore_sd_native S hS R0 R1 R2 Ra w s i x hx
  have h₀ : -t.1.val i x Fin.elim0 = c • trace := by
    k036_done hr₀
  have h₂ : (Real.sqrt 2)⁻¹ • t.2.val.val i x = c • sd := by
    k036_done hr₂
  change (t.1.val i x Fin.elim0, t.2.val.val i x) =
    project (originalNativeMetric S hS) (Hodge) i x (c • dt)
  rw [map_smul]
  apply Prod.ext
  · change t.1.val i x Fin.elim0 = c • (-trace)
    simpa only [neg_neg, smul_neg] using (congrArg (fun a => -a) h₀)
  · change t.2.val.val i x = c • (Real.sqrt 2 • sd)
    exact (normalize_two h₂).trans (smul_comm (Real.sqrt 2) c sd)

#print axioms original_projected

end Knot036.Cutoff
end

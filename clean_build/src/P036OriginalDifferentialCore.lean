import P036OriginalCoreWeightReadback
import P053N12RawTargetOriginalNativeHodgeLawsData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A07

/-! The actual original reference differential on full-native compact cores.
The original I13 weighting and accepted GG37 normalization are each applied
once. Physical target readback is the same A07 map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalDifferentialCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactCore NativePositiveWeights NativeFiniteJets NativeInvariantSmoothing
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P036OriginalCovariantCore
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.TargetProjection
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.P036OriginalGlobalNormalization
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local notation "Hstar" => hodge S hS
local notation "HLaw" => KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra
local notation "Src" => OriginalCore S 1 R1
local notation "Tgt" => Analytic.A07.targetCore S hS R0 Ra
local notation "Conn" => originalNativeConnection S hS
local notation "gNative" => originalNativeMetric S hS

/-- The unchanged positive trace plus genuine projected unaveraged alternation. -/
def ordinaryProjection : OriginalCore S 2 R2 →ₗ[ℝ] Tgt :=
  (scalarFlip R0 Ra Hstar).toLinearMap.comp
    (targetProjection gNative R0 R2 Ra Hstar HLaw)

def ordinaryCore : Src →ₗ[ℝ] Tgt :=
  (ordinaryProjection S hS R0 R2 Ra).comp (firstLinear S hS R1 R2)

def weightedOrdinaryCore (w : BaseWeight (originalNativeAtlas S)) : Src →ₗ[ℝ] Tgt :=
  (targetEquiv R0 Ra Hstar w).symm.toLinearMap.comp
    ((ordinaryCore S hS R0 R1 R2 Ra).comp
      (coreEquiv R1.toNativeLinearTransport w).toLinearMap)

/-- Analytic genuine target convention; A07 uses the inverse exactly once. -/
def operatorCore (w : BaseWeight (originalNativeAtlas S)) : Src →ₗ[ℝ] Tgt :=
  (toRaw S R0 Ra Hstar).symm.toLinearMap.comp
    (weightedOrdinaryCore S hS R0 R1 R2 Ra w)

theorem operatorCore_toRaw (w : BaseWeight (originalNativeAtlas S)) (s : Src) :
    toRaw S R0 Ra Hstar (operatorCore S hS R0 R1 R2 Ra w s) =
      weightedOrdinaryCore S hS R0 R1 R2 Ra w s :=
  (toRaw S R0 Ra Hstar).apply_symm_apply _

theorem operatorCore_scalar_native (w : BaseWeight (originalNativeAtlas S)) (s : Src)
    (i : OriginalNativeChart S) (x : Model 4)
    (hx : x ∈ (originalNativeAtlas S).domain i) :
    (toRaw S R0 Ra Hstar (operatorCore S hS R0 R1 R2 Ra w s)).1.val i x Fin.elim0 =
      (w.val ((originalNativeAtlas S).projection i x))⁻¹ •
        metricTrace gNative i x (orderedCovariantTensor Conn i
          ((coreEquiv R1.toNativeLinearTransport w s).val i) x) := by
  rw [operatorCore_toRaw]
  change (w.val ((originalNativeAtlas S).projection i x))⁻¹ •
      (scalarFlip R0 Ra Hstar (targetProjection gNative R0 R2 Ra Hstar HLaw
        (firstCore S hS R1 R2 (coreEquiv R1.toNativeLinearTransport w s)))).1.val i x Fin.elim0 = _
  rw [scalarFlip_targetProjection_scalar, firstCore_read S hS R1 R2 _ i x hx]

theorem operatorCore_sd_native (w : BaseWeight (originalNativeAtlas S)) (s : Src)
    (i : OriginalNativeChart S) (x : Model 4)
    (hx : x ∈ (originalNativeAtlas S).domain i) :
    (toRaw S R0 Ra Hstar (operatorCore S hS R0 R1 R2 Ra w s)).2.val.val i x =
      (w.val ((originalNativeAtlas S).projection i x))⁻¹ •
        nativeSelfDualProjection (originalNativeAtlas S) (OriginalNativeColour S) Hstar i x
          (NativeInvariantSmoothing.realAlternationLinear 4 2 (OriginalNativeColour S i)
            (orderedCovariantTensor Conn i ((coreEquiv R1.toNativeLinearTransport w s).val i) x)) := by
  rw [operatorCore_toRaw]
  change (w.val ((originalNativeAtlas S).projection i x))⁻¹ •
      (scalarFlip R0 Ra Hstar (targetProjection gNative R0 R2 Ra Hstar HLaw
        (firstCore S hS R1 R2 (coreEquiv R1.toNativeLinearTransport w s)))).2.val.val i x = _
  rw [scalarFlip_targetProjection_sd, firstCore_read S hS R1 R2 _ i x hx]
  rfl

/-- The actual A07 consumer before quotient completion. -/
def originalTargetOutput (w : BaseWeight (originalNativeAtlas S)) :=
  (Analytic.A07.coreMap S hS R0 Ra R2).comp (operatorCore S hS R0 R1 R2 Ra w)

theorem originalTargetOutput_value (w : BaseWeight (originalNativeAtlas S)) (s : Src) :
    (originalTargetOutput S hS R0 R1 R2 Ra w s).val =
      Analytic.A07.rawJetMap S hS R0 Ra R2 (operatorCore S hS R0 R1 R2 Ra w s) := rfl

#print axioms ordinaryCore
#print axioms operatorCore
#print axioms operatorCore_scalar_native
#print axioms operatorCore_sd_native
#print axioms originalTargetOutput
end KnotHolonomy.P036OriginalDifferentialCore

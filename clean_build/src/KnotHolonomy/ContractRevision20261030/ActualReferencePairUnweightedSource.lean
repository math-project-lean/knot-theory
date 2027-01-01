import KnotHolonomy.ContractRevision20261030.ActualReferencePairCoreReadout
import KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit
import KnotHolonomy.ContractRevision20261030.ActualH0SelfDualOutputMap

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Remove the SAME actual logarithmic multiplier from the literal pair
output, keeping only the scalar trace and self-dual exterior components
needed by the local first-order system. Both resulting components are
bounded maps into the original H0 carriers. On the original m-core they
represent the actual unweighted reference derivative of that same core.

The original Raw, order, source, genuine high target, Regular profile,
and existing uniform epsilon/C(delta) estimate are unchanged. In
particular no arbitrary H0 logarithmic output is asserted to lie in the
auxiliary high-target closure, and no rough derivative is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairUnweightedSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.TraceLinearMap
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior
open ActualReferencePairClosure ActualReferencePairCoreReadout ActualReferencePairLogTensor
open ActualReferenceFirstTensorSplit ActualAuxiliaryTargetH0Linear ActualH0SelfDualOutputMap

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

private theorem physicalH0_sub (p : ℕ)
    (v w : OriginalTensorSobolevModule S p 0) (A B : CovariantTensor S.bundle p)
    (hv : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) v A)
    (hw : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) w B) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) (v-w) (A-B) := by
  have hn := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1) (-1 : ℝ) w B hw
  have ha := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
    v ((-1 : ℝ) • w) A ((-1 : ℝ) • B) hv hn
  change PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
    (v + (-1 : ℝ) • w) (fun q => A q + (-1 : ℝ) • B q) at ha
  have hphysical : (fun q => A q + (-1 : ℝ) • B q) = A-B := by
    funext q
    exact (congrArg (fun T => A q + T) (neg_one_smul ℝ (B q))).trans
      (sub_eq_add_neg (A q) (B q)).symm
  rw [hphysical] at ha
  simpa only [neg_one_smul,sub_eq_add_neg] using ha

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualReferencePairScalarSourceMap
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 0 0 :=
  (actualLowerTargetScalarH0Map S).comp (actualReferencePairOutput S D0) -
    (originalSobolevTraceMap S hS 0 0).comp (actualReferencePairLogTensorMap S hS hphi D0)

def actualReferencePairTwoSourceMap
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 2 0 :=
  (actualLowerTargetTwoH0Map S).comp (actualReferencePairOutput S D0) -
    (actualH0SelfDualOutputMap S hS).comp (actualReferencePairLogTensorMap S hS hphi D0)

private theorem pairUnweighted_physical_of_components
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0)
    (D W : CovariantTensor S.bundle 2)
    (hout :
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
        (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
        (nativeTensorTraceLast S.metricData.metric (D+W)) ∧
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
        (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric (D+W)))
    (hlog :
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
        (actualReferencePairLogTensorMap S hS hphi D0 x) W) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualReferencePairScalarSourceMap S hS hphi D0 x)
      (nativeTensorTraceLast S.metricData.metric D) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairTwoSourceMap S hS hphi D0 x)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) := by
  have htrace := originalSobolevTraceMap_physical S hS 0 0
    (actualReferencePairLogTensorMap S hS hphi D0 x) W hlog
  have hsd := actualH0SelfDualOutputMap_physical S hS
    (actualReferencePairLogTensorMap S hS hphi D0 x) W hlog
  have h0 := physicalH0_sub S 0
    (actualLowerTargetScalarH0Map S (actualReferencePairOutput S D0 x))
    (originalSobolevTraceMap S hS 0 0 (actualReferencePairLogTensorMap S hS hphi D0 x))
    (nativeTensorTraceLast S.metricData.metric (D+W))
    (nativeTensorTraceLast S.metricData.metric W) hout.1 htrace
  have h2 := physicalH0_sub S 2
    (actualLowerTargetTwoH0Map S (actualReferencePairOutput S D0 x))
    (actualH0SelfDualOutputMap S hS (actualReferencePairLogTensorMap S hS hphi D0 x))
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric (D+W))
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric W) hout.2 hsd
  rw [nativeTensorTraceLast_add,add_sub_cancel_right] at h0
  rw [actualH0_nativeSelfDualOutput_add,add_sub_cancel_right] at h2
  simpa only [actualReferencePairScalarSourceMap,actualReferencePairTwoSourceMap,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply] using And.intro h0 h2

theorem actualReferencePair_unweightedCore_physical
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    let D := nativeCovariantTensor AdjointModel S.metricData.metric
      S.nativeAdjoint.val b.val.val b.val.property.1
    let x := actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1)
      (actualReferencePairScalarSourceMap S hS hphi D0 x)
      (nativeTensorTraceLast S.metricData.metric D) ∧
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairTwoSourceMap S hS hphi D0 x)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric D) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let x := actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b)
  let D := nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val b.val.val b.val.property.1
  let W := nativeLogTensor S.bundle S.weight b.val.val
  have hout := actualReferencePairOutput_core_physical S hS D0 b hphi hD0
  have hlog := actualReferencePairLogTensor_core_physical S hS D0 b hphi
  have hsplit : nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight = D+W :=
    actualReferenceFirstTensor_split S b.val.val b.val.property.1
  dsimp only at hout
  rw [hsplit] at hout
  exact pairUnweighted_physical_of_components S hS hphi D0 x D W hout hlog

#print axioms actualReferencePairScalarSourceMap
#print axioms actualReferencePairTwoSourceMap
#print axioms actualReferencePair_unweightedCore_physical
end KnotHolonomy.ContractRevision20261030.ActualReferencePairUnweightedSource
end

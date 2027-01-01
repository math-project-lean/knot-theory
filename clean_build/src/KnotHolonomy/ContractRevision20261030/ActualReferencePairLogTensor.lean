import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.ActualCanonicalChartL2Map

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original log-weight contribution on a pair limit is obtained from
the existing SAME order-zero bounded multiplier. Its physical tensor is
nativeLogTensor for every original physical representative. Hence local
weak rows can subtract this actual H0 tensor and use the already proved
reference principal system, without a new log-weight coefficient theory
or multiplication by an inverse weight.

No claim is made that the log contribution of every arbitrary original
H0 tensor belongs to the auxiliary genuine output closure. Only the
literal local tensor readouts needed by the weak equation are supplied.
Its bounds may depend on the admitted profile; the earlier uniform
epsilon/C(delta) pair estimate is unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairLogTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoreAlgebra
open KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap
open KnotHolonomy.ContractRevision20261021.ActualWeightLogGraphTerm
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualReferencePairClosure ActualCanonicalChartL2Map

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualReferencePairLogTensorMap
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    actualReferencePairSpace S D0 →L[ℝ] OriginalTensorSobolevModule S 2 0 :=
  (actualWeightLogTensorMap S hphi hS 0).comp (actualReferencePairValue S D0)

theorem actualReferencePairLogTensor_norm_bound
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) :
    ‖actualReferencePairLogTensorMap S hS hphi D0 x‖ ≤
      (actualWeightLogTensorBound S hphi hS 0).toReal*‖actualReferencePairValue S D0 x‖ :=
  actualWeightLogTensorMap_bound S hphi hS 0 (actualReferencePairValue S D0 x)

/-- Every original physical representative gives the same actual
log-weight tensor; no smoothness of the rough representative is used. -/
theorem actualReferencePairLogTensor_physical
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (b : CovariantTensor S.bundle 1)
    (hb : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) b) :
    PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1)
      (actualReferencePairLogTensorMap S hS hphi D0 x) (nativeLogTensor S.bundle phi b) := by
  have h := actualWeightLogTensorMap_physical S hphi hS 0 (actualReferencePairValue S D0 x) b hb
  rw [actualWeightLogTensorProduct_eq_nativeLogTensor S hphi b] at h
  exact h

theorem actualReferencePairLogTensor_testPairing_continuous
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin coefficientDimension)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.chartDomain
      AdjointModel (V := Fiber S.bundle) q)
    (test : Model 4 → ℝ) (htest : ContinuousOn test P)
    (hsupport : ∀ z, z ∉ P → test z = 0) :
    Continuous (fun x : actualReferencePairSpace S D0 =>
      ∫ z, actualCanonicalChartScalar S hS q 2 0 0 index out
        (actualReferencePairLogTensorMap S hS hphi D0 x) z*test z) :=
  (actualCanonicalChart_testPairing_continuous S hS q 2 0 0 index out P hP hPU
    test htest hsupport).comp (actualReferencePairLogTensorMap S hS hphi D0).continuous

#print axioms actualReferencePairLogTensor_norm_bound
#print axioms actualReferencePairLogTensor_physical
#print axioms actualReferencePairLogTensor_testPairing_continuous
end KnotHolonomy.ContractRevision20261030.ActualReferencePairLogTensor
end

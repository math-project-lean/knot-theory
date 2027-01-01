import P053KernelApplication
import K036RetainedIntegral
import K036InverseRetainedAtChart

set_option linter.unusedSectionVars false
/-! Preserved helper: P043GlobalCompactSourceBound. -/
section P043GlobalRetainedEnergyAssemblyPart8


/-! A genuine global bound for the actual original A→C source column.
Its scalar budget is produced from the unchanged compact metric, all
local readbacks come from the actual canonical f-gluing, and integration
uses the exact original retained physical measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore (physicalJetMapLinear physicalJetMapLinear_norm_sq)
open P043NativeTensorAlgebra NativeFiniteJets P036OriginalTargetDensity P037OriginalSourceSections
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

def family (a : OriginalCore S 1 R) :
    P043RotationFullOrderedSection.Data
      (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) 1 :=
  P043RotationFullOrderedSection.one
    (P043RotationCanonicalSection.multipliedFull w.Q.D7.charts
      (P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R a) f)
    (P043RotationCompactOriginal.one_smooth x d n S hn anchor w hS hAb pos hR R a)
#print axioms family

variable (a : OriginalCore S 1 R)
local notation "one" => P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R a
local notation "src" => P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R a
local notation "F" => family x d n S hn anchor w hS hAb pos hR R a

theorem family_zero (i : J) (z : E4)
    (hf : f ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)=0) :
    (F).value i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hEval : (F).value i z v = one i z (v 0) :=
    continuousMultilinearCurryFin1_symm_apply _ _
  let core := P037OriginalSourceSections.canonicalOne src i z
  have hScale := congrArg (fun c : ℝ => c • core) hf
  have hZero : (0 : ℝ) • core = 0 := zero_smul ℝ core
  exact hEval.trans
    (congrArg (fun L : E4 →L[ℝ] AdjointModel => L (v 0)) (hScale.trans hZero))

theorem family_retained (j : P026NoncapBundle.Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain) :
    (F).value (.inr (.inr j)) z=
      f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        P043RotationNoncap.ordered x d n S R a j z := by
  let j0 : AllRetainedIndex x d n S := ⟨.inr (.inr j),⟨j,rfl⟩⟩
  let rho := f ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z)
  let raw := P043RotationNoncap.ordered x d n S R a j z
  have hOne := P043RotationCanonicalSection.multipliedOne_on_source
    w.Q.D7.charts src f w.Q.g w.Q.D5 j0 z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hSlots : (fun _ : Fin 1 => v 0) = v :=
    funext (fun k => congrArg v (Subsingleton.elim (0 : Fin 1) k))
  have hSource := P043RotationOriginalSource.sourceSection_one
    x d n S hn anchor w hS hAb pos hR R a j0 z (v 0)
  have hIndex := P043RotationOriginalSource.noncapIndex_mk x d n S j
  have hSelected := congrArg
    (fun k : P026NoncapBundle.Index x d n S =>
      P043RotationNoncap.ordered x d n S R a k z (fun _ => v 0)) hIndex
  have hSourceValue : (src).one j0 z (v 0) = raw v :=
    hSource.trans (hSelected.trans (congrArg (fun slots : Fin 1 → E4 => raw slots) hSlots))
  calc
    (F).value (.inr (.inr j)) z v = one (.inr (.inr j)) z (v 0) :=
      continuousMultilinearCurryFin1_symm_apply _ _
    _ = (rho • (src).one j0 z) (v 0) :=
      congrArg (fun L : E4 →L[ℝ] AdjointModel => L (v 0)) hOne
    _ = rho • ((src).one j0 z (v 0)) := rfl
    _ = rho • raw v := congrArg (fun c : AdjointModel => rho • c) hSourceValue
    _ = (rho • raw) v := (ContinuousMultilinearMap.smul_apply raw rho v).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCompactSourceBound

end
end P043GlobalRetainedEnergyAssemblyPart8

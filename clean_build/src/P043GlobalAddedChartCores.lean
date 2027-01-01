import P043GlobalAddedChartData
import P043GlobalCovariantArrow
import P043RotationSelectedTensorValue
import P043NativeMultiplierEnergy
import P043EuclideanMetricPullback

set_option linter.unusedSectionVars false


/-! Every original compact core defined by a genuine full normalized
family has exactly the same all-order energy in a finite selection with
one original chart added. Old charts retain the identical fields and
coefficient connection; the true Levi-Civita equality follows from the
already proved actual metric readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeMultiplierEnergy NativeFiniteJets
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
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
variable (r : ℕ) (s : (Normalized809Index x d n S)→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=((P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)).E A z (s i z v))


def baseCore : P043RotationSelectedTensorCore.Core x d n S hS hAb anchor hn w.Q.D7 (D0).D28 (D0).D29 r :=
  P043RotationSelectedTensorCore.core x d n S hS hAb anchor hn w.Q.D7 (D0).D28 (D0).D29 r
    s hsm hcov univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _)))


def addedCore (j : J) : P043RotationSelectedTensorCore.Core x d n S hS hAb anchor hn
    (D7 j) (D28 j) (D29 j) r :=
  P043RotationSelectedTensorCore.core x d n S hS hAb anchor hn (D7 j) (D28 j) (D29 j) r
    s hsm hcov univ isCompact_univ (fun _ _ _ hp=>False.elim (hp (mem_univ _)))


theorem old_value (j : J) (i : w.Q.D7.native.Chart) (z : E4) :
    (addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j).val i.succ z=
      (baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov).val i z := by
  have ha := P043RotationSelectedTensorCore.core_value x d n S hS hAb anchor hn
    (D7 j) (D28 j) (D29 j) r s hsm hcov univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i.succ z
  have hb := P043RotationSelectedTensorCore.core_value x d n S hS hAb anchor hn
    w.Q.D7 (D0).D28 (D0).D29 r s hsm hcov univ isCompact_univ
    (fun _ _ _ hp=>False.elim (hp (mem_univ _))) i z
  exact ha.trans hb.symm


#print axioms old_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy

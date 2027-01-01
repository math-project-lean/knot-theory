import P037PairedNativeMetricView
import P037PairedNativeCoefficient
import D01NativeCoreDifferential


/-! The original connection and tensor family on an auxiliary finite
selection containing one extra original chart. The metric, D5, D20 and
full model family are supplied by the same original witness. This is only
an internal chart presentation for proving the original norm estimates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartData
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D20" => P026OriginalContext.originalD20 x d n S anchor

def metricCast (D7a : GG07Data x d n S hn)
    {g h : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ} (he : g=h)
    (D8a : GG08Data x d n S hn g D7a) : GG08Data x d n S hn h D7a := he ▸ D8a

theorem metricCast_metric (D7a : GG07Data x d n S hn)
    {g h : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ} (he : g=h)
    (D8a : GG08Data x d n S hn g D7a) :
    (metricCast x d n S hn D7a he D8a).metric=D8a.metric := by
  cases he
  rfl

def D8 (j : J) : GG08Data x d n S hn w.Q.g (D7 j) :=
  metricCast x d n S hn (D7 j) w.g_eq.symm
    (P037PairedNative.metric x d n S hn anchor w hS j)

theorem metric_read (j : J) :
    (D8 x d n S hn anchor w hS j).metric=
      P037PairedNative.nativeMetricView x d n S hn anchor w hS j :=
  metricCast_metric x d n S hn (D7 j) w.g_eq.symm
    (P037PairedNative.metric x d n S hn anchor w hS j)

def D28 (j : J) : GG28Data x d n S hS hAb anchor hn (D7 j) :=
  GG28Data.ofOriginal (D7 j) w.Q.g w.Q.D5 hS hAb pos anchor hR D20

def D29 (j : J) : GG29Data x d n S hS hAb anchor hn (D7 j)
    (D28 x d n S hn anchor w hS hAb pos hR j) :=
  GG29Data.ofOriginal (D7 j) w.Q.g w.Q.D5 hS hAb pos anchor hR D20

def D31 (j : J) : GG31Data x d n S hS hAb anchor hn w.Q.g (D7 j)
    (D8 x d n S hn anchor w hS j) (D28 x d n S hn anchor w hS hAb pos hR j).model :=
  GG31Data.ofOriginal hS hAb anchor w.Q.g (D7 j)
    (D8 x d n S hn anchor w hS j) w.Q.D5 pos hR D20

theorem full_family (j : J) :
    (D29 x d n S hn anchor w hS hAb pos hR j).ordinary.family=
      P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR := rfl

#print axioms D31
#print axioms full_family
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartData

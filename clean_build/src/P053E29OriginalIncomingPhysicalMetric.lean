import P053E29OriginalIncomingPhysicalAtlas
import P053E29OriginalMetricRechart
import P037AuxiliaryDeckMetric
/-! The preserved incoming P037 cap metric on its actual finite physical
uniformizer. The original action-isometry and radial-diffeomorphism facts
are consumed directly; both tangent slots retain their true derivatives. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingDeckOrientation
open P037ActualNative P037OriginalFlat P037GlobalMetric P037AuxiliaryGlobalMetric

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

local notation "cs" =>
  P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le

local notation "C" => incomingMatchedCharts x d S anchor hn B
local notation "cov" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le

def radialTensor (z : NativeE 4) : NativeE 4 →L[ℝ] NativeE 4 →L[ℝ] ℝ := by
  letI := cs
  exact P043MetricRechart.tensor (𝓡 4) C cov g L z

#check radialTensor

theorem radialTensor_deck (k : ZMod n) (z v w : NativeE 4) :
    radialTensor x d n hn S anchor B hS (originalLinearAction n k z)
      (originalLinearAction n k v) (originalLinearAction n k w)=
      radialTensor x d n hn S anchor B hS z v w := by
  letI := cs
  apply P043MetricRechart.tensor_covariance (𝓡 4) C cov g L
    (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k)
    (originalLinearAction n k)
    (originalLinearAction_conjugacy x d B.gamma B.gamma_pos B.gamma_lt_width.le n k)
  intro p a b
  exact nativeFinite_metric (𝓡 4) (positiveDeck x d n)
    (nativeRotation_short_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le (deckCircle n 1))
    (positiveDeck_period x d n (NeZero.pos n))
    (incomingTensor x d n hn S anchor B hS)
    (P037AuxiliaryDeckMetric.incoming_generator x d n hn S anchor B hS) k p a b

#check radialTensor_deck

def metric : NativeMetricData (P043IncomingPhysicalAtlas.atlas x d n) := by
  letI := cs
  exact P043RotationQuotientAtlas.metric (P043IncomingPhysicalAtlas.cover x d n)
    (radialTensor x d n hn S anchor B hS)
    (P043MetricRechart.tensor_smooth (𝓡 4) C cov g L)
    (P043MetricRechart.tensor_symmetric (𝓡 4) C cov g L)
    (P043MetricRechart.tensor_positive (𝓡 4) C cov g L)
    (radialTensor_deck x d n hn S anchor B hS)

#check metric

theorem radialTensor_original_all_slots (z v w : NativeE 4) :
    letI := cs;
    radialTensor x d n hn S anchor B hS z v w=
      incomingTensor x d n hn S anchor B hS ((L).symm z)
        (mfderiv 𝓘(ℝ,NativeE 4) (𝓡 4) (L).symm z v)
        (mfderiv 𝓘(ℝ,NativeE 4) (𝓡 4) (L).symm z w) := rfl

theorem metric_original_all_slots (p : ActualIncomingNativeCap x d) (v w : NativeE 4) :
    letI := cs;
    (metric x d n hn S anchor B hS).tensor () (L p)
      (mfderiv (𝓡 4) 𝓘(ℝ,NativeE 4) L p v)
      (mfderiv (𝓡 4) 𝓘(ℝ,NativeE 4) L p w)=
      incomingTensor x d n hn S anchor B hS p v w := by
  letI := cs
  exact chartTensor_inverse_readback (𝓡 4) (incomingTensor x d n hn S anchor B hS)
    (L).toPartialDiffeomorph p (mem_univ p) v w

#print axioms metric
#print axioms radialTensor_original_all_slots
#print axioms metric_original_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalMetric

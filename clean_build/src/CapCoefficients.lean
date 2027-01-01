import TailEntry
import WeightedMass
import SevenErrors
import TwoEndTests
import ChartGradient
import NaturalLine
import CoreArrow
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Filter Topology
open scoped Topology

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
  Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualIncomingUnknotCollar001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "D7" j:arg => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j:arg => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "FA" j:arg => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j:arg => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "p₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "I" a:arg => (Sum.inr (Sum.inl a) : Normalized809Index x d n S)
local notation "O" q:arg => (Sum.inl q : Normalized809Index x d n S)

private theorem cap_coefficient_zero (j : Normalized809Index x d n S)
    (h : selectedModelCoefficients x d S hS hn (D7 j) p₀ = 0) :
    ∀ z v : E4, ∀ b : (FA j) p₀, (CA j).coefficient p₀ z v b = 0 := by
  intro z v b
  let e := selectedCoordinates x d n S hS hAb anchor hn (D7 j) p₀
  have hConjugate := (congrArg (conjugateCoefficients e) h).trans (conjugateCoefficients_zero e)
  have hAt := congrArg (fun c : P026Connection.LocalCoefficients ((FA j) p₀) => c z v b) hConjugate
  k036_done hAt


theorem incoming_coefficient_zero (a : incomingCapBall) :
    ∀ z v : E4, ∀ b : (FA (I a)) p₀, (CA (I a)).coefficient p₀ z v b = 0 :=
  cap_coefficient_zero x d n S hS hAb anchor hn w (I a) rfl


theorem outgoing_coefficient_zero (q : actual962FullPiece x d n) :
    ∀ z v : E4, ∀ b : (FA (O q)) p₀, (CA (O q)).coefficient p₀ z v b = 0 :=
  cap_coefficient_zero x d n S hS hAb anchor hn w (O q) rfl


theorem incoming_metric_germ (a : incomingCapBall) (z : E4)
    (hz : z ∈ (D7 (I a)).native.domain p₀) :
    ∀ᶠ y in 𝓝 z, ∀ v u : E4,
      (P043IncomingPhysicalMetric.metric x d n hn S anchor w.B hS).tensor () y v u =
        (D8 (I a)).metric.tensor p₀ y v u := by
  filter_upwards [((D7 (I a)).native.domain_open p₀).mem_nhds hz] with y hy
  intro v u
  have hMetric := P043GlobalIncomingChartEnergy.metric_read x d n S hS hn anchor w a y hy
  exact congrArg (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ => g v u) hMetric.symm

#print axioms incoming_coefficient_zero
#print axioms outgoing_coefficient_zero
#print axioms incoming_metric_germ


end Knot036.Added
end

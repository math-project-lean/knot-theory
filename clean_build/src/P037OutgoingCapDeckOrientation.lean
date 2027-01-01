import P037OutgoingCapRegularTransport
import P037CalibratedDenseExtension

/-! The genuine finite outgoing deck preserves the prescribed -GC01
orientation on the entire cap interior, including the full branch axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingAtlas P037OutgoingCalibration P037OriginalFlat P037ActualNative P037Calibration

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "U" => nativeAuxCapInterior x d n
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)

theorem cap_change_positive (k : ZMod n) (p q : U) (z : E4)
    (hz : z ∈ (capChange x d n hn S anchor B hS k p q).source) :
    let G := capChange x d n hn S anchor B hS k p q
    0 < capSign x d n q (G z) * (fderiv ℝ G z).det * capSign x d n p z := by
  let G := capChange x d n hn S anchor B hS k p q
  let D : Set U := {a | a.val ∈ range (capCoverInclusion x d n)}
  have hD : Dense D := SourceCapPuncturedDensity.capCoverInclusion_dense_in_open x d n U
  have hsub : G.source ⊆ (capChart x d n hn p).target :=
    fun w hw => (capChange_source x d n hn S anchor B hS k p q w hw).1
  have hdense : Dense {a : G.source | (capChart x d n hn p).symm a.val ∈ D} :=
    dense_inverse_chart (capChart x d n hn p).toOpenPartialHomeomorph G.source G.open_source hsub D hD
  apply positive_of_dense_signed G (capSign x d n p) (capSign x d n q)
    (fun w _ => capSign_square x d n p w)
    (fun w _ => capSign_square x d n q w)
    (fun w hw => capSign_locallyConstant x d n hn p w (hsub hw))
    (fun w hw => capSign_locallyConstant x d n hn q w hw.1)
    {a : G.source | (capChart x d n hn p).symm a.val ∈ D} hdense ?_ z hz
  intro a ha
  exact cap_change_regular_positive x d n hn S anchor B hS k p q a.val a.property ha

/-- The exact global finite-action coordinate head consumed by GG43. It
uses the actual cap charts, true ZMod action and literal -GC01 sign. -/
theorem global_cap_chart (k : ZMod n) (p q : U) (z : E4)
    (hz : z ∈ (capChange x d n hn S anchor B hS k p q).source) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    let G := globalDeckChange 𝓘(ℝ,E4) (outgoingMatchedCharts x d S hS anchor hn B)
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k (.inl p) (.inl q)
    0 < coordinateSign x d n hn (.inl q) (G z) * (fderiv ℝ G z).det *
      coordinateSign x d n hn (.inl p) z :=
  cap_change_positive x d n hn S anchor B hS k p q z hz

#print axioms cap_change_positive
#print axioms global_cap_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck

import P019ClockCoverageData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041075 GP041078
open P019NormalBundle P019NormalIncomingCalibration
open TE09NormalDensity
variable (P : GP03Data x d n S hn D7)

open P019OutgoingClock P019OutgoingClockQuotient P019NormalOutgoingCalibration
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Internal finite presentation used only to obtain the already proved
original full-family local compatibility. Its old slots are unchanged. -/
def adjoinClockChart (k : Normalized809Index x d n S) : GG06Data x d n S hn where
  beta := D7.charts.beta
  beta_pos := D7.charts.beta_pos
  beta_lt_width := D7.charts.beta_lt_width
  finite := {
    size := D7.charts.finite.size + 1
    size_pos := Nat.succ_pos _
    index := Fin.cases k D7.charts.finite.index
    covers := by
      intro y
      obtain ⟨i, v, hv, hp⟩ := D7.charts.finite.covers y
      exact ⟨i.succ, v, hv, hp⟩
  }

/-- A positive smooth local coordinate change between concrete native
presentations. Parameters expose only the actual domains and projections. -/
structure NativeSourceClockLift {Y : Type*} {I : Type*}
    (sourceDomain : Set V4) (sourceProjection : V4 → Y)
    (domain : I → Set V4) (projection : I → V4 → Y) (v0 : V4) where
  index : I
  map : OpenPartialHomeomorph V4 V4
  origin_mem : v0 ∈ map.source
  source_subset : map.source ⊆ sourceDomain
  target_subset : map.target ⊆ domain index
  projection_eq : ∀ v ∈ map.source, projection index (map v) = sourceProjection v
  smooth : ContDiffOn ℝ ∞ (fun v => map v) map.source
  smooth_inverse : ContDiffOn ℝ ∞ (fun v => map.symm v) map.target
  positive : ∀ v ∈ map.source, 0 < (fderiv ℝ (fun u => map u) v).det

/-- A local original native coordinate change into a genuinely selected D7
source. The target is the unchanged D7; this type has no metric parameter. -/
abbrev OriginalClockLift (k : Normalized809Index x d n S) (v0 : V4) :=
  NativeSourceClockLift
    (normalized809Family x d n S hn D7.charts.beta k).domain
    (normalized809Family x d n S hn D7.charts.beta k).projection
    (fun i : Fin D7.charts.finite.size => (D7.charts.chart i).domain)
    (fun i : Fin D7.charts.finite.size => (D7.charts.chart i).projection) v0

/-- The original B-tuple GG05 proof supplies actual full-family compatibility;
no compatibility or degree conclusion is introduced as an assumption. -/
theorem original_clock_lift_nonempty
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)
    (k : Normalized809Index x d n S) (v0 : V4)
    (hv0 : v0 ∈ (normalized809Family x d n S hn D7.charts.beta k).domain) :
    Nonempty (OriginalClockLift x d n S hn D7 k v0) := by
  let A := adjoinClockChart x d n S hn D7 k
  let izero : Fin A.finite.size := ⟨0, A.finite.size_pos⟩
  obtain ⟨i, w, hw, hp⟩ := D7.charts.finite.covers
    ((normalized809Family x d n S hn D7.charts.beta k).projection v0)
  have hd0 : v0 ∈ (A.chart izero).domain := hv0
  have hdi : w ∈ (A.chart i.succ).domain := hw
  have hsame : (A.chart izero).projection v0 = (A.chart i.succ).projection w := hp.symm
  obtain ⟨a, hs, ht, ha, _, _⟩ := Reentry1023.selected1023_actual_lift x d n S hn
    A g D5 izero i.succ v0 w hd0 hdi hsame
  change a.sourceChart = izero at hs
  change a.targetChart = i.succ at ht
  change v0 ∈ a.map.source at ha
  refine ⟨{
    index := i
    map := a.map
    origin_mem := ha
    source_subset := ?_
    target_subset := ?_
    projection_eq := ?_
    smooth := a.smooth
    smooth_inverse := a.smooth_inverse
    positive := a.orientation
  }⟩
  · intro v hv
    have h := a.source_subset hv
    change v ∈ (A.chart a.sourceChart).domain at h
    rw [hs] at h
    exact h
  · intro v hv
    have h := a.target_subset hv
    change v ∈ (A.chart a.targetChart).domain at h
    rw [ht] at h
    exact h
  · intro v hv
    have h := a.projection_eq v hv
    change (A.chart a.targetChart).projection (a.map v) =
      (A.chart a.sourceChart).projection v at h
    rw [hs, ht] at h
    exact h

noncomputable def actualOriginalClockLift
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)
    (k : Normalized809Index x d n S) (v0 : V4)
    (hv0 : v0 ∈ (normalized809Family x d n S hn D7.charts.beta k).domain) :
    OriginalClockLift x d n S hn D7 k v0 :=
  Classical.choice (original_clock_lift_nonempty x d n S hn D7 g D5 k v0 hv0)

/-- The original local lift contains a whole small disc of any continuous
original normal parametrization through its source point. -/
theorem OriginalClockLift.small_disc
    {k : Normalized809Index x d n S} {v0 : V4}
    (L : OriginalClockLift x d n S hn D7 k v0)
    (F : C(ℂ, V4)) (h0 : F 0 = v0) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ w : ℂ, ‖w‖ < epsilon → F w ∈ L.map.source := by
  have hn : {w : ℂ | F w ∈ L.map.source} ∈ nhds 0 :=
    F.continuous.continuousAt.preimage_mem_nhds
      (L.map.open_source.mem_nhds (h0.symm ▸ L.origin_mem))
  obtain ⟨epsilon, he, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨epsilon, he, ?_⟩
  intro w hw
  apply hsub
  simpa only [Metric.mem_ball, dist_zero_right] using hw

/-- The whole circle is a continuous source loop inside one genuinely selected
D7 chart, transported by the exact original positive local coordinate change. -/
def selectedCircleSource
    {k : Normalized809Index x d n S} {v0 : V4}
    (L : OriginalClockLift x d n S hn D7 k v0)
    (F : C(ℂ, V4)) (r : ℝ)
    (hcircle : ∀ c : Circle, F (r • (c : ℂ)) ∈ L.map.source) : C(Circle, V4) where
  toFun c := L.map (F (r • (c : ℂ)))
  continuous_toFun := by
    exact L.map.continuousOn.comp_continuous
      (F.continuous.comp
        ((continuous_const : Continuous (fun _ : Circle => r)).smul continuous_subtype_val))
      hcircle

theorem selectedCircleSource_mem
    {k : Normalized809Index x d n S} {v0 : V4}
    (L : OriginalClockLift x d n S hn D7 k v0)
    (F : C(ℂ, V4)) (r : ℝ)
    (hcircle : ∀ c : Circle, F (r • (c : ℂ)) ∈ L.map.source) (c : Circle) :
    selectedCircleSource x d n S hn D7 L F r hcircle c ∈ D7.native.domain L.index :=
  L.target_subset (L.map.map_source (hcircle c))

theorem selectedCircleSource_projection
    {k : Normalized809Index x d n S} {v0 : V4}
    (L : OriginalClockLift x d n S hn D7 k v0)
    (F : C(ℂ, V4)) (r : ℝ)
    (hcircle : ∀ c : Circle, F (r • (c : ℂ)) ∈ L.map.source) (c : Circle) :
    D7.native.projection L.index (selectedCircleSource x d n S hn D7 L F r hcircle c) =
      (normalized809Family x d n S hn D7.charts.beta k).projection (F (r • (c : ℂ))) :=
  L.projection_eq _ (hcircle c)

#print axioms original_clock_lift_nonempty
#print axioms selectedCircleSource
#print axioms selectedCircleSource_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock

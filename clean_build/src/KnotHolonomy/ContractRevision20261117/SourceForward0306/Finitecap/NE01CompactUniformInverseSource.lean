import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01FiniteCompactSeedCover
import Mathlib.Topology.MetricSpace.Thickening


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Uniformly thicken the entire compact zero image of the seed in
its own raw normal coordinate. The physical base, selected positive
frame and actual inverse chart are all exactly those retained in CP025. -/
theorem actualNormalCompactSeedUniformInverseSource (y₀ : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₀) :
    let i := v.val.frameIndex
    let α := extChartAt (M := Sigma) I2 i.1
    let Kcoord := α '' closure v.val.innerOpen
    IsCompact Kcoord ∧ Kcoord ×ˢ ({0} : Set V2) ⊆ v.val.inverseChart.source ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ v.val.rawRadius ∧
      Kcoord ×ˢ Metric.ball (0 : V2) r ⊆ v.val.inverseChart.source := by
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let W := closure v.val.innerOpen
  let Kcoord := α '' W
  let H := v.val.inverseChart
  change IsCompact Kcoord ∧ Kcoord ×ˢ ({0} : Set V2) ⊆ H.source ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ v.val.rawRadius ∧
      Kcoord ×ˢ Metric.ball (0 : V2) r ⊆ H.source
  have hW : IsCompact W := v.property.2.2.1
  have hframe : W ⊆ (positiveFrameCover x d n S hn D7 P).source i := v.property.2.2.2.1
  have hz0 : ∀ y ∈ W, (α y,(0 : V2)) ∈ H.source := fun y hy => (v.property.2.2.2.2.1 hy).2
  have hε : 0 < v.val.rawRadius := by
    obtain ⟨E,h⟩ := v.property.2.2.2.2.2
    exact h.2.2.2.1
  have hchart : W ⊆ (chartAt V2 aσ).source := by
    intro y hy
    exact ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 (hframe hy)).1.1
  have hα : ContinuousOn (fun y : Sigma => α y) W :=
    (contMDiffOn_extChartAt (I := I2) (M := Sigma) (n := ∞) (x := aσ)).continuousOn.mono hchart
  have hK : IsCompact Kcoord := hW.image_of_continuousOn hα
  have hzero : Kcoord ×ˢ ({0} : Set V2) ⊆ H.source := by
    rintro ⟨u,w⟩ ⟨hu,hw⟩
    obtain ⟨y,hy,rfl⟩ := hu
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact hz0 y hy
  obtain ⟨δ,hδ,hthick⟩ := (hK.prod isCompact_singleton).exists_thickening_subset_open H.open_source hzero
  refine ⟨hK,hzero,min δ v.val.rawRadius,lt_min hδ hε,min_le_right _ _,?_⟩
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  have he : dist (u,w) (u,(0 : V2)) = ‖w‖ := by
    rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg w)]
  have hw' : ‖w‖ < min δ v.val.rawRadius := by
    simpa only [Metric.mem_ball,dist_zero_right] using hw
  apply hthick
  exact Metric.mem_thickening_iff.mpr ⟨(u,0),⟨hu,Set.mem_singleton _⟩,
    by rw [he]; exact hw'.trans_le (min_le_left _ _)⟩

/-- Pointwise original-chart caller usable at every base of the same
compact closure: the one unmodified selected inverse applies to every
raw normal in the common positive ball. No cross-chart identification
or intrinsic norm equivalence has been used. -/
theorem actualNormalCompactSeedUniformInverseReadback (y₀ : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₀) :
    let i := v.val.frameIndex
    let α := extChartAt (M := Sigma) I2 i.1
    let H := v.val.inverseChart
    ∃ r : ℝ, 0 < r ∧ r ≤ v.val.rawRadius ∧
      ∀ y ∈ closure v.val.innerOpen, ∀ w : V2, ‖w‖ < r →
        (α y,w) ∈ H.source ∧ H (α y,w) ∈ H.target ∧
        H.symm (H (α y,w)) = (α y,w) := by
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 i.1
  let H := v.val.inverseChart
  obtain ⟨_,_,r,hr,hrv,htube⟩ :=
    actualNormalCompactSeedUniformInverseSource x d n S hn D7 P g D5 y₀ v
  refine ⟨r,hr,hrv,?_⟩
  intro y hy w hw
  have hy' : α y ∈ α '' closure v.val.innerOpen := ⟨y,hy,rfl⟩
  have hw' : w ∈ Metric.ball (0 : V2) r := by simpa only [Metric.mem_ball,dist_zero_right] using hw
  have hz : (α y,w) ∈ H.source := htube ⟨hy',hw'⟩
  exact ⟨hz,H.map_source hz,H.left_inv hz⟩

#print axioms actualNormalCompactSeedUniformInverseSource
#print axioms actualNormalCompactSeedUniformInverseReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

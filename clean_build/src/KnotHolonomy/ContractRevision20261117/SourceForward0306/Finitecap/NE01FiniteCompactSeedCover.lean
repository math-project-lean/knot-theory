import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01MatchedCompactLocalInverse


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

/-- The original named closed Sigma is compact in its actual subtype
topology, on the same literal S used by the positive GP04 normal frames. -/
theorem actualOriginalSigmaCompactSpace : CompactSpace Sigma :=
  (GP031067.actual_closed_surface_law x d n S).1


/-- The operational fields themselves are independent of the underlying
surface and frame carrier; their literal geometric certificates are
the checked actual predicate below. -/
structure NormalCompactInverseSeedPayload (Y J : Type*) where
  frameIndex : J
  originalOpen : Set Y
  rawRadius : ℝ
  inverseChart : OpenPartialHomeomorph (V2 × V2) (Coord 4)
  innerOpen : Set Y

/-- Actual theta-zero and selected compact flow obligations on the
original carrier. All exact CP024 data is retained; no proxy chart. -/
def ActualNormalCompactInverseSeed (y₀ : Sigma) :=
  {v : NormalCompactInverseSeedPayload Sigma (positiveFrameCover x d n S hn D7 P).Index //
    let C := positiveFrameCover x d n S hn D7 P
    let i := v.frameIndex
    let α := extChartAt (M := Sigma) I2 i.1
    IsOpen v.innerOpen ∧ y₀ ∈ v.innerOpen ∧ IsCompact (closure v.innerOpen) ∧
    closure v.innerOpen ⊆ C.source i ∧
    closure v.innerOpen ⊆ v.originalOpen ∩ {y | (α y, (0 : V2)) ∈ v.inverseChart.source} ∧
    (∃ E : ActualNormalExpCompactOverlap x d n S i.1.val i.1.val
        (actualNormalExpChartBase x d n S hn D7 P i y₀),
      let K := Metric.closedBall (actualNormalExpChartBase x d n S hn D7 P i y₀) E.width
      y₀ ∈ C.source i ∧ IsOpen v.originalOpen ∧ y₀ ∈ v.originalOpen ∧ 0 < v.rawRadius ∧
      v.originalOpen ⊆ C.source i ∧
      v.originalOpen ⊆ (actualNormalExpChartBase x d n S hn D7 P i) ⁻¹'
        Metric.ball (actualNormalExpChartBase x d n S hn D7 P i y₀) E.width ∧
      (⇑v.inverseChart) = actualNormalExpChosenSurfaceEndpoint x d n S hn D7 P g D5 i K
        (isCompact_closedBall _ _) (fun _q hq => (E.sourceOverlap hq).1) ∧
      v.inverseChart.target ⊆ actualNormalExpNativeChartTarget x d n S i.1.val ∧
      ∀ z ∈ v.inverseChart.source,
        z.1 ∈ α.target ∧ α.symm z.1 ∈ v.originalOpen ∧ ‖z.2‖ < v.rawRadius)}

/-- Select a true original compact normal inverse seed around every
actual original Sigma point. No discrete zero section or compact fake
model replaces the real signed positive chart. -/
theorem actualNormalCompactInverseSeedAt (y₀ : Sigma) :
    Nonempty (ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₀) := by
  classical
  letI : CompactSpace Sigma := actualOriginalSigmaCompactSpace x d n S
  letI : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion
  let C := positiveFrameCover x d n S hn D7 P
  obtain ⟨i,hi⟩ := mem_iUnion.mp (C.cover (mem_univ y₀))
  obtain ⟨E,N,ε,H,hN,hy₀,hε,hsub,hHs,_hp,hF,_hsm,_hiSm,_hi0,hta,hsl⟩ :=
    actualNormalExpPositiveFrameCompactMatchedLocalInverse
      x d n S hn D7 P g D5 i i y₀ hi hi
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let Z : Sigma → V2 × V2 := fun y => (α y,0)
  let U : Set Sigma := N ∩ Z ⁻¹' H.source
  have hmaps : N ⊆ (chartAt V2 aσ).source := by
    intro y hy
    exact ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 (hsub hy).1.1).1.1
  have hα : ContinuousOn (fun y : Sigma => α y) N :=
    (contMDiffOn_extChartAt (I := I2) (M := Sigma) (n := ∞) (x := aσ)).continuousOn.mono hmaps
  have hZ : ContinuousOn Z N := hα.prodMk continuousOn_const
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hy' : y ∈ N ∧ Z y ∈ H.source := hy
    have ht := hN.mem_nhds hy'.1
    exact Filter.inter_mem ht (((hZ y hy'.1).continuousAt ht).eventually
      (H.open_source.mem_nhds hy'.2))
  have hyU : y₀ ∈ U := ⟨hy₀,hHs⟩
  obtain ⟨F,hFnb,hFcl,hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hyU)
  obtain ⟨W,hWF,hW,hyW⟩ := mem_nhds_iff.mp hFnb
  let v : NormalCompactInverseSeedPayload Sigma C.Index := ⟨i,N,ε,H,W⟩
  have hcl : closure W ⊆ U := (closure_minimal hWF hFcl).trans hFU
  have hframe : closure W ⊆ C.source i := fun _ hy => (hsub (hcl hy).1).1.1
  refine ⟨⟨v, hW,hyW,isClosed_closure.isCompact,hframe,hcl,?_⟩⟩
  refine ⟨E,hi,hN,hy₀,hε,(fun _ hy => (hsub hy).1.1),(fun _ hy => (hsub hy).2),
    hF,hta,?_⟩
  intro z hz
  exact ⟨(hsl z hz).1,(hsl z hz).2.1,(hsl z hz).2.2.1⟩

/-- Finite compact-inner positive-frame cover of the actual original
Sigma, retaining a concrete original normal inverse chart per center.
Unlike a finite list of chart names, every compact closure stays inside
its chosen true inverse chart's zero-section source and physical frame. -/
theorem actualNormalFiniteCompactInverseSeedCover :
    ∃ (centers : Finset Sigma)
      (patch : ∀ y : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y),
      (∀ y : Sigma, ∃ c ∈ centers, y ∈ (patch c).val.innerOpen) ∧
      ∀ y : Sigma, ∃ c ∈ centers, y ∈
        (positiveFrameCover x d n S hn D7 P).source (patch c).val.frameIndex := by
  classical
  letI : CompactSpace Sigma := actualOriginalSigmaCompactSpace x d n S
  let patch := fun y : Sigma => Classical.choice (actualNormalCompactInverseSeedAt x d n S hn D7 P g D5 y)
  let U : Sigma → Set Sigma := fun y => (patch y).val.innerOpen
  have hU : (univ : Set Sigma) ⊆ ⋃ y, U y := fun y _ =>
    mem_iUnion.mpr ⟨y,(patch y).property.2.1⟩
  obtain ⟨centers,hc⟩ := isCompact_univ.elim_finite_subcover U (fun y => (patch y).property.1) hU
  have cover : ∀ y : Sigma, ∃ c ∈ centers, y ∈ (patch c).val.innerOpen := by
    intro y
    obtain ⟨c,h⟩ := mem_iUnion.mp (hc (mem_univ y))
    obtain ⟨hc',hy⟩ := mem_iUnion.mp h
    exact ⟨c,hc',hy⟩
  refine ⟨centers,patch,cover,?_⟩
  intro y
  obtain ⟨c,hc',hy⟩ := cover y
  exact ⟨c,hc',(patch c).property.2.2.2.1 (subset_closure hy)⟩

#print axioms actualOriginalSigmaCompactSpace
#print axioms actualNormalCompactInverseSeedAt
#print axioms actualNormalFiniteCompactInverseSeedCover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

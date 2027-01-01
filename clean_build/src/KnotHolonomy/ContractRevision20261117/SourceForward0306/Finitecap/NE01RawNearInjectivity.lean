import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01FinitePhysicalEndpointGlue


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
local instance cp031NearAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp031NearAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp031NearAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp031NearAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp031NearAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp031NearAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

private theorem cp031_surfaceChartSource
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).source := by
  let aσ : Sigma := i.1
  have hc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.1
  change y ∈ (extChartAt (M := Sigma) I2 aσ).source
  exact Eq.mpr (congrArg (fun T : Set Sigma => y ∈ T) (extChartAt_source I2 aσ)) hc

private theorem cp031_ambientTarget
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (u : Coord 4) (hu : u ∈ v.val.inverseChart.target) :
    actualNormalExpChartEncoding u ∈
      (extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)).target := by
  obtain ⟨_,he⟩ := v.property.2.2.2.2.2
  exact he.2.2.2.2.2.2.2.1 hu

/-- The same retained H in true raw base/fibre coordinates, evaluated
in the actual original ambient X. For inverse admissibility see its
literal open source predicate, not a total extension claim. -/
def actualNormalCompactSeedRawEndpoint (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) (p : Sigma × V2) : X :=
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let a : X := i.1.val
  (extChartAt (M := X) I4 a).symm
    (actualNormalExpChartEncoding (v.val.inverseChart (extChartAt (M := Sigma) I2 aσ p.1,p.2)))

/-- Actual open domain on which both the original surface chart and the
retained local H are valid. -/
def actualNormalCompactSeedRawDomain (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) : Set (Sigma × V2) :=
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  {p | p.1 ∈ (positiveFrameCover x d n S hn D7 P).source i ∧
    (extChartAt (M := Sigma) I2 aσ p.1,p.2) ∈ v.val.inverseChart.source}

theorem actualNormalCompactSeedRawDomain_open (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    IsOpen (actualNormalCompactSeedRawDomain x d n S hn D7 P g D5 c v) := by
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let z : Sigma × V2 → V2 × V2 := fun p => (α p.1,p.2)
  let H := v.val.inverseChart
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hp' : p.1 ∈ C.source i ∧ z p ∈ H.source := hp
  have ha : ContinuousAt (fun y : Sigma => α y) p.1 :=
    continuousAt_extChartAt' (cp031_surfaceChartSource x d n S hn D7 P i p.1 hp'.1)
  have hα : ContinuousAt (fun p : Sigma × V2 => α p.1) p :=
    ContinuousAt.comp (f := Prod.fst) (g := fun y : Sigma => α y) ha continuousAt_fst
  have hz : ContinuousAt z p := hα.prodMk continuousAt_snd
  exact Filter.inter_mem (continuousAt_fst.eventually ((C.source_open i).mem_nhds hp'.1))
    (hz.eventually (H.open_source.mem_nhds hp'.2))

theorem actualNormalCompactSeedRawEndpoint_continuousAt (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (p : Sigma × V2) (hp : p ∈ actualNormalCompactSeedRawDomain x d n S hn D7 P g D5 c v) :
    ContinuousAt (actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v) p := by
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let z : Sigma × V2 → V2 × V2 := fun p => (α p.1,p.2)
  let H := v.val.inverseChart
  let e := actualNormalExpChartEncoding
  have hp' : p.1 ∈ C.source i ∧ z p ∈ H.source := hp
  have ha : ContinuousAt (fun y : Sigma => α y) p.1 :=
    continuousAt_extChartAt' (cp031_surfaceChartSource x d n S hn D7 P i p.1 hp'.1)
  have hα : ContinuousAt (fun p : Sigma × V2 => α p.1) p :=
    ContinuousAt.comp (f := Prod.fst) (g := fun y : Sigma => α y) ha continuousAt_fst
  have hz : ContinuousAt z p := hα.prodMk continuousAt_snd
  have hH : ContinuousAt (⇑H) (z p) :=
    (H.continuousOn_toFun _ hp'.2).continuousAt (H.open_source.mem_nhds hp'.2)
  have htarget : e (H (z p)) ∈ β.target :=
    cp031_ambientTarget x d n S hn D7 P g D5 c v _ (H.map_source hp'.2)
  have hb : ContinuousAt (⇑β.symm) (e (H (z p))) := continuousAt_extChartAt_symm'' htarget
  have hHz : ContinuousAt (fun a : Sigma × V2 => H (z a)) p :=
    ContinuousAt.comp (f := z) (g := ⇑H) hH hz
  have he : ContinuousAt (fun a : Coord 4 => e a) (H (z p)) := e.continuous.continuousAt
  have henc : ContinuousAt (fun a : Sigma × V2 => e (H (z a))) p :=
    ContinuousAt.comp (f := fun a : Sigma × V2 => H (z a)) (g := fun a : Coord 4 => e a) he hHz
  exact ContinuousAt.comp (f := fun a : Sigma × V2 => e (H (z a))) (g := ⇑β.symm) hb henc

theorem actualNormalCompactSeedRawEndpoint_readback (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y : Sigma) (q : physicalNormalFiber x d n S y) :
    actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v
      (y,(positiveFrameCover x d n S hn D7 P).frame v.val.frameIndex y q) =
        actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q := rfl

theorem actualNormalCompactSeedRawZero (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y : Sigma) (hy : y ∈ closure v.val.innerOpen) :
    (y,(0 : V2)) ∈ actualNormalCompactSeedRawDomain x d n S hn D7 P g D5 c v ∧
    actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v (y,0) = y.val := by
  refine ⟨⟨v.property.2.2.2.1 hy,(v.property.2.2.2.2.1 hy).2⟩,?_⟩
  have h := actualNormalCompactSeedRawEndpoint_readback x d n S hn D7 P g D5 c v y 0
  rw [map_zero] at h
  exact h.trans (actualNormalCompactSeedZeroChart x d n S hn D7 P g D5 c v y hy).2.2

/-- If both original physical inputs use the same genuine retained H,
equal original endpoints imply equality in the *dependent* original
total space, not just equality of raw scalars. -/
theorem actualNormalCompactSeedEndpoint_injective
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (y y' : Sigma) (hy : y ∈ closure v.val.innerOpen) (hy' : y' ∈ closure v.val.innerOpen)
    (q : physicalNormalFiber x d n S y) (q' : physicalNormalFiber x d n S y')
    (hz : actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q ∈ v.val.inverseChart.source)
    (hz' : actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y' q' ∈ v.val.inverseChart.source)
    (he : actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q =
      actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y' q') :
      _root_.Sigma.mk y q = _root_.Sigma.mk y' q' := by
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let β := extChartAt (M := X) I4 (i.1.val : X)
  let H := v.val.inverseChart
  let e := actualNormalExpChartEncoding
  let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
  let z' := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y' q'
  have h1 : e (H z) ∈ β.target :=
    cp031_ambientTarget x d n S hn D7 P g D5 c v _ (H.map_source hz)
  have h2 : e (H z') ∈ β.target :=
    cp031_ambientTarget x d n S hn D7 P g D5 c v _ (H.map_source hz')
  change β.symm (e (H z)) = β.symm (e (H z')) at he
  have h := congrArg (fun w : X => β w) he
  change β (β.symm (e (H z))) = β (β.symm (e (H z'))) at h
  rw [β.right_inv h1,β.right_inv h2] at h
  have hh : z = z' := (H.left_inv hz).symm.trans
    ((congrArg (fun u : Coord 4 => H.symm u) (e.injective h)).trans (H.left_inv hz'))
  have hs : y ∈ α.source := cp031_surfaceChartSource x d n S hn D7 P i y (v.property.2.2.2.1 hy)
  have hs' : y' ∈ α.source := cp031_surfaceChartSource x d n S hn D7 P i y' (v.property.2.2.2.1 hy')
  have hb : α y = α y' := congrArg Prod.fst hh
  have eyy : y = y' := (α.left_inv hs).symm.trans
    ((congrArg (fun u : V2 => α.symm u) hb).trans (α.left_inv hs'))
  cases eyy
  have hw : C.frame i y q = C.frame i y q' := congrArg Prod.snd hh
  exact congrArg (_root_.Sigma.mk y) ((C.frame i y).injective hw)

/-- Actual open near-diagonal pairs are those lying in one of the same
genuine selected open W of the retained finite chart cover. -/
def actualNormalPhysicalNearPairs (centers : Finset Sigma)
    (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    Set (Sigma × Sigma) :=
  ⋃ c ∈ centers, ((patch c).val.innerOpen ×ˢ (patch c).val.innerOpen)

theorem actualNormalPhysicalNearPairs_open (centers : Finset Sigma)
    (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    IsOpen (actualNormalPhysicalNearPairs x d n S hn D7 P g D5 centers patch) :=
  isOpen_iUnion (fun c => isOpen_iUnion (fun _ => (patch c).property.1.prod (patch c).property.1))

#print axioms actualNormalCompactSeedRawDomain_open
#print axioms actualNormalCompactSeedRawEndpoint_continuousAt
#print axioms actualNormalCompactSeedRawZero
#print axioms actualNormalCompactSeedEndpoint_injective
#print axioms actualNormalPhysicalNearPairs_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01LocalExpZero
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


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

/-- The real coordinate change of the two ordinary charts on the fixed original X,
in the same four-dimensional encoding as the verified local zero jet. -/
def actualNormalExpOverlapChange (a b : X) : Coord 4 → Coord 4 :=
  fun q => actualNormalExpChartEncoding.symm
    ((extChartAt (M := X) I4 b) ((extChartAt (M := X) I4 a).symm
      (actualNormalExpChartEncoding q)))

private theorem actualNormalExpOverlapChartSource
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y.val ∈ (extChartAt (M := X) I4 i.1.val).source := by
  have hz : y ∈ (actualNormalPatch x d n S hn D7 P i.1).source :=
    (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  rw [extChartAt_source]
  change y.val ∈ (chartAt V4 i.1.val).source
  have h := hz.1.2
  change y.val ∈ (chartAt V4 i.1.val).source at h
  exact h

private theorem actualNormalExpAmbientChange_readback
    (a y : X) (hy : y ∈ (extChartAt (M := X) I4 a).source) :
    mfderiv I4 𝓘(ℝ, V4) (extChartAt (M := X) I4 a) y =
      tangentCoordChange I4 y a y := by
  have hy' : y ∈ (chartAt V4 a).source := by simpa only [extChartAt_source] using hy
  exact (TangentBundle.continuousLinearMapAt_trivializationAt (I := I4) hy').symm.trans
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I4) hy')

/-- The derivative of the original ordinary transition is the encoded tangent
change, with no additional atlas or derivative agreement hypothesis. -/
theorem actualNormalExpOverlapChange_hasFDerivAt (a b z : X)
    (ha : z ∈ (extChartAt (M := X) I4 a).source)
    (hb : z ∈ (extChartAt (M := X) I4 b).source) :
    let e := actualNormalExpChartEncoding
    let p := e.symm (extChartAt (M := X) I4 a z)
    HasFDerivAt (actualNormalExpOverlapChange x d n S a b)
      (e.symm.toContinuousLinearMap.comp
        ((tangentCoordChange I4 a b z).comp e.toContinuousLinearMap)) p := by
  let e := actualNormalExpChartEncoding
  let c := extChartAt (M := X) I4 a z
  let p := e.symm c
  have hp : e p = c := e.apply_symm_apply c
  have huniv : Set.range (I4 : V4 → V4) = Set.univ := by
    change Set.range (id : V4 → V4) = Set.univ
    exact Set.range_id
  let T : V4 → V4 := (extChartAt (M := X) I4 b) ∘ (extChartAt (M := X) I4 a).symm
  have hT : HasFDerivAt T (tangentCoordChange I4 a b z) c := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I4) (x := a) (y := b) (z := z) ⟨ha,hb⟩
    rw [huniv, hasFDerivWithinAt_univ] at h
    exact h
  have hin : HasFDerivAt (fun q : Coord 4 => T (e q))
      ((tangentCoordChange I4 a b z).comp e.toContinuousLinearMap) p := by
    have hT' : HasFDerivAt T (tangentCoordChange I4 a b z) (e p) := hp.symm ▸ hT
    exact hT'.comp p e.toContinuousLinearMap.hasFDerivAt
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp p hin

/-- The local coordinate starts of the same physical GP04 normal vector really
are the tangent transport of one another. Both base and full velocities are
read from precisely the input chosen for the verified local zero jet. -/
theorem actualNormalExpOverlapInitialPhase
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j)
    (v : physicalNormalFiber x d n S y) :
    let C := positiveFrameCover x d n S hn D7 P
    let p := fun k => actualNormalExpChartBase x d n S hn D7 P k y
    let L := fun k => actualNormalExpChartVelocity x d n S hn D7 P g D5 k y
    tangentChange (actualNormalExpOverlapChange x d n S i.1.val j.1.val)
      (p i, L i (C.frame i y v)) = (p j, L j (C.frame j y v)) := by
  let C := positiveFrameCover x d n S hn D7 P
  let e := actualNormalExpChartEncoding
  let a : X := i.1.val
  let b : X := j.1.val
  let u := actualOrthogonalRepresentative x d n S hn D7 P g D5 y v
  have hai := actualNormalExpOverlapChartSource x d n S hn D7 P i y hi
  have hbj := actualNormalExpOverlapChartSource x d n S hn D7 P j y hj
  have haz : y.val ∈ (extChartAt (M := X) I4 a).source := hai
  have hbz : y.val ∈ (extChartAt (M := X) I4 b).source := hbj
  have hself : y.val ∈ (extChartAt (M := X) I4 (y.val : X)).source := by
    rw [extChartAt_source]
    exact mem_chart_source V4 y.val
  have hRa : actualAmbientChange x d n S i.1 y = tangentCoordChange I4 y.val a y.val :=
    actualNormalExpAmbientChange_readback x d n S a y.val haz
  have hRb : actualAmbientChange x d n S j.1 y = tangentCoordChange I4 y.val b y.val :=
    actualNormalExpAmbientChange_readback x d n S b y.val hbz
  have hcomp := tangentCoordChange_comp (I := I4) (w := y.val) (x := a)
    (y := b) (z := y.val) (v := u) ⟨⟨hself,haz⟩,hbz⟩
  have happ (k : C.Index) :
      actualNormalExpChartVelocity x d n S hn D7 P g D5 k y (C.frame k y v) =
        e.symm (actualAmbientChange x d n S k.1 y u) := by
    change e.symm ((actualAmbientChange x d n S k.1 y)
      (actualOrthogonalRepresentative x d n S hn D7 P g D5 y
        ((C.frame k y).symm (C.frame k y v)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hfd := (actualNormalExpOverlapChange_hasFDerivAt x d n S a b y.val haz hbz).fderiv
  apply Prod.ext
  · change e.symm ((extChartAt (M := X) I4 b)
      ((extChartAt (M := X) I4 a).symm (e (e.symm (extChartAt (M := X) I4 a y.val))))) =
        e.symm (extChartAt (M := X) I4 b y.val)
    rw [e.apply_symm_apply, (extChartAt (M := X) I4 a).left_inv haz]
  · change fderiv ℝ (actualNormalExpOverlapChange x d n S a b)
      (e.symm (extChartAt (M := X) I4 a y.val))
      (actualNormalExpChartVelocity x d n S hn D7 P g D5 i y (C.frame i y v)) =
        actualNormalExpChartVelocity x d n S hn D7 P g D5 j y (C.frame j y v)
    rw [happ, happ, hfd, hRa, hRb]
    change e.symm ((tangentCoordChange I4 a b y.val)
      (e (e.symm ((tangentCoordChange I4 y.val a y.val) u)))) =
      e.symm ((tangentCoordChange I4 y.val b y.val) u)
    rw [e.apply_symm_apply, hcomp]

#print axioms actualNormalExpOverlapChange_hasFDerivAt
#print axioms actualNormalExpOverlapInitialPhase
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

import ChartPropagation036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
import OrientationTest036
import CenterPiece036
import RestrictedAxis036
import ConeNear036
import CoarseParity036
import IncomingPositive036
import ConeChange036
import SubtypeRoots036
import TangentLocal036
import SurfacePoint036
import CoarseRegion036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001
local notation "ix" => w.Q.D7.charts.finite.index


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w


open Manifold
open scoped Manifold
open GP031050
local notation "I₄" => 𝓘(ℝ,Plane)
local notation "I₂" => 𝓘(ℝ,Axis2)
local notation "X₀" => ActualTwoCapAttachment x d S.completion
local notation "Σx" => OriginalSigma x d S.completion
local instance : ChartedSpace Plane (X₀) := GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold I₄ ∞ (X₀) := by
  k036_done GP031046.actual_original_ordinary_manifold x d n S
local instance : ChartedSpace Axis2 (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold I₂ ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance : CompactSpace (Σx) := (GP031067.actual_closed_surface_law x d n S).1

local notation "cm" => coarse_map x d n S anchor hn w

local instance : T2Space (Σx) := inferInstanceAs (T2Space ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion))
local instance : NormedAddCommGroup TE09.Plane := inferInstanceAs (NormedAddCommGroup Axis2)
local instance : NormedSpace ℝ TE09.Plane := inferInstanceAs (NormedSpace ℝ Axis2)
local instance : FiniteDimensional ℝ TE09.Plane := inferInstanceAs (FiniteDimensional ℝ Axis2)
local instance : CompleteSpace TE09.Plane := inferInstanceAs (CompleteSpace Axis2)

local instance : ChartedSpace TE09.Plane (Σx) := originalSigmaChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ,TE09.Plane) ∞ (Σx) := (GP031067.actual_closed_surface_law x d n S).2.1
local instance (s : Σx) : AddCommGroup (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (AddCommGroup (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))
local instance (s : Σx) : Module ℝ (GP041070.physicalNormalFiber x d n S s) :=
  inferInstanceAs (Module ℝ (Plane ⧸ GP031067Consumer.actualTangentPlane x d n S s))



open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingAttachment001 SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingMetricWindows001 SourceOpenCollarGluing
open SourceActualCapAttachment SourceOpenInclusionSmooth001 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809
local notation "oi" => GP031045V2.incomingInclusion x d S.completion
local notation "gp" => GP031044Record.buildGP01 x d S.completion

open TE09NormalDensity Geometry.GP01
local notation "G₃" => GP03.actual x d n S hn w.Q.D7
local notation "O₄" => actualAmbientOrientation x d n S hn w.Q.D7 (G₃)
local notation "Y₀" => normalized809Family x d n S hn

theorem center_belongs (h3 : 2 < n) :
    ∃ i : (A).Chart, ∃ q : incomingCapBall,
      (oi) incoming_center ∈ (ap) i '' (au) i ∧
      axisBase 0 ∈ (Incoming809.incoming949Chart x d n S hn q).domain ∧
      anchored n (Incoming809.incoming949Chart x d n S hn q).projection 0 ((cm) i) := by
  let p : Σx := ⟨(oi) incoming_center,center_divisor x d n S⟩
  have hpoint := axis_region_cover x d n S anchor hn w h3 p
  let i := hpoint.choose
  have hi := hpoint.choose_spec
  have hi' : (oi) incoming_center ∈ (ap) i '' (au) i := hi
  let u := hi'.choose
  have hu := hi'.choose_spec.1
  have he := hi'.choose_spec.2
  let β := w.Q.D7.charts.beta
  let k : Normalized809Index x d n S := (ix) i
  have hk : ∃ q : incomingCapBall, k = Sum.inr (Sum.inl q) ∧ u = 0 := by
    k036_bind (incoming_only x d n hn S β k u) from_slots [hu.1, hu.2, he]
  let q := hk.choose
  have hq := hk.choose_spec.1
  have hu0 := hk.choose_spec.2
  let P := fun (j : Normalized809Index x d n S) (v : Axis2) =>
    axisBase v ∈ ((Y₀) β j).domain ∧ anchored n ((Y₀) β j).projection v ((cm) i)
  have hp : P k u := by
    constructor
    · k036_done hu.1
    · k036_done coarse_anchor x d n S anchor hn w i u hu
  have h0 := (congrArg (P k) hu0).mp hp
  have hq0 := (congrArg (fun j => P j 0) hq).mp h0
  refine ⟨i,q,hi',?_⟩
  k036_done hq0

theorem center_ray :
    let L : TangentMat := mfderiv I₄ I₄ (oi) incoming_center
    0 < (O₄).topForm ((oi) incoming_center) (fun i => L (unit i)) := by
  let L : TangentMat := mfderiv I₄ I₄ (oi) incoming_center
  let a : GP031045V2.Piece x d S.completion := Sum.inl (Sum.inr incoming_center)
  have hv : 0 < physicalCalibratedVolume false (fun i => unit i) := by
    have he : (fun i => unit i) = ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
      funext i
      simp only [unit,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rw [he]
    simp only [physicalCalibratedVolume, Bool.false_eq_true, if_false, one_smul]
    rw [physicalFourVolume_basis]
    exact zero_lt_one
  have hp : GP041071.piecePositive x d S.completion a (fun i => L (unit i)) := by
    k036_done (show GP041071.transportedPositive L (physicalCalibratedVolume false)
        (fun i => L (unit i)) from ⟨unit, fun _ => rfl,hv⟩)
  have hq := (GP041071.positiveQuotientFrame_piece x d S.completion (gp) a _).mpr hp
  k036_done (actualAmbientOrientation_ray x d n S hn w.Q.D7 (G₃)
    ((oi) incoming_center) (fun i => L (unit i))).mpr hq
#print axioms center_belongs
#print axioms center_ray
end Knot036.Chart
end

import ConeRegularSite036
import RecoverSource036
import RecoverTarget036
import PositiveClass036
import SilentPhysicalNatural036
import ClearSheet036
import ReadTangent036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import CenterRay036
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

open TE09NormalDensity Geometry.GP01
local notation "G₃" => GP03.actual x d n S hn w.Q.D7

open Knot036.Box P040FourOrientation
open CategoryTheory Knot036.Chains SC20Actual OX07 SC24
open KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0
local notation "Ω₄" => _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry.originalXPhysicalTopForm x d n S
local notation "class₊" => P040OriginalX.originalRationalPositiveClass x d n S
local notation "chain₊" => (Singular (Y:=(X₀))).chainComplex rationalCoeff

theorem cap_preconnected : PreconnectedSpace (X₀) := by
  letI := actualGlobalBlowup_pathConnectedSpace d.disk
  let f := CT09SignedActualResidualPrism.actualCT09WInX x d S.completion
  have hconn : ∀ p q : (X₀), Joined p q := by
    intro p q
    obtain ⟨a,ha⟩ := CT04OriginalXComponentAnchor.actual_CT04_every_original_X_point_joins_W_core
      x d S.completion p
    obtain ⟨b,hb⟩ := CT04OriginalXComponentAnchor.actual_CT04_every_original_X_point_joins_W_core
      x d S.completion q
    exact (ha.trans ((PathConnectedSpace.joined a b).map f.continuous)).trans hb.symm
  letI : Nonempty (X₀) := ⟨(oi) incoming_center⟩
  letI : PathConnectedSpace (X₀) := ⟨inferInstance,hconn⟩
  infer_instance

theorem canonical_anchor (h3 : 2 < n) :
    ∃ i : (A).Chart, axisBase 0 ∈ (A).domain i ∧
      anchored n ((A).projection i) 0 ((cm) i) ∧
      frameTest ((Ω₄).topForm ((A).projection i (axisBase 0)))
        (show TangentMat from mfderiv I₄ I₄ ((cm) i).symm ((A).projection i (axisBase 0))) := by
  have hc := center_belongs x d n S anchor hn w h3
  let j := hc.choose
  let q := hc.choose_spec.choose
  have hj := hc.choose_spec.choose_spec.1
  have hd := hc.choose_spec.choose_spec.2.1
  have ha := hc.choose_spec.choose_spec.2.2
  let u := hj.choose
  have hu' := hj.choose_spec.1
  have he' := hj.choose_spec.2
  have hz : u = 0 :=
    (incoming_only x d n hn S w.Q.D7.charts.beta ((ix) j) u hu'.1 hu'.2 he').choose_spec.2
  have hu := (congrArg (fun z : Axis2 => z ∈ axis_domain x d n S anchor hn w j) hz).mp hu'
  have he := (congrArg (axis_project x d n S anchor hn w j) hz).symm.trans he'
  refine ⟨j,hu.1,coarse_anchor x d n S anchor hn w j 0 hu,?_⟩
  change (A).projection j (axisBase 0) = (oi) incoming_center at he
  let testAt : (X₀) → Prop := fun p =>
    frameTest ((Ω₄).topForm p) (show TangentMat from mfderiv I₄ I₄ ((cm) j).symm p)
  refine Eq.mpr (congrArg testAt he) ?_
  let D : TangentMat := mfderiv I₄ I₄ ((cm) j).symm ((oi) incoming_center)
  let L : TangentMat := mfderiv I₄ I₄ (oi) incoming_center
  have hv : 0 < (Ω₄).topForm ((oi) incoming_center) (fun i => L (unit i)) := by
    apply (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry.originalXPhysicalTopForm_positive
      x d n S ((oi) incoming_center) _).mpr
    have hh := (actualAmbientOrientation_ray x d n S hn w.Q.D7 (G₃)
      ((oi) incoming_center) (fun i => L (unit i))).mp (center_ray x d n S anchor hn w)
    k036_done hh
  have hdet := incoming_center_det x d n hn S q hd ((cm) j) ha
  exact (frame_test_iff ((Ω₄).topForm ((oi) incoming_center)) D L
    (incoming_diff_bijective x d n S)).mpr (mul_pos hv hdet)

theorem class_read (p : X₀) : (PD06.absoluteRestriction (X₀) 4 {p}).hom (class₊) =
    PD05.primitivePointOrientation (X:=(X₀)) (E:=E4) 4 PD04.literalFourClass
      (fourPointChart (Ω₄)) (fourPointChart_source (Ω₄)) p := by
  obtain ⟨T,hT⟩ := Knot036.Numbers.topology_exists d.disk
  k036_done _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry.originalXCT06Positive_point x d n S T hT p

#print axioms cap_preconnected
#print axioms canonical_anchor
#print axioms class_read
end Knot036.Chart
end

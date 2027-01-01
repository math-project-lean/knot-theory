import K036ExplicitApplication
import ConeRegularSite036
import RecoverSource036
import EvaluationCycle036
import RecoverTarget036
import PositiveClass036
import SilentPhysicalNatural036
import ClearSheet036
import ReadTangent036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import CanonicalAnchor036
import OriginalCycles036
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

open TE09NormalDensity Geometry.GP01

open Knot036.Box P040FourOrientation
open CategoryTheory Knot036.Chains SC20Actual OX07 SC24
open KnotHolonomy.ContractRevision20261027.NativeActualCompactAmbientH0
local notation "Ω₄" => _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry.originalXPhysicalTopForm x d n S
local notation "class₊" => P040OriginalX.originalRationalPositiveClass x d n S
open AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
local notation "chain₊" => (Singular (Y:=(X₀))).chainComplex rationalCoeff

local notation "Iₚ" => Knot036.Forms.original_lift w.Q.D7.laws
local notation "DRₚ" => original_closed_comparison x d n S anchor hn w
local notation "cₚ" => ((nativeSSet (A)).chainComplex rationalCoeff)
local notation "Eₚ" => (ContinuousLinearEquiv.refl ℝ E4)

theorem original_positive (h3 : 2 < n) (a : InvariantForm (A) 4)
    (ha : NN (N:=(A)) (Eₚ) a) (j : (A).Chart) (y : (A).Model)
    (hy : y ∈ (A).domain j) (hpos : 0 < value (N:=(A)) (Eₚ) a j y)
    (z : ↥((cₚ).cycles 4))
    (hz : ((chain₊).homologyπ 4).hom (nativeCycleImage (A) 4 z) = (class₊)) :
    0 < ((integration (A) (Iₚ) 4 a).hom (((cₚ).iCycles 4).hom z)).re := by
  letI := cap_preconnected x d n S
  let site := canonical_anchor x d n S anchor hn w h3
  let i := site.choose
  have hi := site.choose_spec
  let cone := k036_call (cone_regular hn (Ω₄) ((A).projection i) ((cm) i))
    [hi.2.1, hi.2.2, (A).domain i, ((A).domain_open i).mem_nhds hi.1]
  let c := cone.choose
  let charts := cone.choose_spec
  let k := charts.choose
  have hk := charts.choose_spec
  have mark := fun (p : X₀) =>
    (congrArg (fun t => (PD06.absoluteRestriction (X₀) 4 {p}).hom t) hz).trans
      (class_read x d n S p)
  refine lt_of_lt_of_eq ?_ (topEval_actual (N:=(A)) (Iₚ) (DRₚ) rfl z a)
  k036_bind (positive_class (N:=(A)) (Eₚ) (Iₚ) (DRₚ) rfl w.Q.D7.laws
    (physical_linear x d n S anchor hn w) (fourPointChart (Ω₄)) (fourPointChart_source (Ω₄))
    (nativeCycleImage (A) 4 z) w.Q.D8.metric) from_slots
    [mark, cycle_native (N:=(A)) z, i, c, hk.1, k, hk.2.1, hk.2.2.1,
     hk.2.2.2.choose, hk.2.2.2.choose_spec, a, ha, j, y, hy, hpos]

theorem original_zero (h3 : 2 < n) (a : InvariantForm (A) 4)
    (ha : NN (N:=(A)) (Eₚ) a)
    (he : ∀ z : ↥((cₚ).cycles 4),
      ((chain₊).homologyπ 4).hom (nativeCycleImage (A) 4 z) = (class₊) →
      ((integration (A) (Iₚ) 4 a).hom (((cₚ).iCycles 4).hom z)).re ≤ 0)
    (j : (A).Chart) (y : (A).Model) (hy : y ∈ (A).domain j) :
    value (N:=(A)) (Eₚ) a j y = 0 := by
  let cycles := all_original_cycles x d n S anchor hn w (class₊)
  let z := cycles.choose
  have hz := cycles.choose_spec
  refine le_antisymm (le_of_not_gt ?_) (ha j y hy)
  intro hpos
  k036_bind (he z hz).not_gt from_slots
    [k036_call (original_positive x d n S anchor hn w h3) [a, ha, j, y, hy, hpos, z, hz]]

#print axioms original_positive
#print axioms original_zero
end Knot036.Chart
end

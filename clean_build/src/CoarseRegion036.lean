import ChartPropagation036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingPlanePhysicalOrientation
import RestrictedAxis036
import CoarseParity036
import ConeChange036
import SubtypeRoots036
import TangentLocal036
import SurfacePoint036
import AreaChange036
import AxialTransport036
import CoarseLinear036
import NormalAcross036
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
local notation "proj" => (A).projection


local notation "au" => axis_domain x d n S anchor hn w
local notation "ap" => axis_project x d n S anchor hn w
local notation "oa" => axis_overlap x d n S anchor hn w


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

local notation "iΣ" => (Subtype.val : (Σx) → (X₀))
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

local notation "ψ" => on_overlap x d n S anchor hn w

private theorem parity_replace_factor {a b c : ℝ} (h : a = b) (hc : b * c = |c|) :
    a * c = |c| :=
  (congrArg (fun r => r * c) h).trans hc

theorem chart_parity (h3 : 2 < n) (i j : (A).Chart) (u : Axis2) (hu : u ∈ (oa) i j) :
    0 < (fderiv ℝ ((ψ) i j) (axisBase u)).det := by
  have hStepLift := change_lift x d n S anchor hn w i j u hu
  let a := hStepLift.choose
  have hi := hStepLift.choose_spec.1
  have hj := hStepLift.choose_spec.2.1
  have ha := hStepLift.choose_spec.2.2.1
  have hv := (axis_change_read x d n S anchor hn w i j u hu).1
  have h₁ := (scale_frame x d n S anchor hn w h3 i u hu.1).1
  have h₂ := (scale_frame x d n S anchor hn w h3 j _ hv).1
  have hStepMoved := moved_blocks x d n S anchor hn w h3 i j a hi hj u hu ha
  have hQ := hStepMoved.2.2.2.1
  have hF := hStepMoved.2.2.2.2.2.2.1
  have hP := hStepMoved.2.2.2.2.2.2.2.1
  have hU := hStepMoved.2.2.2.2.2.2.2.2.1
  have ht := (coarse_linear x d n S anchor hn w h3 i j a hi hj u hu ha).2.2
  have ht' := normal_push x d n S anchor hn w h3 i j a hi hj u hu ha
  have hs := parity_replace_factor hF hU
  exact coarse_parity n _ _ _ _ _ h₁.1 h₂.1 hP hs hQ ht ht'


theorem sigma_common_carrier :
    Geometry.GP03.quotientPhysicalDivisor x d S.completion =
      GP031045Divisor.quotientPhysicalDivisor x d S.completion := by
  have hh : Geometry.GP03.divisorPieceSet x d S.completion =
      GP031045Divisor.divisorPieceSet x d S.completion := by
    funext r
    rcases r with (a|b) | c <;> rfl
  exact congrArg (fun T => SourceOpenCollarGluing.collarQuotient
    (actualTwoCapOverlap x d S.completion) '' T) hh

theorem actual_sigma_connected : PreconnectedSpace (Σx) := by
  have h := Geometry.GP03.ct08_original_seed_in_every_Sigma_component x d S.completion
    (Geometry.GP03.ct08ParamCorePoint x d)
  change PreconnectedSpace ↥(GP031045Divisor.quotientPhysicalDivisor x d S.completion)
  rw [← sigma_common_carrier x d n S]
  letI : TopologicalSpace (Geometry.GP03.OriginalSigma x d S.completion) :=
    inferInstanceAs (TopologicalSpace ↥(Geometry.GP03.quotientPhysicalDivisor x d S.completion))
  k036_done seed_preconnected _ h

def axis_region (i : (A).Chart) : Set (Σx) := (iΣ) ⁻¹' ((ap) i '' (au) i)
local notation "reg" => axis_region x d n S anchor hn w

private theorem region_preimage {X : Type*} {D T V U : Set X}
    (hD : D = T) (hV : V = T ∩ U) :
    (Subtype.val : ↥D → X) ⁻¹' V = (Subtype.val : ↥D → X) ⁻¹' U := by
  ext y
  have hy := (congrArg (fun W : Set X => y.val ∈ W) hD).mp y.property
  have hm := congrArg (fun W : Set X => y.val ∈ W) hV
  exact ⟨fun h => (hm.mp h).2, fun h => hm.mpr ⟨hy,h⟩⟩

private theorem axis_region_eq_image_preimage (h3 : 2 < n) (i : (A).Chart) :
    (reg) i = (iΣ) ⁻¹' ((proj) i '' (A).domain i) := by
  k036_done region_preimage
    (GP031045ReadbackV2.original_physical_divisor_eq_registered x d S.completion)
    (native_axis_image x d n S anchor hn w h3 i)

theorem axis_region_open (h3 : 2 < n) (i : (A).Chart) : IsOpen ((reg) i) := by
  have hO := (A).projection_open i _ ((A).domain_open i) (Set.Subset.refl _)
  exact (congrArg (fun V : Set (Σx) => IsOpen V)
    (axis_region_eq_image_preimage x d n S anchor hn w h3 i)).mpr
    (hO.preimage continuous_subtype_val)

theorem axis_region_cover (h3 : 2 < n) (p : Σx) : ∃ i, p ∈ (reg) i := by
  have point := (A).covers p.val
  let i := point.choose
  have hpt := point.choose_spec
  let v := hpt.choose
  have hv := hpt.choose_spec.1
  have he := hpt.choose_spec.2
  exact ⟨i,(congrArg (fun V : Set (Σx) => p ∈ V)
    (axis_region_eq_image_preimage x d n S anchor hn w h3 i)).mpr ⟨v,hv,he⟩⟩
#print axioms chart_parity
#print axioms sigma_common_carrier
#print axioms actual_sigma_connected
#print axioms axis_region
#print axioms axis_region_open
#print axioms axis_region_cover
end Knot036.Chart
end

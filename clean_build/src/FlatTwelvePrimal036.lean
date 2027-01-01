import K036ExplicitApplication
import FlatTargetMatch036
import FlatSourceRealize036
import NeutralOp036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric
local notation "V" => (EuclideanSpace ℝ (Fin 12))
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "field" => primal_field (A) (F) (g) (Conn).coefficient (H)

local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR

theorem flat_chart_law (i : (A).Chart) (s : (CC).SourceCore) (z : E4) (hz : z ∈ (A).domain i) :
    (L) i ((rs) i s) z = (rt) i ((P) s) z := by
  let G := (CC)
  let v : E4 → NativeOrdered 4 1 ((F) i) := by k036_done s.val i
  let f : E4 → NativeOrdered 4 1 ((F) i) :=
    fun y => (SI) i y (P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR i y (v y))
  have h : f =ᶠ[𝓝 z] v := by
    filter_upwards [((A).domain_open i).mem_nhds hz] with y hy
    k036_done P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR
      i y hy (v y)
  have hj := orderedCovariantTensor_congr_germ (Conn) i f v z h.eq_of_nhds h
  have hJ := congrArg (fun a => (T) i z (Knot036.Cutoff.project (g) (H) i z a)) hj
  let j : G.atlas.Chart := by k036_done i
  let y : G.atlas.Model := by k036_done z
  have hp := Knot036.NativeGraph.plain_read G (BL) s j y (by k036_done hz)
  let H₀ : G.colour j × NativeAlternating G.atlas.dimension 2 (G.colour j) → E4 → V :=
    fun t q => (by k036_done (T) i q (by k036_done t))
  have e₀ := congrArg (fun t => H₀ t z) hp
  let a := (T) i z (Knot036.Cutoff.project (g) (H) i z (orderedCovariantTensor (Conn) i v z))
  refine Eq.trans (b:=a) ?_ ?_
  · k036_done hJ
  · k036_done e₀.symm

private theorem scaled_projection_fixed {M : Type*} [TopologicalSpace M]
    (atlas : NativeAtlasData M) (E : atlas.Chart → Type*)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    (starData : NativeHodgeTwoData atlas E) (j : atlas.Chart)
    (y : atlas.Model) (hy : y ∈ atlas.domain j)
    (b : NativeAlternating atlas.dimension 2 (E j)) :
    starData.star j y (Real.sqrt 2 • nativeSelfDualProjection atlas E starData j y b) =
      Real.sqrt 2 • nativeSelfDualProjection atlas E starData j y b := by
  have hf := nativeSelfDualProjection_fixed atlas E starData j y hy b
  exact (map_smul (starData.star j y) (Real.sqrt 2)
    (nativeSelfDualProjection atlas E starData j y b)).trans
    (congrArg (fun v : NativeAlternating atlas.dimension 2 (E j) => Real.sqrt 2 • v) hf)

theorem flat_chart_return (i : (A).Chart) (f : E4 → V) (z : E4) (hz : z ∈ (A).domain i) :
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i z ((L) i f z)).1),
      ((inv) i z ((L) i f z)).2) = (field) i (fun y => (SI) i y (f y)) z := by
  let a := orderedCovariantTensor (Conn) i (fun y => (SI) i y (f y)) z
  let t := Knot036.Cutoff.project (g) (H) i z a
  have hsd : (H).star i z t.2 = t.2 := by
    let k := realAlternationLinear (A).dimension 2 ((F) i) a
    k036_done k036_call (scaled_projection_fixed (A) (F) (H)) [i, z, hz, k]
  let zz : ↑((A).domain i) := ⟨z,hz⟩
  let b : NativeChartLocalization.genuineTargetFibre (H) (g) (N).D28.native i zz :=
    ⟨t.1, ⟨t.2,hsd⟩⟩
  have hv := k036_call (P038Geometry.originalPhysicalTarget_inverse_target
    x d n S hS hAb pos anchor hn w.Q hR) [i, zz, b]
  let lift := fun u : (F) i × NativeAlternating 4 2 ((F) i) =>
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm u.1,u.2)
  k036_done congrArg lift hv

#print axioms flat_chart_law
#print axioms flat_chart_return
end Knot036.Clear
end

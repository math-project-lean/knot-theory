import JetRepresentation
import PrimalAverage
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import K036ForwardSource
import P043RotationWholeTargetMapsTail
import P053N12OriginalCoreDefect
import ReadOperator
import ClosedSourceValues
import ClosedTargetValues

set_option linter.unusedSectionVars false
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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Analytic.W04.originalConnection x d n S hS hAb anchor hn w.Q
local notation "g" => w.Q.D8.metric
local notation "V" => (EuclideanSpace ℝ (Fin 12))
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "field" => primal_field (A) (F) (g) (Conn).coefficient (H)

def chartOp (i : (A).Chart) (f : E4 → V) (z : E4) : V :=
  readOperator (A) (F) (g) (Conn) (H) i ((SI) i) ((T) i) f z

local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR

theorem chart_law (i : (A).Chart) (s : (CC).SourceCore) (z : E4) (hz : z ∈ (A).domain i) :
    (L) i ((rs) i s) z = (rt) i ((P) s) z := by
  let f := fun y => (SI) i y ((rs) i s y)
  have h : f =ᶠ[𝓝 z] s.val i := by
    filter_upwards [((A).domain_open i).mem_nhds hz] with y hy
    k036_done P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR
      i y hy (s.val i y)
  have hj := orderedCovariantTensor_congr_germ (Conn) i f (s.val i) z h.eq_of_nhds h
  have hp := Knot036.NativeGraph.plain_read (CC) (BL) s i z hz
  have hJ := congrArg (fun a => (T) i z (Knot036.Cutoff.project (g) (H) i z a)) hj
  k036_done hJ.trans (congrArg ((T) i z) hp.symm)

theorem chart_return (i : (A).Chart) (f : E4 → V) (z : E4) (hz : z ∈ (A).domain i) :
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i z ((L) i f z)).1),
      ((inv) i z ((L) i f z)).2) = (field) i (fun y => (SI) i y (f y)) z := by
  let a := orderedCovariantTensor (Conn) i (fun y => (SI) i y (f y)) z
  let t := Knot036.Cutoff.project (g) (H) i z a
  have hsd : (H).star i z t.2 = t.2 := by
    let k := realAlternationLinear (A).dimension 2 ((F) i) a
    let v := nativeSelfDualProjection (A) (F) (H) i z k
    have hmap := map_smul ((H).star i z) (Real.sqrt 2) v
    have hfix := nativeSelfDualProjection_fixed (A) (F) (H) i z hz k
    have hscale := congrArg (fun u : NativeAlternating (A).dimension 2 ((F) i) =>
      Real.sqrt 2 • u) hfix
    k036_done hmap.trans hscale
  let zz : ↑((A).domain i) := ⟨z,hz⟩
  let b : NativeChartLocalization.genuineTargetFibre (H) (g) (N).D28.native i zz :=
    ⟨t.1, ⟨t.2,hsd⟩⟩
  have hv := P038Geometry.originalPhysicalTarget_inverse_target
    x d n S hS hAb pos anchor hn w.Q hR i zz b
  let lift := fun u : (F) i × NativeAlternating 4 2 ((F) i) =>
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm u.1,u.2)
  k036_done congrArg lift hv

theorem chart_coefficients (i : (A).Chart) :
    ∃ (a : Fin 4 → E4 → V →L[ℝ] V) (b : E4 → V →L[ℝ] V),
      (∀ j, ContDiffOn ℝ ∞ (a j) ((A).domain i)) ∧ ContDiffOn ℝ ∞ b ((A).domain i) ∧
      ∀ f : E4 → V, ContDiffOn ℝ ∞ f ((A).domain i) → ∀ z ∈ (A).domain i,
        (L) i f z = operate a b f z := by
  have hs := P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have ht := P038Geometry.originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hc := Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn w.Q i
  have hΓ := P026LC.nativeLC_smooth (A) (g) i
  have hsm := readOperator_smooth (A) (F) (g) (Conn) (H) i ((SI) i) ((T) i) hs ht hc hΓ
  have hlin := readOperator_linear (A) (F) (g) (Conn) (H) i ((SI) i) ((T) i) hs
  have hloc := readOperator_local (A) (F) (g) (Conn) (H) i ((SI) i) ((T) i) hs
  k036_bind (represent_first ((A).domain i) ((A).domain_open i) ((L) i)) from_slots
    [hsm,hlin,hloc]

#print axioms chartOp
#print axioms chart_law
#print axioms chart_return
#print axioms chart_coefficients
end Knot036.Chart
end

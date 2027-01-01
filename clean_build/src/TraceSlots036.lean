import P053N12OriginalNativeCompleteness
import P037SameOriginalWitness
import ActualJacobian
import TwistedMatrix
import TargetPhysicalPair
import OrderedPhysicalPair
import ScalarGradient036
import GradientAlternation036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart
open Knot036.Trivial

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh
open Knot036.Gaussian
open Knot036.Cutoff
open NativeTargetJets
open NativeExteriorJets
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

private theorem sector_pair_unit (R : Frame4) (j k : Fin 4) (a : ℝ)
    (h : inner ℝ (R.symm (R (unit j))) (R.symm (R (unit k))) = a) :
    a = if j = k then 1 else 0 := by
  rw [← h, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  simpa only [EuclideanSpace.basisFun_apply, unit] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal) j k

private theorem sector_sum_unit {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (R : Frame4) (t : NativeOrdered 4 2 Y) :
    (∑ j, t (fun _ : Fin 2 => R (unit j))) = ∑ j, t ![R (unit j),R (unit j)] := by
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg t (show (fun _ : Fin 2 => R (unit j)) = ![R (unit j),R (unit j)] by
    funext k; fin_cases k <;> rfl)

def sector_trace (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (t : NativeOrdered 4 2 ((F) i)) :=
  let R := (RFr) i z
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let hr : ∀ j k : Fin 4, (g).tensor i z (R (unit j)) (R (unit k)) =
      if j = k then 1 else 0 := by
    intro j k
    have hf : inner ℝ (R.symm (R (unit j))) (R.symm (R (unit k))) =
        (g).tensor i z (R (unit j)) (R (unit k)) := by
      k036_done P038Geometry.coframeField_pairing ((A).domain i) ((g).tensor i)
        ((g).symmetric i) ((g).positive i) e z hz (R (unit j)) (R (unit k))
    exact sector_pair_unit R j k _ hf
  (frameTrace_eq_metricTrace (g) i z hz (fun j => R (unit j)) hr t).symm.trans
    (sector_sum_unit R t)

private theorem one_slots {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : Fin 4 → E4) (R : Frame4) (h : ∀ j, R (EuclideanSpace.basisFun (Fin 4) ℝ j) = f j)
    (a b : NativeOrdered 4 1 Y) :
    (∑ j, inner ℝ (a (fun _ => f j)) (b (fun _ => f j))) =
      ∑ j, inner ℝ (a ![R (unit j)]) (b ![R (unit j)]) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hvec : (fun _ : Fin 1 => f j) = ![R (unit j)] := by
    funext k
    fin_cases k
    rw [← h j, EuclideanSpace.basisFun_apply] <;> rfl
  exact congrArg (fun t : Fin 1 → E4 => inner ℝ (a t) (b t)) hvec

private theorem two_slots {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : Fin 4 → E4) (R : Frame4) (h : ∀ j, R (EuclideanSpace.basisFun (Fin 4) ℝ j) = f j)
    (a b : NativeAlternating 4 2 Y) :
    (∑ k : Fin 2 → Fin 4, inner ℝ (a (fun j => f (k j))) (b (fun j => f (k j)))) =
      ∑ k : Fin 2 → Fin 4,
       inner ℝ (a (fun j => R (unit (k j)))) (b (fun j => R (unit (k j)))) := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hvec : (fun j : Fin 2 => f (k j)) = (fun j => R (unit (k j))) := by
    funext j
    rw [← h (k j), EuclideanSpace.basisFun_apply] <;> rfl
  exact congrArg (fun t : Fin 2 → E4 => inner ℝ (a t) (b t)) hvec

private theorem transport_source {a b c d r : ℝ} (h : a = r*b) (h' : b = c)
    (hd : c = d) {t : ℝ} (ht : t ^ 2 = r) : a = t ^ 2 * d := by
  rw [h,ht,h',hd]

private theorem transport_target {a b r z x y p q t : ℝ}
    (h : r*b = a) (h' : b = x + (1/2:ℝ)*y) (hx : x = z)
    (hy : p = y) (hq : p = q) (ht : t ^ 2 = r) :
    a = t ^ 2 * (z + (1/2:ℝ)*q) := by rw [← h,h',hx,← hy,hq,ht]
def source_slots (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (u v : (F1) i) :=
  let he := P038Geometry.originalPhysicalSource_pairing
    x d n S hS hAb pos anchor hn w.Q hR i z hz u v
  let ha := P038Geometry.actualSourceFrame_inner (g) (Bₐ) i z hz u v
  let hh := P038Geometry.originalHalfDensity_sq x d n S anchor hn w.Q i z hz
  let hc := one_slots (P038Geometry.actualTangentFrame (g) i z) ((RFr) i z)
    (actual_jacobian x d n S anchor hn w.Q i z hz).2.1 u v
  transport_source he ha hc hh

def target_slots (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (u v : (FT) i) (hu : (H).star i z u.2 = u.2) (hv : (H).star i z v.2 = v.2) :=
  let he := target_physical_pair x d n S hS hAb pos anchor hn w.Q hR i z hz u v hu hv
  let h0 : nativeOrderedPairing (V := (F)) (g) i z u.1 v.1 =
      inner ℝ (u.1 Fin.elim0) (v.1 Fin.elim0) := by
    refine (nativeOrderedPairing_eq_frame (V := (F)) (q := 0) (g) i z hz u.1 v.1).symm.trans ?_
    refine (Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin (A).dimension)).trans ?_
    exact congrArg (fun w : Fin 0 → E4 => inner ℝ (u.1 w) (v.1 w)) (Subsingleton.elim _ _)
  let h2 := P038Geometry.actualTangentFrame_pairing (g) i z hz
    u.2.toContinuousMultilinearMap v.2.toContinuousMultilinearMap
  let ha := P053.DeckPhysicalPairing.genuineTargetPairingCLM_eq (A) (F) (g) i z hz u v
  let hh := P038Geometry.originalHalfDensity_sq x d n S anchor hn w.Q i z hz
  let hc := two_slots (P038Geometry.actualTangentFrame (g) i z) ((RFr) i z)
    (actual_jacobian x d n S anchor hn w.Q i z hz).2.1 u.2 v.2
  transport_target he ha h0 h2 hc hh

#print axioms sector_trace
#print axioms source_slots
#print axioms target_slots
end Knot036.Coh
end

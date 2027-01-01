import LineField036
import TraceSlots036
import Helmholtz036
import ClosedSourceValues
import Unweight
import FlatClosedSourceValues036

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
open Knot036.Chart Knot036.Trivial Knot036.Clear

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "Sc" => (ActualNativeCores.Scalar (A) (F) (neutral (Bₐ)) (R₀))
local notation "Grad" => scalarGradient (Bₐ) (R₀) (R₁) w.Q.D7.laws
local notation "RFr" => P038Geometry.actualTangentFrameCLE (g)
local notation "ΓFr" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "μ₀" i:arg => volume.restrict ((A).domain i)

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))
local notation "Fld" => asField (V:=(F))

private theorem gradient_pair {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : Plane → Y) (t s : NativeOrdered 4 1 Y)
    (R : Frame4) (z : Plane) (r a : ℝ)
    (ha : a = r^2 * ∑ j, inner ℝ (t ![R (unit j)]) (s ![R (unit j)]))
    (ht : ∀ v, t ![v] = fderiv ℝ f z v) :
    a = r^2 * ∑ j, inner ℝ (fderiv ℝ f z (R (unit j))) (asLine s (R (unit j))) := by
  simp only [ha,ht,asLine_apply]

theorem source_reading (f : Sc) (s : One)
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    inner ℝ ((rs) i ((Grad) f) z) ((rs) i s z) =
      (HH) i z ^ 2 * ∑ j, inner ℝ (fderiv ℝ (fun y => f.val i y Fin.elim0) z ((RFr) i z (unit j)))
        ((Fld) i (s.val i) z ((RFr) i z (unit j))) := by
  have hs := source_slots x d n S hS hAb pos anchor hn w hR i z hz
    (((Grad) f).val i z) (s.val i z)
  have ht := scalarGradient_read (Bₐ) (R₀) (R₁) w.Q.D7.laws f i z hz
  k036_done gradient_pair (fun y => f.val i y Fin.elim0)
    (((Grad) f).val i z) (s.val i z) ((RFr) i z) z ((HH) i z) _ hs ht

private theorem trace_combine {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (s : Plane → Plane →L[ℝ] Y) (R : Frame4) (Γ : Plane →L[ℝ] Plane →L[ℝ] Plane) (z : Plane)
    (a b : Y) (t : NativeOrdered 4 2 Y) (ha : a = -b)
    (hb : b = ∑ j, t ![R (unit j),R (unit j)])
    (ht : ∀ u v, t ![u,v] = fderiv ℝ s z u v - s z (Γ u v)) :
    a = -∑ j, (fderiv ℝ s z (R (unit j)) (R (unit j)) - s z (Γ (R (unit j)) (R (unit j)))) := by
  simp only [ha,hb,ht]

theorem minus_reading (s : One) (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
    ((P) s).1.val i z Fin.elim0 =
      -∑ j, (fderiv ℝ ((Fld) i (s.val i)) z ((RFr) i z (unit j)) ((RFr) i z (unit j)) -
        (Fld) i (s.val i) z ((ΓFr) i z ((RFr) i z (unit j)) ((RFr) i z (unit j)))) := by
  let t := orderedCovariantTensor (Conn) i (s.val i) z
  have hd := ((NativeCompactCore.core_smooth s i).contDiffAt
    (((A).domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have ha := plain_minus (CC) (BL) s i z hz
  have hb := sector_trace x d n S hS hAb anchor hn w i z hz t
  have ht := line_cov (V:=(F)) (g) i (s.val i) z hd
  k036_done trace_combine ((Fld) i (s.val i)) ((RFr) i z) ((ΓFr) i z) z
    (((P) s).1.val i z Fin.elim0) (metricTrace (g) i z t) t ha hb ht

#print axioms source_reading
#print axioms minus_reading
end Knot036.Coh
end

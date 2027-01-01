import SlotMove
import MatchedCapCharts
import PhysicalGradient
import IncomingScatter
import CapRound
import FlatSymbol
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationNativeCoordinates NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037IncomingShort.chartedSpace x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "fZ" => P043RotationPhysicalCutoff.fIncoming x d n S hn anchor B
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) SphereTimeModel C D F i j


local notation "Ix" => (P037IncomingOriented.nativeAtlas x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le).Chart
local notation "Jx" => P043IncomingCylinderAtlas.ChartIndex
local notation "ZChart" => P043IncomingCylinderAtlas.charts n
local notation "τ[" i "," j "]" => cylinderToCap[i,j.1]
local notation "φ[" i "," j "]" => (fun z : E4 => localToGlobal (𝓡 4) C L i (cylinderToCap[i,j.1] z))

local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) false
local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ZU" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "PZ" => (ZU).atlas.projection
local notation "K₁" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "fc" => fCylinder x d n S hn anchor B false



theorem incoming_posting_slots (s : (NU).SourceCore) (t : (NU).TargetCore) :
    letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (ZChart j).target → z ∈ (τ[i,j]).source → 
    let r := runLinear K₁ s
    let u := runLinear K₀ t
    let ψ : E4 → E4 := φ[i,j]
    let c := fc (PZ j z)
    (∀ v : E4, r.val j z ![v] = c • s.val () (ψ z) ![fderiv ℝ ψ z v]) ∧
    u.1.val j z Fin.elim0 = c • t.1.val () (ψ z) Fin.elim0 ∧
    ∀ v : Fin 2 → E4, u.2.val.val j z v =
      c • t.2.val.val () (ψ z) (fun a => fderiv ℝ ψ z (v a)) := by
  letI := CS
  intro i j z hz hφ
  let ψ : E4 → E4 := φ[i,j]
  let r := runLinear K₁ s
  let u := runLinear K₀ t
  let c := fc (PZ j z)
  let p := (D j.1).symm z
  have hc : (fZ) p = c := by k036_done incoming_f_physical x d n S hn anchor B p
  have h1 := toCylinder_source_read x d n hn S hS hAb anchor B D26 (δ) s
  have h02 := toCylinder_read x d n hn S hS hAb anchor B D26 (δ) t
  have hR := incoming_scatter x d n hn S hS hAb anchor B D26
    1 s r h1 i j z hz hφ
  have hU := incoming_scatter x d n hn S hS hAb anchor B D26
    0 t.1 u.1 h02.1 i j z hz hφ
  have hT := incoming_scatter x d n hn S hS hAb anchor B D26
    2 (Nord t.2) (Zord u.2) h02.2 i j z hz hφ
  k036_bind (low_slots (V:=Col)) from_slots [fderiv ℝ ψ z,(fZ) p,c,hc,
    s.val () (ψ z),r.val j z,t.1.val () (ψ z),u.1.val j z,
    (Nord t.2).val () (ψ z),(Zord u.2).val j z,hR,hU,hT]

#print axioms incoming_posting_slots
end Knot036.Back.Incoming
end

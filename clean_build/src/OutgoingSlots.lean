import SlotMove
import MatchedCapCharts
import PhysicalGradient
import OutgoingScatter
import CapRound
import FlatSymbol
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Outgoing

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
  SourceCapFilledHausdorff SourceCapFilledChartedSpace
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource P043RotationPartialCopy NativeFiniteJets
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C₀" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fZ" => P043RotationPhysicalCutoff.fOutgoing x d n S hn anchor B
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) J C D F i j
local notation "QCap" q => P043RotationOutgoingRefinementEnergy.QuotientCore x d n hn S hS hAb anchor B D26 q
local notation "QCyl" q => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor B D26 q

local notation "Ix" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS
local notation "Jx" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "NChart" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "ZChart" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "τ[" i "," j "]" => cylinderToCap[i.1,j.1]

local notation "φ[" i "," j "]" => (⇑(cylinderToCap[i.1,j.1]))

local notation "δ" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta) true
local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "ZU" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 (δ) (-(δ))
local notation "PZ" => (ZU).atlas.projection
local notation "K₁" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "K₀" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 (δ) (-(δ)) (δ) (-(δ))
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "fc" => fCylinder x d n S hn anchor B true



theorem outgoing_posting_slots (s : (NU).SourceCore) (t : (NU).TargetCore) :
    letI := CS; ∀ (i : Ix) (j : Jx) (z : E4),
    z ∈ (ZChart j).target → z ∈ (τ[i,j]).source → φ[i,j] z ∈ (NChart i).target →
    let r := runLinear K₁ s
    let u := runLinear K₀ t
    let ψ : E4 → E4 := φ[i,j]
    let c := fc (PZ j z)
    (∀ v : E4, r.val j z ![v] = c • s.val i (ψ z) ![fderiv ℝ ψ z v]) ∧
    u.1.val j z Fin.elim0 = c • t.1.val i (ψ z) Fin.elim0 ∧
    ∀ v : Fin 2 → E4, u.2.val.val j z v =
      c • t.2.val.val i (ψ z) (fun a => fderiv ℝ ψ z (v a)) := by
  letI := CS
  intro i j z hz hφ hi
  let ψ : E4 → E4 := φ[i,j]
  let r := runLinear K₁ s
  let u := runLinear K₀ t
  let c := fc (PZ j z)
  let p := (D j.1).symm z
  have hc : (fZ) p = c := by k036_done outgoing_f_physical x d n S hn anchor B p
  have h1 := toCylinder_source_read x d n hn S hS hAb anchor B D26 (δ) s
  have h02 := toCylinder_read x d n hn S hS hAb anchor B D26 (δ) t
  have hR := outgoing_scatter x d n hn S hS hAb anchor B D26
    1 s r h1 i j z hz hφ hi
  have hU := outgoing_scatter x d n hn S hS hAb anchor B D26
    0 t.1 u.1 h02.1 i j z hz hφ hi
  have hT := outgoing_scatter x d n hn S hS hAb anchor B D26
    2 (Nord t.2) (Zord u.2) h02.2 i j z hz hφ hi
  k036_bind (low_slots (V:=Col)) from_slots [fderiv ℝ ψ z,(fZ) p,c,hc,
    s.val i (ψ z),r.val j z,t.1.val i (ψ z),u.1.val j z,
    (Nord t.2).val i (ψ z),(Zord u.2).val j z,hR,hU,hT]

#print axioms outgoing_posting_slots
end Knot036.Back.Outgoing
end

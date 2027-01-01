import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPairOrderedCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetFamilies

/-! All finite ordered scalar/covector jets on the same actual S-dependent
I01 core, with the actual original boundary connection and actual full
chart metric. Local higher smoothness and linearity are consequences.
Physical original jetAt readback is supplied separately; integrability is
not part of this carrier or a new premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetFamilies
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryActualAtlas BoundaryActualCore BoundaryActualPairOrderedCore
open BoundaryOrderedJetFamilies BoundaryActualConnection

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def scalarJet (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model) :
    NativeOrdered 3 (0+k) HilbertSU2 :=
  coreJet (connection S hS side) (scalarCore S hS side u) k i x

def covectorJet (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model) :
    NativeOrdered 3 (1+k) HilbertSU2 :=
  coreJet (connection S hS side) (covectorCore S hS side u) k i x

theorem scalarJet_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ (scalarJet S hS side u k i) ((atlas S hS side).domain i) :=
  coreJet_smooth _ _ (coefficient_smooth S hS side) (christoffel_smooth S hS side) k i

theorem covectorJet_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ (covectorJet S hS side u k i) ((atlas S hS side).domain i) :=
  coreJet_smooth _ _ (coefficient_smooth S hS side) (christoffel_smooth S hS side) k i

def scalarJetLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model)
    (hx : x ∈ (atlas S hS side).domain i) : Core S hS side →ₗ[ℝ] NativeOrdered 3 (0+k) HilbertSU2 :=
  (coreJetLinear (connection S hS side) (coefficient_smooth S hS side)
    (christoffel_smooth S hS side) k i x hx).comp (scalarCore S hS side)

def covectorJetLinear (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model)
    (hx : x ∈ (atlas S hS side).domain i) : Core S hS side →ₗ[ℝ] NativeOrdered 3 (1+k) HilbertSU2 :=
  (coreJetLinear (connection S hS side) (coefficient_smooth S hS side)
    (christoffel_smooth S hS side) k i x hx).comp (covectorCore S hS side)

@[simp] theorem scalarJetLinear_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model)
    (hx : x ∈ (atlas S hS side).domain i) (u : Core S hS side) :
    scalarJetLinear S hS side k i x hx u = scalarJet S hS side u k i x := rfl

@[simp] theorem covectorJetLinear_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model)
    (hx : x ∈ (atlas S hS side).domain i) (u : Core S hS side) :
    covectorJetLinear S hS side k i x hx u = covectorJet S hS side u k i x := rfl

def scalarJetEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model) : ℝ :=
  nativeOrderedPairing (V := fun _ => HilbertSU2) (BoundaryActualMetric.metric S hS side) i x
    (scalarJet S hS side u k i x) (scalarJet S hS side u k i x)

def covectorJetEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model) : ℝ :=
  nativeOrderedPairing (V := fun _ => HilbertSU2) (BoundaryActualMetric.metric S hS side) i x
    (covectorJet S hS side u k i x) (covectorJet S hS side u k i x)

theorem scalarJetEnergy_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ (scalarJetEnergy S hS side u k i) ((atlas S hS side).domain i) :=
  nativeOrderedPairing_smooth (V := fun _ => HilbertSU2) _ i _ _
    (scalarJet_smooth S hS side u k i) (scalarJet_smooth S hS side u k i)

theorem covectorJetEnergy_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ (covectorJetEnergy S hS side u k i) ((atlas S hS side).domain i) :=
  nativeOrderedPairing_smooth (V := fun _ => HilbertSU2) _ i _ _
    (covectorJet_smooth S hS side u k i) (covectorJet_smooth S hS side u k i)

theorem scalarJetEnergy_eq_frame (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart)
    (x : (atlas S hS side).Model) (hx : x ∈ (atlas S hS side).domain i) :
    scalarJetEnergy S hS side u k i x = orderedCoefficientEnergy
      (Geometry.GG37.nativeMetricFrame _ (BoundaryActualMetric.metric S hS side) i x)
      (scalarJet S hS side u k i x) :=
  (nativeOrderedEnergy_eq_intrinsic (V := fun _ => HilbertSU2) _ i x hx _).symm

theorem covectorJetEnergy_eq_frame (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ) (i : (atlas S hS side).Chart)
    (x : (atlas S hS side).Model) (hx : x ∈ (atlas S hS side).domain i) :
    covectorJetEnergy S hS side u k i x = orderedCoefficientEnergy
      (Geometry.GG37.nativeMetricFrame _ (BoundaryActualMetric.metric S hS side) i x)
      (covectorJet S hS side u k i x) :=
  (nativeOrderedEnergy_eq_intrinsic (V := fun _ => HilbertSU2) _ i x hx _).symm

def pairJetEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
    (u : Core S hS side) (m : ℕ) (i : (atlas S hS side).Chart) (x : (atlas S hS side).Model) : ℝ :=
  ∑ k ∈ Finset.range (m+1), (scalarJetEnergy S hS side u k i x + covectorJetEnergy S hS side u k i x)

theorem pairJetEnergy_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (m : ℕ) (i : (atlas S hS side).Chart) :
    ContDiffOn ℝ ∞ (pairJetEnergy S hS side u m i) ((atlas S hS side).domain i) :=
  ContDiffOn.sum (fun k _ => (scalarJetEnergy_smooth S hS side u k i).add
    (covectorJetEnergy_smooth S hS side u k i))

#print axioms scalarJetLinear
#print axioms covectorJetLinear
#print axioms pairJetEnergy_smooth
#print axioms covectorJetEnergy_eq_frame

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetFamilies

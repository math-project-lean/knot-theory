import P053N12OriginalCylinderGenuineCore
import P053N12OriginalCylinderPairing
import P053E29CompletionCoreEquivalence
import P053E29ConstructedTargetI13
set_option linter.unusedSectionVars false
set_option quotPrecheck false

/-! Canonical completion of the exact original cylinder source and genuine
self-dual target core isometries, at every separate nonnegative order.
The original inclusions commute because the same literal core map is used
at every order. No density of an independent raw Sobolev space is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderCompletion
open scoped P053E29Cap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product
open P037NativeAtlas P037OriginalFlat P037ActualNative P037ProductCalibration
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open I13OriginalGlobalPairing
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) [NeZero n]
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)

namespace Incoming
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .incomingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .incomingCylinder Hraw
local notation "NK" q => P053E29Cap.actualPhysicalNorm x d S hS hAb anchor D26 hn G .incomingCylinder q
local notation "AS" m => P053E29Cap.auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .incomingCylinder 1 m
local notation "AT" m => P053E29Cap.genuineForm x d S hS hAb anchor D26 hn G .incomingCylinder Hraw (NK 0) (NK 2) m
local notation "QForm[" q "," m "]" => globalFiniteJetPreInner (R:=(C).ordered q)
  (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
  (C).actual_first_covariant m (C).measure
local notation "BS" m => QForm[1, m]
local notation "BT" m => globalExteriorFiniteJetPreInner (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant m (C).measure
  ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge
local notation "LS" => P053N12OriginalCylinderGenuineCore.Incoming.sourceEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "LT" => P053N12OriginalCylinderGenuineCore.Incoming.targetEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "ord" q => P053N12OriginalCylinderPairing.Incoming.ordered
  x d n hn S hS hAb anchor G D26 delta mu q

theorem source_inner (m : ℕ) (a b : Raw 1) :
    (BS m).inner (LS a) (LS b) = (AS m).inner a b := by
  have h := P053N12OriginalCylinderPairing.Incoming.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 1 m a b
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at h
  exact h

theorem target_inner (m : ℕ) (a b : RawTarget) :
    (BT m).inner (LT a) (LT b) = (AT m).inner a b := by
  have h0 := P053N12OriginalCylinderPairing.Incoming.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 0 m a.1 b.1
  have h2 := P053N12OriginalCylinderPairing.Incoming.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 2 m a.2.val b.2.val
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at h0
  have hf : (Nat.factorial 2 : ℝ)⁻¹ = (1/2 : ℝ) := by norm_num
  rw [hf] at h2
  change (QForm[0, m]).inner ((ord 0) a.1) ((ord 0) b.1) +
    (1/2 : ℝ) * (QForm[2, m]).inner ((ord 2) a.2.val) ((ord 2) b.2.val) =
    ((NK 0).form m).inner a.1 b.1 + ((NK 2).form m).inner a.2.val b.2.val
  exact congrArg₂ (fun r s : ℝ => r+s) h0 h2

def sourceCompletion (m : ℕ) : completedCore (AS m) ≃ₗᵢ[ℝ] completedCore (BS m) :=
  P053.E29CompletionCoreEquivalence.equiv (AS m) (BS m) LS
    (fun a => source_inner x d n hn S hS hAb anchor G D26 delta mu m a a)

def targetCompletion (m : ℕ) : completedCore (AT m) ≃ₗᵢ[ℝ] completedCore (BT m) :=
  P053.E29CompletionCoreEquivalence.equiv (AT m) (BT m) LT
    (fun a => target_inner x d n hn S hS hAb anchor G D26 delta mu m a a)

local notation "ES" => sourceCompletion x d n hn S hS hAb anchor G D26 delta mu
local notation "ET" => targetCompletion x d n hn S hS hAb anchor G D26 delta mu

theorem sourceCompletion_core (m : ℕ) (a : Raw 1) :
    ES m (coreInsertion (AS m) a) = coreInsertion (BS m) (LS a) :=
  P053.E29CompletionCoreEquivalence.equiv_core (AS m) (BS m) LS
    (fun a => source_inner x d n hn S hS hAb anchor G D26 delta mu m a a) a

theorem targetCompletion_core (m : ℕ) (a : RawTarget) :
    ET m (coreInsertion (AT m) a) = coreInsertion (BT m) (LT a) :=
  P053.E29CompletionCoreEquivalence.equiv_core (AT m) (BT m) LT
    (fun a => target_inner x d n hn S hS hAb anchor G D26 delta mu m a a) a

local notation "ASDown[" lo "," hi "," hle "]" => P053E29Cap.auxiliaryOrderMap
  x d S hS hAb anchor D26 hn G .incomingCylinder 1 lo hi hle
local notation "ATDown[" lo "," hi "," hle "]" => P053E29Cap.actualGenuineOrderMap
  x d S hS hAb anchor D26 hn G .incomingCylinder Hraw lo hi hle
local notation "BSDown[" lo "," hi "," hle "]" => globalOrderMap (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant (C).measure ((C).ordered 1) lo hi hle
local notation "BTDown[" lo "," hi "," hle "]" => globalTargetOrderMap (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant (C).measure
  ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge lo hi hle

/-- The original full-order inclusion commutes on the entire completion. -/
theorem sourceCompletion_order (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (AS hi)) :
    BSDown[lo, hi, hle] (ES hi u) = ES lo (ASDown[lo, hi, hle] u) := by
  have hCore (a : Raw 1) :
      (BSDown[lo, hi, hle]) (ES hi (coreInsertion (AS hi) a)) =
        ES lo ((ASDown[lo, hi, hle]) (coreInsertion (AS hi) a)) := by
    have hHi := sourceCompletion_core x d n hn S hS hAb anchor G D26 delta mu hi a
    have hLo := sourceCompletion_core x d n hn S hS hAb anchor G D26 delta mu lo a
    have hPhysical := I13OriginalGlobalPairing.globalOrderMap_core
      (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
      (C).actual_first_covariant (C).measure ((C).ordered 1) lo hi hle (LS a)
    have hRaw := P053E29Cap.auxiliaryOrderMap_core
      x d S hS hAb anchor D26 hn G .incomingCylinder 1 lo hi hle a
    exact (congrArg (fun v : completedCore (BS hi) => (BSDown[lo, hi, hle]) v) hHi).trans
      (hPhysical.trans
        ((congrArg (fun v : completedCore (AS lo) => ES lo v) hRaw).trans hLo).symm)
  have h : (fun v : completedCore (AS hi) => (BSDown[lo, hi, hle]) (ES hi v)) =
      (fun v => ES lo ((ASDown[lo, hi, hle]) v)) :=
    (coreInsertion_denseRange (AS hi)).equalizer
      ((BSDown[lo, hi, hle]).continuous.comp (ES hi).continuous)
      ((ES lo).continuous.comp (ASDown[lo, hi, hle]).continuous)
      (funext hCore)
  exact congrFun h u

theorem targetCompletion_order (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (AT hi)) :
    BTDown[lo, hi, hle] (ET hi u) = ET lo (ATDown[lo, hi, hle] u) := by
  have hCore (a : RawTarget) :
      (BTDown[lo, hi, hle]) (ET hi (coreInsertion (AT hi) a)) =
        ET lo ((ATDown[lo, hi, hle]) (coreInsertion (AT hi) a)) := by
    have hHi := targetCompletion_core x d n hn S hS hAb anchor G D26 delta mu hi a
    have hLo := targetCompletion_core x d n hn S hS hAb anchor G D26 delta mu lo a
    have hPhysical := I13OriginalGlobalPairing.globalTargetOrderMap_core
      (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
      (C).actual_first_covariant (C).measure ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge lo hi hle (LT a)
    have hRaw := P053E29Cap.actualGenuineOrderMap_core
      x d S hS hAb anchor D26 hn G .incomingCylinder Hraw lo hi hle a
    exact (congrArg (fun v : completedCore (BT hi) => (BTDown[lo, hi, hle]) v) hHi).trans
      (hPhysical.trans
        ((congrArg (fun v : completedCore (AT lo) => ET lo v) hRaw).trans hLo).symm)
  have h : (fun v : completedCore (AT hi) => (BTDown[lo, hi, hle]) (ET hi v)) =
      (fun v => ET lo ((ATDown[lo, hi, hle]) v)) :=
    (coreInsertion_denseRange (AT hi)).equalizer
      ((BTDown[lo, hi, hle]).continuous.comp (ET hi).continuous)
      ((ET lo).continuous.comp (ATDown[lo, hi, hle]).continuous)
      (funext hCore)
  exact congrFun h u

#print axioms source_inner
#print axioms target_inner
#print axioms sourceCompletion
#print axioms targetCompletion
#print axioms sourceCompletion_core
#print axioms targetCompletion_core
#print axioms sourceCompletion_order
#print axioms targetCompletion_order
end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 delta mu
local notation "Raw" q => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "Hraw" => P053E29Cap.originalHodgeTwo x d S hS hAb anchor hn G .outgoingCylinder
local notation "RawTarget" => P053E29Cap.GenuineCore x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw
local notation "NK" q => P053E29Cap.actualPhysicalNorm x d S hS hAb anchor D26 hn G .outgoingCylinder q
local notation "AS" m => P053E29Cap.auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G .outgoingCylinder 1 m
local notation "AT" m => P053E29Cap.genuineForm x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw (NK 0) (NK 2) m
local notation "QForm[" q "," m "]" => globalFiniteJetPreInner (R:=(C).ordered q)
  (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
  (C).actual_first_covariant m (C).measure
local notation "BS" m => QForm[1, m]
local notation "BT" m => globalExteriorFiniteJetPreInner (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant m (C).measure
  ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge
local notation "LS" => P053N12OriginalCylinderGenuineCore.Outgoing.sourceEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "LT" => P053N12OriginalCylinderGenuineCore.Outgoing.targetEquivalence
  x d n hn S hS hAb anchor G D26 delta mu
local notation "ord" q => P053N12OriginalCylinderPairing.Outgoing.ordered
  x d n hn S hS hAb anchor G D26 delta mu q

theorem source_inner (m : ℕ) (a b : Raw 1) :
    (BS m).inner (LS a) (LS b) = (AS m).inner a b := by
  have h := P053N12OriginalCylinderPairing.Outgoing.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 1 m a b
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at h
  exact h

theorem target_inner (m : ℕ) (a b : RawTarget) :
    (BT m).inner (LT a) (LT b) = (AT m).inner a b := by
  have h0 := P053N12OriginalCylinderPairing.Outgoing.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 0 m a.1 b.1
  have h2 := P053N12OriginalCylinderPairing.Outgoing.physical_inner
    x d n hn S hS hAb anchor G D26 delta mu 2 m a.2.val b.2.val
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at h0
  have hf : (Nat.factorial 2 : ℝ)⁻¹ = (1/2 : ℝ) := by norm_num
  rw [hf] at h2
  change (QForm[0, m]).inner ((ord 0) a.1) ((ord 0) b.1) +
    (1/2 : ℝ) * (QForm[2, m]).inner ((ord 2) a.2.val) ((ord 2) b.2.val) =
    ((NK 0).form m).inner a.1 b.1 + ((NK 2).form m).inner a.2.val b.2.val
  exact congrArg₂ (fun r s : ℝ => r+s) h0 h2

def sourceCompletion (m : ℕ) : completedCore (AS m) ≃ₗᵢ[ℝ] completedCore (BS m) :=
  P053.E29CompletionCoreEquivalence.equiv (AS m) (BS m) LS
    (fun a => source_inner x d n hn S hS hAb anchor G D26 delta mu m a a)

def targetCompletion (m : ℕ) : completedCore (AT m) ≃ₗᵢ[ℝ] completedCore (BT m) :=
  P053.E29CompletionCoreEquivalence.equiv (AT m) (BT m) LT
    (fun a => target_inner x d n hn S hS hAb anchor G D26 delta mu m a a)

local notation "ES" => sourceCompletion x d n hn S hS hAb anchor G D26 delta mu
local notation "ET" => targetCompletion x d n hn S hS hAb anchor G D26 delta mu

theorem sourceCompletion_core (m : ℕ) (a : Raw 1) :
    ES m (coreInsertion (AS m) a) = coreInsertion (BS m) (LS a) :=
  P053.E29CompletionCoreEquivalence.equiv_core (AS m) (BS m) LS
    (fun a => source_inner x d n hn S hS hAb anchor G D26 delta mu m a a) a

theorem targetCompletion_core (m : ℕ) (a : RawTarget) :
    ET m (coreInsertion (AT m) a) = coreInsertion (BT m) (LT a) :=
  P053.E29CompletionCoreEquivalence.equiv_core (AT m) (BT m) LT
    (fun a => target_inner x d n hn S hS hAb anchor G D26 delta mu m a a) a

local notation "ASDown[" lo "," hi "," hle "]" => P053E29Cap.auxiliaryOrderMap
  x d S hS hAb anchor D26 hn G .outgoingCylinder 1 lo hi hle
local notation "ATDown[" lo "," hi "," hle "]" => P053E29Cap.actualGenuineOrderMap
  x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw lo hi hle
local notation "BSDown[" lo "," hi "," hle "]" => globalOrderMap (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant (C).measure ((C).ordered 1) lo hi hle
local notation "BTDown[" lo "," hi "," hle "]" => globalTargetOrderMap (C).atlasLaws (C).connection (C).metric
  (C).reference_smooth (C).lc_smooth (C).actual_first_covariant (C).measure
  ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge lo hi hle

/-- The original full-order inclusion commutes on the entire completion. -/
theorem sourceCompletion_order (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (AS hi)) :
    BSDown[lo, hi, hle] (ES hi u) = ES lo (ASDown[lo, hi, hle] u) := by
  have hCore (a : Raw 1) :
      (BSDown[lo, hi, hle]) (ES hi (coreInsertion (AS hi) a)) =
        ES lo ((ASDown[lo, hi, hle]) (coreInsertion (AS hi) a)) := by
    have hHi := sourceCompletion_core x d n hn S hS hAb anchor G D26 delta mu hi a
    have hLo := sourceCompletion_core x d n hn S hS hAb anchor G D26 delta mu lo a
    have hPhysical := I13OriginalGlobalPairing.globalOrderMap_core
      (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
      (C).actual_first_covariant (C).measure ((C).ordered 1) lo hi hle (LS a)
    have hRaw := P053E29Cap.auxiliaryOrderMap_core
      x d S hS hAb anchor D26 hn G .outgoingCylinder 1 lo hi hle a
    exact (congrArg (fun v : completedCore (BS hi) => (BSDown[lo, hi, hle]) v) hHi).trans
      (hPhysical.trans
        ((congrArg (fun v : completedCore (AS lo) => ES lo v) hRaw).trans hLo).symm)
  have h : (fun v : completedCore (AS hi) => (BSDown[lo, hi, hle]) (ES hi v)) =
      (fun v => ES lo ((ASDown[lo, hi, hle]) v)) :=
    (coreInsertion_denseRange (AS hi)).equalizer
      ((BSDown[lo, hi, hle]).continuous.comp (ES hi).continuous)
      ((ES lo).continuous.comp (ASDown[lo, hi, hle]).continuous)
      (funext hCore)
  exact congrFun h u

theorem targetCompletion_order (lo hi : ℕ) (hle : lo ≤ hi) (u : completedCore (AT hi)) :
    BTDown[lo, hi, hle] (ET hi u) = ET lo (ATDown[lo, hi, hle] u) := by
  have hCore (a : RawTarget) :
      (BTDown[lo, hi, hle]) (ET hi (coreInsertion (AT hi) a)) =
        ET lo ((ATDown[lo, hi, hle]) (coreInsertion (AT hi) a)) := by
    have hHi := targetCompletion_core x d n hn S hS hAb anchor G D26 delta mu hi a
    have hLo := targetCompletion_core x d n hn S hS hAb anchor G D26 delta mu lo a
    have hPhysical := I13OriginalGlobalPairing.globalTargetOrderMap_core
      (C).atlasLaws (C).connection (C).metric (C).reference_smooth (C).lc_smooth
      (C).actual_first_covariant (C).measure ((C).ordered 0) (C).alternating2 ((C).ordered 2) (C).hodge lo hi hle (LT a)
    have hRaw := P053E29Cap.actualGenuineOrderMap_core
      x d S hS hAb anchor D26 hn G .outgoingCylinder Hraw lo hi hle a
    exact (congrArg (fun v : completedCore (BT hi) => (BTDown[lo, hi, hle]) v) hHi).trans
      (hPhysical.trans
        ((congrArg (fun v : completedCore (AT lo) => ET lo v) hRaw).trans hLo).symm)
  have h : (fun v : completedCore (AT hi) => (BTDown[lo, hi, hle]) (ET hi v)) =
      (fun v => ET lo ((ATDown[lo, hi, hle]) v)) :=
    (coreInsertion_denseRange (AT hi)).equalizer
      ((BTDown[lo, hi, hle]).continuous.comp (ET hi).continuous)
      ((ET lo).continuous.comp (ATDown[lo, hi, hle]).continuous)
      (funext hCore)
  exact congrFun h u

#print axioms source_inner
#print axioms target_inner
#print axioms sourceCompletion
#print axioms targetCompletion
#print axioms sourceCompletion_core
#print axioms targetCompletion_core
#print axioms sourceCompletion_order
#print axioms targetCompletion_order
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalCylinderCompletion

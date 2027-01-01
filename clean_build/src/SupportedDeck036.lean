import FourierForm036
import NativeIterate036
import MP05985OrderedThresholdHomotopy
import MP05986ActualNumberedClockV3
import SC36SourceInertia
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC28
import MakeScalar036
import ThreeTest036
import P040MP07SignedPairing
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open DG01 DG01.RationalCap CurrentCoefficients SC01 SC36P035
attribute [local implicit_reducible] SC01.OmegaC
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "Vr" => (fun k : ℕ => (Erel x d n₀ h₀ k : Type))
local notation "Vc" => (fun k : ℕ => (OmegaC x d n₀ h₀ k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := relativeGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vr k) := relativeMods x d n₀ h₀
local instance : ∀ k, AddCommGroup (Vc k) := compactGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vc k) := compactModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (HRel x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (HRel x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (Hc x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Hc x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance


open Manifold Filter
open scoped ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open SourceActualCapInteriorModel SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
local notation "Zr" => SC08.zeroExtendRelative x d n₀ h₀
local notation "Er" => SC08.supportedRestrictionEquiv x d n₀ h₀
local notation "Pr" => SC22Deck.positiveRelativePullback x d n₀ h₀
local notation "Pf" => SC22Deck.positiveFilledPullback x d n₀ h₀
local notation "Σ₀" => capFilledPositiveDeck x d n₀
theorem pull_inside (k : ℕ) (a : ↥(OmegaF x d n₀ h₀ k))
    (ha : SC08.supportedInside x d n₀ h₀ k a) :
    SC08.supportedInside x d n₀ h₀ k (Pf k a) := by
  letI := capFilledChartedSpace x d n₀ h₀
  letI := capFilledIsManifold x d n₀ h₀
  let E := capFilledPositiveDeckHomeomorph x d n₀ h₀
  obtain ⟨A,hA,hI,h0⟩ := ha
  refine ⟨E.symm '' A, hA.image E.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    apply (capFilledPositiveDeck_mem_interior_iff x d n₀ h₀ _).mp
    change E (E.symm z) ∈ capInteriorOpen x d n₀ h₀
    rw [E.apply_symm_apply]
    exact hI hz
  intro z hz
  have he : E z ∉ A := fun hm => hz ⟨E z, hm, E.symm_apply_apply z⟩
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val (Σ₀ z) ((mfderiv (𝓡∂4) (𝓡∂4) (Σ₀) z) ∘ v) = 0
  rw [h0 (Σ₀ z) he]
  rfl

theorem periodic_filled (k : ℕ) :
    (Pf k) ^ n₀ = 1 := by
  letI := capFilledChartedSpace x d n₀ h₀
  letI := capFilledIsManifold x d n₀ h₀
  exact Knot036Recovered.period (𝓡∂4) (capFilledPositiveDeck_smooth x d n₀ h₀)
    n₀ (funext (SourceCapFilledDeckPeriod.capFilledPositiveDeck_iterate_period x d n₀)) k

theorem extend_injective (k : ℕ) : Function.Injective (Zr k) := by
  intro a b h
  apply (Er k).symm.injective
  have h1 := congrArg Subtype.val h
  exact Subtype.ext h1

def compactPull (k : ℕ) : Vc k →ₗ[ℂ] Vc k := by
  let e := Er k
  let B := SC08.filledCompact x d n₀ h₀ k
  let R := ((Pf k).comp B.subtype).codRestrict B
    (fun a => pull_inside x d p k a.val a.property)
  exact e.toLinearMap.comp (R.comp e.symm.toLinearMap)

theorem extend_pull (k : ℕ) (a : Vc k) :
    Zr k (compactPull x d p k a) = Pr k (Zr k a) := by
  apply Subtype.ext
  let e := Er k
  let b := (e.symm a)
  let c : ↥(SC08.filledCompact x d n₀ h₀ k) :=
    ⟨(Pf k) b.val,pull_inside x d p k b.val b.property⟩
  change (e.symm (e c)).val = c.val
  rw [e.symm_apply_apply]

theorem pull_d (k : ℕ) (a : Vc k) :
    dCompact x d n₀ h₀ k (compactPull x d p k a) =
      compactPull x d p (k+1) (dCompact x d n₀ h₀ k a) := by
  have hc (b : Vc k) : dRel x d n₀ h₀ k (Zr k b) = Zr (k+1) (dCompact x d n₀ h₀ k b) :=
    DFunLike.congr_fun (SC08.zeroExtendRelative_chain x d n₀ h₀ k) b
  apply extend_injective x d p (k+1)
  rw [← hc,extend_pull,extend_pull,SC22Deck.positiveRelativePullback_d,hc]

theorem pull_period (k : ℕ) (a : Vc k) : (compactPull x d p k ^ n₀) a = a := by
  have h (j : ℕ) : (Zr k ((compactPull x d p k ^ j) a)).val =
      (Pf k ^ j) (Zr k a).val := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      change (Zr k (compactPull x d p k ((compactPull x d p k ^ j) a))).val =
        Pf k ((Pf k ^ j) (Zr k a).val)
      rw [extend_pull, ← ih]
      rfl
  apply extend_injective x d p k
  apply Subtype.ext
  rw [h,periodic_filled]
  rfl

#print axioms pull_inside
#print axioms periodic_filled
#print axioms extend_injective
#print axioms compactPull
#print axioms extend_pull
#print axioms pull_d
#print axioms pull_period
end Knot036.Membrane
end

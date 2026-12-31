import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedConnectedness
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Batteries.Tactic.OpenPrivate

/-! M481 SOURCE ONLY. ONE arbitrary supplied P, with its literal RF/RS/K/Sigma.
The retained-connectedness supplier uses continuous retractions of the SAME
original connected surfaces. No genus-zero, connected-cap provider, new packet,
new topology, W, H2 or path-connected-Sigma premise is added here.
This file has not been elaborated, imported or executed. -/
noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSigmaConnected
open Set Function _root_.Topology
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
open KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedConnectedness
open KnotHolonomy.Unknotting.SphereChart (E4)

open private actual_clock_cut_coordinates from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover

private theorem actual_same_packet_sigma_connected
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) : ConnectedSpace P.Sigma := by
  classical
  obtain ⟨haF,haFeps,haS,haSeps,_⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  letI : ConnectedSpace ↥P.RF :=
    original_surface_retained_connected P.SF P.aF haF haFeps
  letI : ConnectedSpace ↥P.RS :=
    original_surface_retained_connected w.surface P.aS haS haSeps
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨_hBoundary,_hBasis,_hBasisSmooth,
    _hJSmooth,hJF,hJS,_hJzero,_hJder,
    _hUopen,_hUaxis,_hJinj,_hDelta,_hDeltaF,_hDeltaS,
    _hTcompact,_hTU,_hTembed,_hAopen,_hAaxis,_hAT,_hAembed,
    _hVopen,_hVaxis,_hVA,_hVder,
    _hVgopen,_hVgaxis,_hVgV,_hCaptureF,_hCaptureS,_hVgder,
    _hKappa,_hKappaF,_hKappaS,_hTau,_hTauDelta,_hTauF,_hTauS,_hTauKappa,
    _hcSmooth,_hcInj,_hcBounds,_hcSum,hcFirst,hcSecond,_hcDer,_hcFirstIff,_hcSecondIff,
    _hcFirstDer,_hcSecondDer,hcFval,hcSval,_hGraph,
    _hHball,_hHstrict,_hHbefore,_hHafter,_hHSmooth,_hHinj,_hHimmersion,
    _hAcompact,_hFSmooth,_hFembed,_hFimmersion,
    _hKcompact,_hSigmaCompact,hiSigma,hjF,hjS,hjA,hjFvalue,hjSvalue,hjAvalue,_hBall⟩
  have hiRF : Continuous (fun x : ↥P.RF => P.iF x.val) := by
    have hh : Continuous (fun x : ↥P.RF => P.iSigma (P.jF (ULift.up x))) :=
      hiSigma.continuous.comp (hjF.continuous.comp continuous_uliftUp)
    have heq : (fun x : ↥P.RF => P.iSigma (P.jF (ULift.up x))) =
        (fun x : ↥P.RF => P.iF x.val) := funext (fun x => hjFvalue (ULift.up x))
    exact heq ▸ hh
  have hiRS : Continuous (fun x : ↥P.RS => P.iS x.val) := by
    have hh : Continuous (fun x : ↥P.RS => P.iSigma (P.jS x)) :=
      hiSigma.continuous.comp hjS.continuous
    have heq : (fun x : ↥P.RS => P.iSigma (P.jS x)) =
        (fun x : ↥P.RS => P.iS x.val) := funext hjSvalue
    exact heq ▸ hh
  have hAnnCont : Continuous P.F := by
    have hh : Continuous (fun x : P.A => P.iSigma (P.jA (ULift.up x))) :=
      hiSigma.continuous.comp (hjA.continuous.comp continuous_uliftUp)
    have heq : (fun x : P.A => P.iSigma (P.jA (ULift.up x))) = P.F :=
      funext (fun x => hjAvalue (ULift.up x))
    exact heq ▸ hh
  have hCapF : IsConnected (P.iF '' P.RF) := by
    have hrange : range (fun x : ↥P.RF => P.iF x.val) = P.iF '' P.RF := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [← hrange]
    exact isConnected_range hiRF
  have hCapS : IsConnected (P.iS '' P.RS) := by
    have hrange : range (fun x : ↥P.RS => P.iS x.val) = P.iS '' P.RS := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [← hrange]
    exact isConnected_range hiRS
  letI : ConnectedSpace ↥(Icc (-1 : ℝ) 1) :=
    Subtype.connectedSpace ((convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1).isConnected
      ⟨0,by norm_num⟩)
  letI : ConnectedSpace P.A := by
    change ConnectedSpace (Circle × ↥(Icc (-1 : ℝ) 1))
    infer_instance
  have hAnn : IsConnected (range P.F) := isConnected_range hAnnCont
  have hcutF := actual_clock_cut_coordinates P.SF
    (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞))
    P.qF (fun _ => rfl) (P.cF 1)
  have hcutS := actual_clock_cut_coordinates w.surface P.e
    P.qS (fun _ => rfl) (P.cS (-1))
  have hSone : P.cS 1 = P.zeroS := by
    apply Subtype.ext
    change (P.cS 1).val = 0
    rw [hcSval 1,hcSecond 1 le_rfl]
  have hFminus : P.cF (-1) = P.zeroF := by
    apply Subtype.ext
    change (P.cF (-1)).val = 0
    rw [hcFval (-1),hcFirst (-1) le_rfl]
  let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  let minus : ↥(Icc (-1 : ℝ) 1) := ⟨-1,le_rfl,by norm_num⟩
  have hendF : P.F (1,plus) = P.iF (curve P.fF P.bcF (P.qF 1,P.aF)) := by
    change P.J (1,(0,(P.cF 1,P.cS 1))) = P.CF 1 (P.cF 1).val
    rw [hSone]
    exact hJF 1 (P.cF 1)
  have hendS : P.F (1,minus) = P.iS (curve P.fS P.bcS (P.qS 1,P.aS)) := by
    change P.J (1,(0,(P.cF (-1),P.cS (-1)))) = P.CS 1 (P.cS (-1)).val
    rw [hFminus]
    exact hJS 1 (P.cS (-1))
  have hmeetF : ((P.iF '' P.RF) ∩ range P.F).Nonempty := by
    refine ⟨P.F (1,plus),?_,⟨(1,plus),rfl⟩⟩
    exact ⟨curve P.fF P.bcF (P.qF 1,P.aF),(hcutF.1 1).le,hendF.symm⟩
  have hfirst : IsConnected ((P.iF '' P.RF) ∪ range P.F) :=
    IsConnected.union hmeetF hCapF hAnn
  have hmeetS : (((P.iF '' P.RF) ∪ range P.F) ∩ (P.iS '' P.RS)).Nonempty := by
    refine ⟨P.F (1,minus),Or.inr ⟨(1,minus),rfl⟩,?_⟩
    exact ⟨curve P.fS P.bcS (P.qS 1,P.aS),(hcutS.1 1).le,hendS.symm⟩
  have hK : IsConnected P.K := by
    change IsConnected (((P.iF '' P.RF) ∪ range P.F) ∪ (P.iS '' P.RS))
    exact IsConnected.union hmeetS hfirst hCapS
  letI : ConnectedSpace ↥P.K := Subtype.connectedSpace hK
  have hup : Surjective (ULift.up : ↥P.K → P.Sigma) := by
    intro x
    exact ⟨x.down,by cases x; rfl⟩
  exact hup.connectedSpace continuous_uliftUp

theorem ball_safe_packet_actual_sigma_connected :
    ∀ (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w),
      ConnectedSpace P.Sigma := by
  intro m hm h2 w P
  exact actual_same_packet_sigma_connected m hm h2 w P

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSigmaConnected

import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304ActualRetainedBoundaryCycle
import Batteries.Tactic.OpenPrivate

/-! Literal retained-cap loop fillings on ONE supplied bounded packet.
The collar homotopy is consumed from ActualRetainedBoundaryCycle. The
actual chain extraction is reused from its original defining module;
no homology model or opaque chain-filling premise is substituted. -/

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeRetainedBoundaryFill
open CategoryTheory Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304ActualRetainedBoundaryCycle

open private loop_zero_has_actual_chain from
  KnotHolonomy.ProofExecution20261021.Task0304ActualBoundaryCycle

private theorem packet_actual_endpoints
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    (∀ z : Circle, P.F (z,⟨1,by norm_num,le_rfl⟩) =
      P.iF (SurfaceOuterCollar.curve P.fF P.bcF (P.qF z,P.aF))) ∧
    (∀ z : Circle, P.F (z,⟨-1,le_rfl,by norm_num⟩) =
      P.iS (SurfaceOuterCollar.curve P.fS P.bcS (P.qS z,P.aS))) := by
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hRest⟩
  constructor
  · intro z
    let zeroS : P.IS := ⟨0,le_rfl,(SurfaceOuterCollar.collarWidth_spec P.fS P.bcS).1.le⟩
    have hsval : (P.cS 1).val = 0 := (hcSval 1).trans (hcSecond 1 le_rfl)
    have hs : P.cS 1 = zeroS := Subtype.ext hsval
    change P.J (z,(0,(P.cF 1,P.cS 1))) = P.CF z (P.cF 1).val
    rw [hs]
    exact hJF z (P.cF 1)
  · intro z
    let zeroF : P.IF := ⟨0,le_rfl,(SurfaceOuterCollar.collarWidth_spec P.fF P.bcF).1.le⟩
    have hfval : (P.cF (-1)).val = 0 := (hcFval (-1)).trans (hcFirst (-1) le_rfl)
    have hf : P.cF (-1) = zeroF := Subtype.ext hfval
    change P.J (z,(0,(P.cF (-1),P.cS (-1)))) = P.CS z (P.cS (-1)).val
    rw [hf]
    exact hJS z (P.cS (-1))

/-- The exact retained cap clocks are SAME annulus endpoints. Their actual loops
fill inside the SAME caps, with only the original local zero-genus premise on S. -/
theorem ball_safe_packet_retained_loops_have_actual_two_chains
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ betaF : C(Circle, ↥P.RF), ∃ betaS : C(Circle, ↥P.RS),
      (∀ z : Circle, (betaF z).val =
        SurfaceOuterCollar.curve P.fF P.bcF (P.qF z, P.aF)) ∧
      (∀ z : Circle, (betaS z).val =
        SurfaceOuterCollar.curve P.fS P.bcS (P.qS z, P.aS)) ∧
      (∀ z : Circle, P.F (z,⟨1,by norm_num,le_rfl⟩) = P.iF (betaF z).val) ∧
      (∀ z : Circle, P.F (z,⟨-1,le_rfl,by norm_num⟩) = P.iS (betaS z).val) ∧
      (∀ (z : Circle) (gamma : Path z z),
        ∃ c : (chainComplexQ ↥P.RF).X 2,
          ((chainComplexQ ↥P.RF).d 2 1).hom c =
            (pathChain (gamma.map betaF.continuous)).hom (ULift.up (1 : ℚ))) ∧
      (HasClassicalGenus w.surface.core 0 →
        ∀ (x : ↥P.RS) (gamma : Path x x),
          ∃ c : (chainComplexQ ↥P.RS).X 2,
            ((chainComplexQ ↥P.RS).d 2 1).hom c =
              (pathChain gamma).hom (ULift.up (1 : ℚ))) := by
  classical
  obtain ⟨haF,haFeps,haS,haSeps,jFcont,hjF,EF,hEF,hTF,hRSzero⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  let betaF : C(Circle, ↥P.RF) := retainedCutClock P.SF P.aF haF haFeps
  let econt : C(Circle,Circle) := ⟨P.e,P.e.contMDiff.continuous⟩
  let betaS : C(Circle, ↥P.RS) :=
    (retainedCutClock w.surface P.aS haS haSeps).comp econt
  have hFvalue (z : Circle) : (betaF z).val =
      SurfaceOuterCollar.curve P.fF P.bcF (P.qF z, P.aF) :=
    retainedCutClock_apply_val P.SF P.aF haF haFeps z
  have hSvalue (z : Circle) : (betaS z).val =
      SurfaceOuterCollar.curve P.fS P.bcS (P.qS z, P.aS) :=
    retainedCutClock_apply_val w.surface P.aS haS haSeps (P.e z)
  have hFzero : (H1Functor.{0}.map (TopCat.ofHom betaF)).hom = 0 :=
    physical_retained_cutclock_h1_zero m hm P.aF haF haFeps
  obtain ⟨hFend,hSend⟩ := packet_actual_endpoints m hm h2 w P
  refine ⟨betaF,betaS,hFvalue,hSvalue,?_,?_,?_,?_⟩
  · intro z
    rw [hFvalue z]
    exact hFend z
  · intro z
    rw [hSvalue z]
    exact hSend z
  · intro z gamma
    apply loop_zero_has_actual_chain ↥P.RF (gamma.map betaF.continuous)
    rw [← loopClass_map betaF gamma, hFzero]
    rfl
  · intro gr0 x gamma
    apply loop_zero_has_actual_chain ↥P.RS gamma
    exact (hRSzero gr0).elim _ _

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeRetainedBoundaryFill

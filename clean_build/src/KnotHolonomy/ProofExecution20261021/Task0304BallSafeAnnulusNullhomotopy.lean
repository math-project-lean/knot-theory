import KnotHolonomy.ProofExecution20261021.Task0304BallSafeRetainedBoundaryFill
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapNullhomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! Actual annulus positive-endpoint clock nullhomotopy on ONE supplied packet.
The literal annulus r=1-2t homotopy joins its endpoints. The SAME slice cap
contracts by the original genus-zero premise. The free map homotopy is
turned into based loop homotopies using the actual square and path inverses.
No implication from zero homology to zero fundamental group is used. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeAnnulusNullhomotopy
open Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304BallSafeRetainedBoundaryFill Task0304BallSafeCapNullhomotopy

private theorem actual_packet_embeddings
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    _root_.Topology.IsEmbedding P.iSigma ∧
      _root_.Topology.IsEmbedding P.jS ∧ _root_.Topology.IsEmbedding P.jA := by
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
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hHafter,hHSmooth,hHinj,hHimmersion,
    hAcompact,hFSmooth,hFembed,hFimmersion,
    hKcompact,hSigmaCompact,hiSigma,hjF,hjS,hjA,hjFvalue,hjSvalue,hjAvalue,hBall⟩
  exact ⟨hiSigma,hjS,hjA⟩

/-- The literal positive endpoint clock of the given actual annulus. -/
private def annulusPlusClock
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) : C(Circle, P.Sigma) := by
  let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  have hjA := (actual_packet_embeddings m hm h2 w P).2.2
  exact ⟨(fun z => P.jA (ULift.up (z,plus))),
    hjA.continuous.comp (continuous_uliftUp.comp
      (continuous_id.prodMk continuous_const))⟩

private theorem mapped_loop_null_of_homotopy_const
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (c : Y) (H : f.Homotopy (ContinuousMap.const X c))
    (z : X) (gamma : Path z z) :
    (gamma.map f.continuous).Homotopic (Path.refl (f z)) := by
  let q := gamma.map f.continuous
  let p : Path (f z) c := H.evalAt z
  have hc : gamma.map (ContinuousMap.const X c).continuous = Path.refl c := by
    ext t
    rfl
  have hm : (q.trans p).Homotopic
      (p.trans (gamma.map (ContinuousMap.const X c).continuous)) :=
    Path.Homotopic.map_trans_evalAt H gamma
  rw [hc] at hm
  have hnull : (q.trans p).Homotopic p :=
    hm.trans (Path.Homotopic.trans_refl p)
  have hleft : q.Homotopic ((q.trans p).trans p.symm) :=
    (((Path.Homotopic.trans_refl q).symm.trans
      ((Path.Homotopic.refl q).hcomp
        (Path.Homotopic.trans_symm p).symm))).trans
      (Path.Homotopic.trans_assoc q p p.symm).symm
  exact hleft.trans
    ((hnull.hcomp (Path.Homotopic.refl p.symm)).trans
      (Path.Homotopic.trans_symm p))

/-- Genus zero of the original slice surface contracts the actual positive
annulus clock and every one of its actual mapped based loops in SAME Sigma. -/
theorem ball_safe_annulus_positive_clock_loops_nullhomotopic
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0) :
    ∃ gplus : C(Circle,P.Sigma),
      (∀ z : Circle, gplus z = P.jA (ULift.up (z,⟨1,by norm_num,le_rfl⟩))) ∧
      gplus.Nullhomotopic ∧
      ∀ (z : Circle) (gamma : Path z z),
        (gamma.map gplus.continuous).Homotopic (Path.refl (gplus z)) := by
  classical
  obtain ⟨hiSigma,hjS,hjA⟩ := actual_packet_embeddings m hm h2 w P
  let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  let minus : ↥(Icc (-1 : ℝ) 1) := ⟨-1,le_rfl,by norm_num⟩
  let minusClock : C(Circle,P.Sigma) :=
    ⟨(fun z => P.jA (ULift.up (z,minus))),
      hjA.continuous.comp (continuous_uliftUp.comp
        (continuous_id.prodMk continuous_const))⟩
  let r : unitInterval → ↥(Icc (-1 : ℝ) 1) := fun t =>
    ⟨1-2*t.val, by constructor <;> nlinarith [t.property.1,t.property.2]⟩
  have hr : Continuous r :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk
      (fun t => (r t).property)
  have hAnnulus : (annulusPlusClock P).Homotopic minusClock := by
    refine ⟨{
      toFun := fun q => P.jA (ULift.up (q.2,r q.1))
      continuous_toFun := hjA.continuous.comp (continuous_uliftUp.comp
        (continuous_snd.prodMk (hr.comp continuous_fst)))
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      change P.jA (ULift.up (z,r 0)) = P.jA (ULift.up (z,plus))
      apply congrArg P.jA
      apply congrArg ULift.up
      apply congrArg (fun a : ↥(Icc (-1 : ℝ) 1) => (z,a))
      apply Subtype.ext
      norm_num [r,plus]
    · intro z
      change P.jA (ULift.up (z,r 1)) = P.jA (ULift.up (z,minus))
      apply congrArg P.jA
      apply congrArg ULift.up
      apply congrArg (fun a : ↥(Icc (-1 : ℝ) 1) => (z,a))
      apply Subtype.ext
      norm_num [r,minus]
  obtain ⟨betaF,betaS,hFvalue,hSvalue,hFend,hSend,hFfill,hSfill⟩ :=
    ball_safe_packet_retained_loops_have_actual_two_chains m hm h2 w P
  let jSc : C(↥P.RS,P.Sigma) := ⟨P.jS,hjS.continuous⟩
  have hMinus : minusClock = jSc.comp betaS := by
    apply ContinuousMap.ext
    intro z
    apply hiSigma.injective
    change P.F (z,minus) = P.iS (betaS z).val
    exact hSend z
  let : ContractibleSpace ↥P.RS :=
    (ball_safe_slice_cap_loops_nullhomotopic m hm h2 w P gr0).1
  have hBetaNull : betaS.Nullhomotopic :=
    (id_nullhomotopic ↥P.RS).comp_left betaS
  have hMinusNull : minusClock.Nullhomotopic := by
    rw [hMinus]
    exact hBetaNull.comp_right jSc
  obtain ⟨c,hc⟩ := hMinusNull
  have hPlusNull : (annulusPlusClock P).Nullhomotopic :=
    ⟨c,hAnnulus.trans hc⟩
  refine ⟨annulusPlusClock P,(fun _ => rfl),hPlusNull,?_⟩
  intro z gamma
  obtain ⟨d,⟨H⟩⟩ := hPlusNull
  exact mapped_loop_null_of_homotopy_const (annulusPlusClock P) d H z gamma

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeAnnulusNullhomotopy

import KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import KnotHolonomy.Geometry.SurfaceClassificationGenus

/-! Actual retained H1 maps on ONE supplied BallSafeChosenPacket.
No packet is selected again. The original-F equivalence is fixed by the
literal retained inclusion, after the original ULift comparison. The actual
jF map then defines the commuting TF square. This module does not claim
surjectivity to Sigma, an ordinary atlas, or any W/filling construction. -/

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
open Set Function _root_.Topology
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceHomology SurfaceClassificationGenus
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304OriginalSurfaceRetainedHomotopyEquivalence

private theorem packet_cut_and_inclusion
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    0 < P.aF ∧ P.aF < P.epsF ∧ 0 < P.aS ∧ P.aS < P.epsS ∧
      _root_.Topology.IsEmbedding P.jF := by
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
  have haF : 0 < P.aF := by
    change 0 < (P.cF 1).val
    rw [hcFval 1]
    have hh := hcSum 1
    have hs := hcSecond 1 le_rfl
    rw [hs, add_zero] at hh
    exact hh
  have haS : 0 < P.aS := by
    change 0 < (P.cS (-1)).val
    rw [hcSval (-1)]
    have hh := hcSum (-1)
    have hf := hcFirst (-1) le_rfl
    rw [hf, zero_add] at hh
    exact hh
  have haFtau : P.aF < P.tau := by
    change (P.cF 1).val < P.tau
    rw [hcFval 1]
    exact (hcBounds 1).2.1
  have haStau : P.aS < P.tau := by
    change (P.cS (-1)).val < P.tau
    rw [hcSval (-1)]
    exact (hcBounds (-1)).2.2.2
  exact ⟨haF,haFtau.trans hTauF,haS,haStau.trans hTauS,hjF⟩

/-- The actual retained inclusion square for any ONE original bounded packet.
The local genus-zero assumption is used only for the actual retained S-H1 zero. -/
theorem ball_safe_packet_actual_retained_h1
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    0 < P.aF ∧ P.aF < P.epsF ∧ 0 < P.aS ∧ P.aS < P.epsS ∧
    ∃ jFcont : C(ULift.{u} ↥P.RF, P.Sigma),
      (∀ p : ULift.{u} ↥P.RF, jFcont p = P.jF p) ∧
      let i0 : C(↥P.RF, P.SF.core.carrier) :=
        ⟨Subtype.val, continuous_subtype_val⟩
      ∃ EF : H1Q.{u} (ULift.{u} ↥P.RF) ≃ₗ[ℚ] H1Q.{0} P.SF.core.carrier,
        EF.toLinearMap =
          (H1Functor.{0}.map (TopCat.ofHom i0)).hom.comp
            (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥P.RF).toLinearMap ∧
        let TF : H1Q.{0} P.SF.core.carrier →ₗ[ℚ] H1Q.{u} P.Sigma :=
          (H1Functor.{u}.map (TopCat.ofHom jFcont)).hom.comp EF.symm.toLinearMap
        (∀ c : H1Q.{u} (ULift.{u} ↥P.RF),
          TF (EF c) = (H1Functor.{u}.map (TopCat.ofHom jFcont)).hom c) ∧
        (HasClassicalGenus w.surface.core 0 → Subsingleton (H1Q.{u} ↥P.RS)) := by
  classical
  obtain ⟨haF,haFeps,haS,haSeps,hjF⟩ := packet_cut_and_inclusion m hm h2 w P
  let jFcont : C(ULift.{u} ↥P.RF, P.Sigma) := ⟨P.jF,hjF.continuous⟩
  refine ⟨haF,haFeps,haS,haSeps,jFcont,(fun p => rfl),?_⟩
  intro i0
  obtain ⟨rF,HF,hFixF,hLeftF,eF,heFr,heFi,LF,hLF,hDimF,hGenusF⟩ :=
    original_surface_retained_homotopy_equivalence P.SF P.aF haF haFeps
  have hLFmap : LF.symm.toLinearMap =
      (H1Functor.{0}.map (TopCat.ofHom i0)).hom := by
    rw [hLF]
    change (H1Functor.{0}.map (TopCat.ofHom eF.invFun)).hom = _
    rw [heFi]
    rfl
  let EF : H1Q.{u} (ULift.{u} ↥P.RF) ≃ₗ[ℚ] H1Q.{0} P.SF.core.carrier :=
    (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥P.RF).trans LF.symm
  have hEFmap : EF.toLinearMap =
      (H1Functor.{0}.map (TopCat.ofHom i0)).hom.comp
        (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥P.RF).toLinearMap := by
    change LF.symm.toLinearMap.comp
      (SurfaceGenusUniverse.h1ULiftLinearEquiv ↥P.RF).toLinearMap = _
    rw [hLFmap]
    rfl
  refine ⟨EF,hEFmap,?_⟩
  intro TF
  refine ⟨?_,?_⟩
  · intro c
    change (H1Functor.{u}.map (TopCat.ofHom jFcont)).hom (EF.symm (EF c)) = _
    rw [EF.symm_apply_apply]
  · intro gr0
    obtain ⟨rS,HS,hFixS,hLeftS,eS,heSr,heSi,LS,hLS,hDimS,hGenusS⟩ :=
      original_surface_retained_homotopy_equivalence w.surface P.aS haS haSeps
    rcases gr0 with ⟨e0⟩
    let ZS : H1Q.{u} ↥P.RS ≃ₗ[ℚ] (Fin 0 → ℚ) :=
      LS.symm.trans (actualCoreZeroHandleOneBoundaryH1Coordinates w.surface.core e0)
    exact ⟨fun x y => ZS.injective (Subsingleton.elim (ZS x) (ZS y))⟩

end KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology

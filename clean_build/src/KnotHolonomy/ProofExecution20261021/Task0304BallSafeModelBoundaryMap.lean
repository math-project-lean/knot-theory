import KnotHolonomy.ProofExecution20261021.Task0304PhysicalPuncturedTorus
import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.ProofExecution20261021.Task0304ActualRetainedBoundaryCycle
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeAnnulusNullhomotopy
import KnotHolonomy.ProofExecution20261021.Task0304ModelBoundaryCommutator
import Batteries.Tactic.OpenPrivate

/-! The actual original one-handle model maps to SAME supplied Sigma.
The map is fixed pointwise by the original physical homeomorphism, actual
retained-cut retraction, literal universe lift and actual P.jF inclusion.
The whole original boundary clock factors continuously, with no degree or
orientation assumption. Its actual collar homotopy and the actual annulus
nullhomotopy kill the written h loop and supply based handle commutation. -/

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeModelBoundaryMap
open Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceClassificationHomology
open KnotHolonomy.Topology CircleFundamentalGroup
open LeanEval.Topology.ClassificationOfSurfaces
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304PhysicalPuncturedTorus Task0304OriginalSurfaceRetainedHomotopyEquivalence
open Task0304ActualRetainedBoundaryCycle Task0304BallSafeRetainedBoundaryFill
open Task0304BallSafeAnnulusNullhomotopy Task0304ModelBoundaryCommutator

open private mapped_loop_null_of_homotopy_const from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeAnnulusNullhomotopy

/-- The SAME original model, actual retraction and physical inclusion supply
written-boundary nullhomotopy and actual based handle commutation on SAME Sigma. -/
theorem ball_safe_original_model_boundary_map
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0) :
    ∃ e : P.SF.core.carrier ≃ₜ Quot (OrientableRel 1 1),
      (∀ x : P.SF.core.carrier,
        x ∈ boundaryModel.boundary P.SF.core.carrier ↔
          e x ∈ orientableWrittenBoundary 1 1) ∧
      let iRet : C(↥P.RF,P.SF.core.carrier) := ⟨Subtype.val,continuous_subtype_val⟩
      ∃ r : C(P.SF.core.carrier,↥P.RF),
        r.comp iRet = ContinuousMap.id ↥P.RF ∧
        (iRet.comp r).Homotopic (ContinuousMap.id P.SF.core.carrier) ∧
        ∃ f : C(Quot (OrientableRel 1 1),P.Sigma),
          (∀ x : Quot (OrientableRel 1 1),
            f x = P.jF (ULift.up (r (e.symm x)))) ∧
          ∃ k : C(Circle,Circle),
            (∀ z : Circle, e.symm (orientableBoundaryCircle 1 1 0 z) =
              P.SF.boundary.map (k z)) ∧
            (f.comp (orientableBoundaryCircle 1 1 0)).Nullhomotopic ∧
            Path.Homotopic ((orientableWrittenHLoop 1 1 0).map f.continuous)
              (Path.refl _) ∧
            Path.Homotopic
              (((orientableHandleALoop 1 1 0).map f.continuous).trans
                ((orientableHandleBLoop 1 1 0).map f.continuous))
              (((orientableHandleBLoop 1 1 0).map f.continuous).trans
                ((orientableHandleALoop 1 1 0).map f.continuous)) := by
  classical
  obtain ⟨e,hBoundary⟩ := physical_positive_punctured_torus_homeomorph m hm
  refine ⟨e,hBoundary,?_⟩
  intro iRet
  obtain ⟨haF,haFeps,haS,haSeps,jFcont,hjF,EF,hEF,hTF,hRSzero⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  obtain ⟨r,H,hFixed,hLeft,eF,heFr,heFi,LF,hLF,hDimF,hGenusF⟩ :=
    original_surface_retained_homotopy_equivalence P.SF P.aF haF haFeps
  have hrcomp : r.comp iRet = ContinuousMap.id ↥P.RF := by
    apply ContinuousMap.ext
    intro p
    exact hLeft p
  have hirc : (iRet.comp r).Homotopic (ContinuousMap.id P.SF.core.carrier) :=
    ⟨H.symm⟩
  have hjf : Continuous (fun p : ↥P.RF => P.jF (ULift.up p)) :=
    (jFcont.continuous.comp continuous_uliftUp).congr (fun p => hjF (ULift.up p))
  let jf : C(↥P.RF,P.Sigma) := ⟨(fun p => P.jF (ULift.up p)),hjf⟩
  let einv : C(Quot (OrientableRel 1 1),P.SF.core.carrier) :=
    ⟨e.symm,e.symm.continuous⟩
  let f : C(Quot (OrientableRel 1 1),P.Sigma) :=
    (jf.comp r).comp einv
  have hf (x : Quot (OrientableRel 1 1)) :
      f x = P.jF (ULift.up (r (e.symm x))) := rfl
  let bmodel := orientableBoundaryCircle 1 1 (0 : Fin 1)
  let g : C(Circle,P.SF.core.carrier) := einv.comp bmodel
  have hg (z : Circle) : g z ∈ boundaryModel.boundary P.SF.core.carrier := by
    apply (hBoundary (g z)).mpr
    change e (e.symm (bmodel z)) ∈ orientableWrittenBoundary 1 1
    rw [e.apply_symm_apply]
    exact Set.mem_iUnion.mpr ⟨(0 : Fin 1),⟨z,rfl⟩⟩
  have hgrange (z : Circle) : g z ∈ Set.range P.SF.boundary.map := by
    rw [P.SF.boundary.wholeBoundary]
    exact hg z
  let bhomeo : Circle ≃ₜ Set.range P.SF.boundary.map :=
    P.SF.boundary.map.isEmbedding.toHomeomorph
  let gR : C(Circle,Set.range P.SF.boundary.map) :=
    ⟨(fun z => ⟨g z,hgrange z⟩),g.continuous.subtype_mk hgrange⟩
  let bhomeoinv : C(Set.range P.SF.boundary.map,Circle) :=
    ⟨bhomeo.symm,bhomeo.symm.continuous⟩
  let k : C(Circle,Circle) := bhomeoinv.comp gR
  have hfactor (z : Circle) : e.symm (bmodel z) = P.SF.boundary.map (k z) := by
    have hz := congrArg Subtype.val (bhomeo.apply_symm_apply (gR z))
    change P.SF.boundary.map (bhomeo.symm (gR z)) = g z at hz
    exact hz.symm
  let cutF : C(Circle,↥P.RF) := retainedCutClock P.SF P.aF haF haFeps
  have hRclock := (ContinuousMap.Homotopic.refl r).comp
    (retained_cutclock_original_homotopic P.SF P.aF haF haFeps)
  change (r.comp (originalBoundaryClock P.SF)).Homotopic
    (r.comp (iRet.comp cutF)) at hRclock
  have hRright : r.comp (iRet.comp cutF) = cutF := by
    apply ContinuousMap.ext
    intro z
    exact hLeft (cutF z)
  rw [hRright] at hRclock
  obtain ⟨betaF,betaS,hFvalue,hSvalue,hFend,hSend,hFfill,hSfill⟩ :=
    ball_safe_packet_retained_loops_have_actual_two_chains m hm h2 w P
  obtain ⟨gplus,hgplus,hgplusNull,hgplusLoops⟩ :=
    ball_safe_annulus_positive_clock_loops_nullhomotopic m hm h2 w P gr0
  have hCutBeta : cutF = betaF := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (retainedCutClock_apply_val P.SF P.aF haF haFeps z).trans (hFvalue z).symm
  have hBetaPlus : jf.comp betaF = gplus := by
    apply ContinuousMap.ext
    intro z
    rw [hgplus z]
    apply ULift.ext
    apply Subtype.ext
    change P.iF (betaF z).val = P.F (z,⟨1,by norm_num,le_rfl⟩)
    exact (hFend z).symm
  have hCutPlus : jf.comp cutF = gplus := by
    rw [hCutBeta]
    exact hBetaPlus
  have hFree := ((ContinuousMap.Homotopic.refl jf).comp hRclock).comp
    (ContinuousMap.Homotopic.refl k)
  have hLeftClock : (jf.comp (r.comp (originalBoundaryClock P.SF))).comp k =
      f.comp bmodel := by
    apply ContinuousMap.ext
    intro z
    exact congrArg (fun p : P.SF.core.carrier => jf (r p)) (hfactor z).symm
  have hRightClock : (jf.comp cutF).comp k = gplus.comp k :=
    congrArg (fun q : C(Circle,P.Sigma) => q.comp k) hCutPlus
  rw [hLeftClock,hRightClock] at hFree
  obtain ⟨c,hc⟩ := hgplusNull.comp_left k
  have hModelNull : (f.comp bmodel).Nullhomotopic := ⟨c,hFree.trans hc⟩
  have hLoop : Path.Homotopic
      ((orientableWrittenHLoop 1 1 0).map f.continuous) (Path.refl _) := by
    obtain ⟨d,⟨Hd⟩⟩ := hModelNull
    have hh := mapped_loop_null_of_homotopy_const (f.comp bmodel) d Hd 1 positiveLoop
    simpa only [orientableWrittenHLoop,bmodel,Path.map_map,ContinuousMap.comp_apply] using hh
  refine ⟨r,hrcomp,hirc,f,hf,k,hfactor,hModelNull,hLoop,?_⟩
  exact model_boundary_nullhomotopy_implies_handle_commute P.Sigma f hLoop

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeModelBoundaryMap

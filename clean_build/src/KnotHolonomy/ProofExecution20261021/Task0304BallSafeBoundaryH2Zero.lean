import KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapH2Zero
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeOverlapClockH1
import KnotHolonomy.ProofExecution20261021.Task0304RationalAbsoluteMVBoundary
import KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
import KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
import Batteries.Tactic.OpenPrivate

/-!
The actual SAME-packet H2 inclusion vanishes if ONE supplied actual relative
class has nonzero native rational boundary.  The scalar coordinate is constructed
internally from the actual cap-H2 theorem, fixed native rational MV boundary,
and the literal overlap clock.  No coordinate, dimension, generator, small/full
comparison, or collar provider is an input.  The given xi and its direct
nonzero-boundary premise are explicit CONDITIONAL inputs.

This is a CONDITIONAL supplier.  It does not construct xi or prove that its
boundary is nonzero.  Those geometric obligations, c3 and NoZero remain open.
All homology spaces and rationalCoefficient remain in the original universe u.
-/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryH2Zero

open Set Function
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Geometry.SurfaceClassificationHomology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafeOpenCapRetractions
open Task0304BallSafeCapH2Zero Task0304BallSafeOverlapClockH1
open Task0304RationalAbsoluteMVBoundary Task0304ActualH2BoundaryFilling
open Task0304ActualSingularRelativePair

open private packet_overlap_geometry packet_overlap_range from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOverlapClockH1

/-- No finite-dimensionality assumption: an injected scalar coordinate makes
any one nonzero vector span the whole source, by an explicit scalar ratio. -/
private theorem linear_zero_of_scalar_injection
    {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (Theta : V →ₗ[ℚ] ℚ) (hTheta : Function.Injective Theta)
    (v : V) (hv : v ≠ 0) (F : V →ₗ[ℚ] W) (hFv : F v = 0) :
    F = 0 := by
  have hvTheta : Theta v ≠ 0 :=
    fun h => hv ((Theta.map_eq_zero_iff hTheta).mp h)
  apply LinearMap.ext
  intro x
  change F x = 0
  have hx : x = (Theta x / Theta v) • v := by
    apply hTheta
    rw [Theta.map_smul, smul_eq_mul, div_mul_cancel₀ _ hvTheta]
  rw [hx, F.map_smul, hFv, smul_zero]

/-- Construct the coordinate from the actual original packet and its literal
caps/overlap.  The fixed Q-MV map and actual clock are not supplied as inputs. -/
private theorem packet_actual_h2_scalar_coordinate
    (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0) :
    ∃ Theta : actualH2Functor.obj (TopCat.of P.Sigma) →ₗ[ℚ] ℚ,
      Function.Injective Theta := by
  classical
  let U : Set P.Sigma := (fun x => P.iSigma x ∉ P.iS '' P.RS)
  let V : Set P.Sigma := (fun x => P.iSigma x ∉ P.iF '' P.RF)
  let XI := ↥(U ∩ V)
  have hCaps := ball_safe_open_caps_retractions_and_h1_surjection m hm h2 w P
  have hU : IsOpen U := hCaps.1
  have hV : IsOpen V := hCaps.2.1
  have hcover : U ∪ V = Set.univ := hCaps.2.2.1
  have hH2 := ball_safe_packet_caps_h2_zero e c m hm h2 w P gr0
  letI : Subsingleton (actualH2Functor.obj (TopCat.of ↥U)) := hH2.1
  letI : Subsingleton (actualH2Functor.obj (TopCat.of ↥V)) := hH2.2
  let deltaQ : actualH2Functor.obj (TopCat.of P.Sigma) →ₗ[ℚ] H1Q XI :=
    rationalAbsoluteMVBoundary P.Sigma U V hU hV hcover
  have hdeltaQ : Function.Injective deltaQ :=
    rational_absolute_mayer_vietoris_h2_injective_of_caps_zero
      P.Sigma U V hU hV hcover
  let hFEmb := (packet_overlap_geometry m hm h2 w P).1
  let intoRange : C(XI,↥(range P.F)) :=
    ⟨fun x => ⟨P.iSigma x.val,packet_overlap_range m hm h2 w P x⟩,
      (((packet_overlap_geometry m hm h2 w P).2.1.continuous).comp
        continuous_subtype_val).subtype_mk (packet_overlap_range m hm h2 w P)⟩
  let invA : C(↥(range P.F),P.A) :=
    ⟨hFEmb.toHomeomorph.symm,hFEmb.toHomeomorph.symm.continuous⟩
  let par : C(XI,P.A) := invA.comp intoRange
  let clock : C(XI,ULift.{u} Circle) :=
    ⟨fun x => ULift.up (par x).1,
      continuous_uliftUp.comp (continuous_fst.comp par.continuous)⟩
  let Phi : H1Q XI →ₗ[ℚ] ℚ :=
    circleH1Coordinates.toLinearMap.comp
      ((KnotHolonomy.Geometry.SurfaceGenusUniverse.h1ULiftLinearEquiv.{u} Circle).toLinearMap.comp
        (H1Functor.map (TopCat.ofHom clock)).hom)
  have hPhi := ball_safe_packet_overlap_clock_h1 e c m hm h2 w P
  change Function.Injective Phi at hPhi
  exact ⟨Phi.comp deltaQ, hPhi.comp hdeltaQ⟩

/-- A nonzero native boundary of ONE actual relative class forces the actual
whole-boundary inclusion to kill all SAME-universe rational H2.  Existence and
boundary nonvanishing of that class are separate geometric obligations. -/
theorem ball_safe_nonzero_relative_boundary_forces_h2_inclusion_zero :
    ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (gr0 : HasClassicalGenus w.surface.core 0)
      (W0 : Type u) [TopologicalSpace W0] (A : Set W0) (bC : P.Sigma ≃ₜ ↥A),
      let R := rationalCoefficient.{u}
      let PA := actualSingularPair W0 A
      ∀ (xi : (PA.chainComplex R).homology 3),
        (PA.homologyδ R 3 2).hom xi ≠ 0 →
          actualH2Functor.map (actualSubsetInclusion W0 A) = 0 := by
  classical
  intro e c m hm h2 w P gr0 W0 instW0 A bC R PA xi hNZ
  obtain ⟨Theta,hTheta⟩ := packet_actual_h2_scalar_coordinate e c m hm h2 w P gr0
  let E : actualH2Functor.obj (TopCat.of P.Sigma) ≅
      actualH2Functor.obj (TopCat.of ↥A) :=
    actualH2Functor.mapIso (TopCat.isoOfHomeo bC)
  let ThetaA : actualH2Functor.obj (TopCat.of ↥A) →ₗ[ℚ] ℚ :=
    Theta.comp E.inv.hom
  have hEinv : Function.Injective E.inv.hom :=
    (ModuleCat.mono_iff_injective E.inv).1 inferInstance
  have hThetaA : Function.Injective ThetaA := hTheta.comp hEinv
  let d : actualH2Functor.obj (TopCat.of ↥A) := (PA.homologyδ R 3 2).hom xi
  have hd : d ≠ 0 := hNZ
  let F := actualH2Functor.map (actualSubsetInclusion W0 A)
  have hboundary : PA.homologyδ R 3 2 ≫ F = 0 :=
    PA.homologyδ_comp R 3 2
  have hFd : F.hom d = 0 := by
    have hh := congrArg (fun k => k.hom xi) hboundary
    change F.hom ((PA.homologyδ R 3 2).hom xi) = 0 at hh
    exact hh
  have hFzero : F.hom = 0 :=
    linear_zero_of_scalar_injection ThetaA hThetaA d hd F.hom hFd
  ext x
  exact LinearMap.congr_fun hFzero x

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryH2Zero

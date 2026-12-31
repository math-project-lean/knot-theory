import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED. Future consumer outside M169.

The SAME original packet and SAME single M301 F are retained. On every actual
punctured product ball the difference from the concrete unit-turn normal phase
is given an actual continuous real lift. The target zero periods are derived
from actual integral H1 cyclicity, its positive generator, M301 actual lifted
periods, and the actual native circle deck convention. No desired lift, phase,
zero-period, framing, tubular or W provider is an input of the public theorem.

No native/printer/registration/admission/freeze/adoption is performed here.
This local real log does not give axis extension, smoothness, exact polar or
coherent normal germs, a normal framing, tubular model, regular value, W or Gauss.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.Topology.CircleFundamentalGroup

-- Exact existing private mathematical lemmas, not new assumptions. Their source
-- types/model and immutable file pins are listed in API_PINS.json.
open private liftedCircleBase liftedCircleDown liftedCircleFunctional_loop
  localDirection_physicalCircle loopClassZ_cast from
  KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional

private def patchBase (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) : ULift.{u} (PuncturedPatch c E K a D) :=
  ULift.up ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1)

private def patchTheta (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    C(ULift.{u} (PuncturedPatch c E K a D), AddCircle (1 : ℝ)) :=
  (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
    ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
      (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D).toFun)

private theorem patch_direction_base (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D).toFun
      (patchBase c E K hZero a D) = (ULift.up (1 : Circle) : ULift.{u} Circle) := by
  rw [liftedPuncturedPatch_direction_eq]
  change ULift.up (localDirection c E K hZero
    (puncturedPatchInclusion c E K a D
      ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1))) = ULift.up 1
  have hp : puncturedPatchInclusion c E K a D
      ((puncturedPatchCircleHomotopyEquiv c E K hZero a D).invFun 1) =
      localPhysicalCircle c E K a (productBallLocalCircleData c E K hZero a D) 1 := by
    apply Subtype.ext
    rfl
  rw [hp, localDirection_physicalCircle]

private theorem patch_theta_base (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    patchTheta.{u} c E K hZero a D (patchBase.{u} c E K hZero a D) = 0 := by
  change (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm
    (((liftedPuncturedPatchCircleHomotopyEquiv.{u} c E K hZero a D).toFun
      (patchBase.{u} c E K hZero a D)).down) = 0
  rw [patch_direction_base.{u}]
  apply (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).injective
  rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

private theorem cyclic_functional_eq {M : Type u} [AddCommGroup M] [Module ℤ M]
    (Phi : M ≃ₗ[ℤ] ℤ) (lambda : M →ₗ[ℤ] ℤ) (g : M)
    (hPhi : Phi g = 1) (hlambda : lambda g = 1) : lambda = Phi.toLinearMap := by
  ext z
  have hz : z = (Phi z) • g := by
    apply Phi.injective
    simp [hPhi]
  change lambda z = Phi z
  calc
    lambda z = lambda ((Phi z) • g) := congrArg lambda hz
    _ = (Phi z) • lambda g := by rw [map_zsmul]
    _ = Phi z := by simp [hlambda]

private theorem patch_restriction_eq (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) →ₗ[ℤ] ℤ)
    (hnorm : mu (((H1ZFunctor.{u}).map (TopCat.ofHom
        (globalPuncturedPatchInclusion.{u} c E K a D))).hom
      (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))) = 1) :
    mu.comp (((H1ZFunctor.{u}).map (TopCat.ofHom
      (globalPuncturedPatchInclusion.{u} c E K a D))).hom) =
      restrictedMeridianFunctional c E K hZero a D := by
  exact cyclic_functional_eq (restrictedMeridianLinearEquiv c E K hZero a D)
    (mu.comp (((H1ZFunctor.{u}).map (TopCat.ofHom
      (globalPuncturedPatchInclusion.{u} c E K a D))).hom))
    (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))
    (restrictedMeridianFunctional_positive c E K hZero a D) hnorm

-- Actual native Circle deck convention: a real exponential lift starting at 0
-- ends at 2*pi times circlePi1EquivInt. No integer-period provider is assumed.
private theorem circle_real_lift_integer (gamma : Path (1 : Circle) 1)
    (L : C(I, ℝ)) (hL0 : L 0 = 0)
    (hL : ∀ t, Circle.exp (L t) = gamma t) :
    L 1 = (2 * Real.pi) *
      ((circlePi1EquivInt (FundamentalGroup.fromPath ⟦gamma⟧)).toAdd : ℝ) := by
  let g : FundamentalGroup Circle (1 : Circle) := FundamentalGroup.fromPath ⟦gamma⟧
  let d : (Multiplicative Deck)ᵐᵒᵖ := fundamentalGroupEquivDeckOpp g
  let k : ℤ := (circlePi1EquivInt g).toAdd
  have hdk : intDeckEquiv k = d.unop.toAdd := by
    change intDeckEquiv (intDeckEquiv.symm d.unop.toAdd) = d.unop.toAdd
    exact intDeckEquiv.apply_symm_apply _
  have hvalue : (k : ℝ) * (2 * Real.pi) = ((d.unop.toAdd : Deck) : ℝ) := by
    simpa only [intDeckEquiv_coe, zsmul_eq_mul] using
      congrArg (fun v : Deck => (v : ℝ)) hdk
  have hstart : gamma.toContinuousMap 0 = Circle.exp 0 := by simpa using gamma.source
  have hLift : L = Circle.isCoveringMap_exp.liftPath gamma.toContinuousMap 0 hstart := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' hstart).mpr
    exact ⟨funext hL, hL0⟩
  have hmono : (Circle.isCoveringMap_exp.monodromy g zeroFiber : ℝ) = L 1 := by
    change Circle.isCoveringMap_exp.liftPath gamma.toContinuousMap 0 _ 1 = L 1
    rw [← hLift]
  have hact := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := zeroFiber) (γ := g)
  change ((d.unop.toAdd : Deck) : ℝ) + 0 =
    (Circle.isCoveringMap_exp.monodromy g zeroFiber : ℝ) at hact
  change L 1 = (2 * Real.pi) * (k : ℝ)
  calc
    L 1 = ((d.unop.toAdd : Deck) : ℝ) := by linarith
    _ = (k : ℝ) * (2 * Real.pi) := hvalue.symm
    _ = (2 * Real.pi) * (k : ℝ) := mul_comm _ _

private theorem patch_theta_lift_period (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (gamma : Path (patchBase.{u} c E K hZero a D) (patchBase c E K hZero a D))
    (G : C(I, ℝ)) (hG0 : G 0 = 0)
    (hG : ∀ t, (G t : AddCircle (1 : ℝ)) = patchTheta c E K hZero a D (gamma t)) :
    G 1 - G 0 = (restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) : ℝ) := by
  let d := (liftedPuncturedPatchCircleHomotopyEquiv.{u} c E K hZero a D).toFun
  have hb : d (patchBase c E K hZero a D) = (liftedCircleBase : ULift.{u} Circle) :=
    patch_direction_base c E K hZero a D
  let p : Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase :=
    (gamma.map d.continuous).cast hb.symm hb.symm
  let q : Path (1 : Circle) 1 := p.map (liftedCircleDown : C(ULift.{u} Circle,Circle)).continuous
  have hPhi : restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) =
      (circlePi1EquivInt (FundamentalGroup.fromPath ⟦q⟧)).toAdd := by
    have H : restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) =
        liftedCircleFunctional (loopClassZ p) := by
      rw [restrictedMeridianFunctional_eq]
      change liftedCircleFunctional (((H1ZFunctor.{u}).map (TopCat.ofHom d)).hom
        (loopClassZ gamma)) = liftedCircleFunctional (loopClassZ p)
      rw [loopClassZ_map, ← loopClassZ_cast hb (gamma.map d.continuous)]
    have hmap : FundamentalGroup.mapOfEq
        (liftedCircleDown : C(ULift.{u} Circle,Circle)) rfl
        (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦q⟧ := by
      rw [FundamentalGroup.mapOfEq_apply]
      change ((Path.Homotopic.Quotient.mk p).map
        (liftedCircleDown : C(ULift.{u} Circle,Circle))).cast rfl rfl =
          Path.Homotopic.Quotient.mk q
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      exact (Path.Homotopic.Quotient.mk_map p
        (liftedCircleDown : C(ULift.{u} Circle,Circle))).symm
    exact H.trans ((liftedCircleFunctional_loop p).trans
      (congrArg (fun z : FundamentalGroup Circle (1 : Circle) =>
        (circlePi1EquivInt z).toAdd) hmap))
  let L : C(I, ℝ) := ⟨fun t => (2 * Real.pi) * G t, continuous_const.mul G.continuous⟩
  have hL0 : L 0 = 0 := by
    change (2 * Real.pi) * G 0 = 0
    rw [hG0, mul_zero]
  have hL (t : I) : Circle.exp (L t) = q t := by
    have H := congrArg
      (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) (hG t)
    change (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) (G t) =
      (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero))
        ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm
          (d (gamma t)).down) at H
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one] at H
    exact H
  have H := circle_real_lift_integer q L hL0 hL
  change (2 * Real.pi) * G 1 = (2 * Real.pi) *
    ((circlePi1EquivInt (FundamentalGroup.fromPath ⟦q⟧)).toAdd : ℝ) at H
  rw [hG0, sub_zero]
  exact (mul_left_cancel₀ Real.two_pi_pos.ne' H).trans
    (congrArg (fun n : ℤ => (n : ℝ)) hPhi.symm)

private theorem actual_patch_pathConnected (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    PathConnectedSpace (ULift.{u} (PuncturedPatch c E K a D)) := by
  letI : PathConnectedSpace ↥(Metric.ball a D.ρ) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_ball a D.ρ).isPathConnected ⟨a,Metric.mem_ball_self D.tangent_positive⟩)
  letI : PathConnectedSpace (BoundedRadius D.η) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (𝕜 := ℝ) (0 : ℝ) D.η).isPathConnected ⟨D.η/2,by constructor <;> linarith [D.normal_positive]⟩)
  letI : PathConnectedSpace (PuncturedDisk D.η) :=
    (puncturedDiskPolar D.η).symm.pathConnectedSpace
  letI : PathConnectedSpace (PuncturedPatch c E K a D) :=
    (puncturedPatchHomeomorph c E K hZero a D).symm.pathConnectedSpace
  exact (Homeomorph.ulift (X := PuncturedPatch c E K a D)).symm.pathConnectedSpace

private theorem actual_patch_locallyPathConnected (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hK : IsClosed K)
    (a : Plane) (D : ProductBallData c E a) :
    LocallyPathConnectedSpace (ULift.{u} (PuncturedPatch c E K a D)) := by
  have hopen : IsOpen (puncturedPatchSet c E K a D) :=
    (patchSet_isOpen c E a D).sdiff hK
  letI : LocallyPathConnectedSpace (PuncturedPatch c E K a D) :=
    hopen.locallyPathConnectedSpace
  exact (Homeomorph.ulift (X := PuncturedPatch c E K a D)).symm.locallyPathConnectedSpace

-- A closed actual lift supplies the exact fundamental-group range preimage.
-- The caller below constructs these lifts; no zero-period provider is assumed.
private theorem actual_real_lift_of_closed_lifts
    {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (Delta : C(X, AddCircle (1 : ℝ))) (b : X) (e0 : ℝ)
    (he0 : (e0 : AddCircle (1 : ℝ)) = Delta b)
    (hclosed : ∀ gamma : Path b b,
      ∃ L : C(I, ℝ), L 0 = e0 ∧ L 1 = e0 ∧
        ∀ t, (L t : AddCircle (1 : ℝ)) = Delta (gamma t)) :
    ∃ h : C(X, ℝ), ∀ x, (h x : AddCircle (1 : ℝ)) = Delta x := by
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let q : C(ℝ, AddCircle (1 : ℝ)) := ⟨(↑), cov.continuous⟩
  have hrange : (FundamentalGroup.map Delta b).range ≤
      (FundamentalGroup.mapOfEq q he0).range := by
    rintro _ ⟨⟨gamma⟩, rfl⟩
    obtain ⟨L,hL0,hL1,hL⟩ := hclosed gamma
    let G : Path e0 e0 := ⟨L,hL0,hL1⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk G), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.mk G).map q).cast he0.symm he0.symm =
      (Path.Homotopic.Quotient.mk gamma).map Delta
    rw [← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_map]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact hL t
  obtain ⟨h,hh,_⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he0 hrange
  exact ⟨h,fun x => congr_fun hh.2 x⟩

private theorem actual_patch_log (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hK : IsClosed K)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) →ₗ[ℤ] ℤ)
    (F : C(ULift.{u} {x : SphereChart.E4 // x ∉ K}, AddCircle (1 : ℝ)))
    (hperiod : ∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ K})
      (gamma : Path x x) (G : C(I, ℝ)),
      (∀ t, (G t : AddCircle (1 : ℝ)) = F (gamma t)) →
      G 1 - G 0 = (mu (loopClassZ gamma) : ℝ))
    (hnorm : mu (((H1ZFunctor.{u}).map (TopCat.ofHom
        (globalPuncturedPatchInclusion.{u} c E K a D))).hom
      (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))) = 1) :
    ∃ h : C(ULift.{u} (PuncturedPatch c E K a D), ℝ),
      ∀ y, (h y : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c E K a D) y) - patchTheta c E K hZero a D y := by
  classical
  letI : PathConnectedSpace (ULift.{u} (PuncturedPatch c E K a D)) :=
    actual_patch_pathConnected c E K hZero a D
  letI : LocallyPathConnectedSpace (ULift.{u} (PuncturedPatch c E K a D)) :=
    actual_patch_locallyPathConnected c E K hK a D
  let inc := globalPuncturedPatchInclusion.{u} c E K a D
  let theta := patchTheta.{u} c E K hZero a D
  let Delta : C(ULift.{u} (PuncturedPatch c E K a D), AddCircle (1 : ℝ)) := F.comp inc - theta
  let b := patchBase.{u} c E K hZero a D
  have htheta0 : theta b = 0 := patch_theta_base.{u} c E K hZero a D
  have hrestr := patch_restriction_eq c E K hZero a D mu hnorm
  obtain ⟨e0,he0⟩ := QuotientAddGroup.mk_surjective (Delta b)
  apply actual_real_lift_of_closed_lifts Delta b e0 he0
  intro gamma
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have heF : F (inc b) = (e0 : AddCircle (1 : ℝ)) := by
    have H : (e0 : AddCircle (1 : ℝ)) = F (inc b) - theta b := he0
    rw [htheta0, sub_zero] at H
    exact H.symm
  have hFstart : ((F.comp inc).comp gamma.toContinuousMap) 0 =
      (e0 : AddCircle (1 : ℝ)) := by
    change F (inc (gamma 0)) = (e0 : AddCircle (1 : ℝ))
    rw [gamma.source]
    exact heF
  have hTstart : (theta.comp gamma.toContinuousMap) 0 = (0 : AddCircle (1 : ℝ)) := by
    change theta (gamma 0) = (0 : AddCircle (1 : ℝ))
    rw [gamma.source]
    exact htheta0
  let GF : C(I, ℝ) := cov.liftPath ((F.comp inc).comp gamma.toContinuousMap) e0 hFstart
  let GT : C(I, ℝ) := cov.liftPath (theta.comp gamma.toContinuousMap) 0 hTstart
  have hGF0 : GF 0 = e0 := cov.liftPath_zero _ _ _
  have hGT0 : GT 0 = 0 := cov.liftPath_zero _ _ _
  have hGF (t : I) : (GF t : AddCircle (1 : ℝ)) = F (inc (gamma t)) :=
    congr_fun (cov.liftPath_lifts ((F.comp inc).comp gamma.toContinuousMap) e0 hFstart) t
  have hGT (t : I) : (GT t : AddCircle (1 : ℝ)) = theta (gamma t) :=
    congr_fun (cov.liftPath_lifts (theta.comp gamma.toContinuousMap) 0 hTstart) t
  have hFperiod : GF 1 - GF 0 =
      (restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) : ℝ) := by
    have H := hperiod _ (gamma.map inc.continuous) GF hGF
    rw [← loopClassZ_map] at H
    change GF 1 - GF 0 =
      ((mu.comp (((H1ZFunctor.{u}).map (TopCat.ofHom
        (globalPuncturedPatchInclusion.{u} c E K a D))).hom)) (loopClassZ gamma) : ℝ) at H
    rw [hrestr] at H
    exact H
  have hTperiod := patch_theta_lift_period c E K hZero a D gamma GT hGT0 hGT
  let L : C(I, ℝ) := GF - GT
  refine ⟨L,?_,?_,?_⟩
  · change GF 0 - GT 0 = e0
    rw [hGF0,hGT0,sub_zero]
  · change GF 1 - GT 1 = e0
    linarith
  · intro t
    change ((GF t - GT t : ℝ) : AddCircle (1 : ℝ)) = F (inc (gamma t)) - theta (gamma t)
    rw [AddCircle.coe_sub,hGF,hGT]

/-- ALL original witnesses and EVERY SAME original packet retain their SAME
single M301 F and geometric/functional data. Every actual physical punctured
product ball admits a real log of F minus its concrete unit-turn normal phase.
No smooth/axis/coherent-germ/W conclusion is asserted by this local theorem. -/
theorem ball_safe_packet_actual_same_circle_local_phase_logs :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
                        ((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hAll,hPos⟩ :=
    ball_safe_packet_actual_single_circle_meridian_map e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,⟨hAll,hPos⟩,?_⟩
  intro p a D
  exact actual_patch_log c (A p).E P.K
    (ball_safe_packet_actual_closed_K m hm h2 w P) (hZero p) a D mu F hAll (hPos p a D).1

end KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog

import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
import KnotHolonomy.ProofExecution20261021.Task0304ActualOverlapMeridianEvaluation
import KnotHolonomy.ProofExecution20261021.Task0304ActualProductPatchBasis

/-!
# Actual meridian agreement on a common physical product patch

SOURCE_ONLY: this new source has not been registered, elaborated, kernel
checked or adopted. All carriers, maps and integer coefficients are the actual
original ones. A controlled common circle inside the given incoming product
patch and its proved cyclic H1 imply equality on that ENTIRE patch H1.
No claim on arbitrary absolute overlap H1 or global Thom gluing is made.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter CategoryTheory
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPatchMeridianAgreement

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso Task0304ActualOverlapMeridianEvaluation
open Task0304ActualProductPatchBasis
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Literal physical inclusion with the outgoing source proof and unchanged
K-avoidance. Only subtype/ULift constructors are used. -/
def patchToOutgoingLocalCarrier (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    C(ULift.{u} (PuncturedPatch c Ep K a D), ULift.{u} (localCarrier Eq K)) :=
  ⟨fun y => ULift.up ⟨y.down.val,hDq y.down.property.1,y.down.property.2⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

/-- This guards the complete DATA type, rather than counting it as a proof
of meridian agreement. -/
theorem native_data_full_type_00 :
    ((@patchToOutgoingLocalCarrier.{u} :
      ∀ (c : Plane ≃L[ℝ] ℂ)
        (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
        (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
        (hDq : patchSet c Ep a D ⊆ Eq.source),
        C(ULift.{u} (PuncturedPatch c Ep K a D), ULift.{u} (localCarrier Eq K))) =
      @patchToOutgoingLocalCarrier.{u}) := rfl

private theorem realMatrix_det_eq_linearMap_det (J : ℂ →L[ℝ] ℂ) :
    (realMatrix J).det = LinearMap.det J.toLinearMap := by
  have hMatrix : realMatrix J =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI J.toLinearMap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realMatrix, LinearMap.toMatrix_apply]
  rw [hMatrix]
  exact LinearMap.det_toMatrix Complex.basisOneI J.toLinearMap

/-- Coordinate conjugation preserves the actual determinant, regardless of the
orientation of c itself; the same c occurs at both ends. -/
private theorem complexDerivative_det
    (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane) :
    (realMatrix (complexDerivative c f)).det =
      LinearMap.det (fderiv ℝ f 0).toLinearMap := by
  rw [realMatrix_det_eq_linearMap_det]
  change LinearMap.det
      ((c.toLinearEquiv : Plane →ₗ[ℝ] ℂ) ∘ₗ
        (fderiv ℝ f 0).toLinearMap ∘ₗ
          (c.symm.toLinearEquiv : ℂ →ₗ[ℝ] Plane)) = _
  exact LinearMap.det_conj (fderiv ℝ f 0).toLinearMap c.toLinearEquiv

private theorem actual_small_coordinate_circle
    (c : Plane ≃L[ℝ] ℂ) (f : Plane → Plane)
    (hPos : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap)
    (h0 : f 0 = 0) (V : Set Plane)
    (hVopen : IsOpen V) (hV0 : (0 : Plane) ∈ V)
    (hSmooth : ContDiffOn ℝ ∞ f V) :
    Nonempty (PositiveCoordinateCircle c f V) := by
  have hDiff : DifferentiableAt ℝ f 0 :=
    ((hSmooth 0 hV0).contDiffAt (hVopen.mem_nhds hV0)).differentiableAt (by simp)
  have hInner : HasFDerivAt (fun z : ℂ => f (c.symm z))
      ((fderiv ℝ f 0).comp c.symm.toContinuousLinearMap) 0 := by
    have hf : HasFDerivAt f (fderiv ℝ f 0) (c.symm 0) := by
      simpa only [map_zero] using hDiff.hasFDerivAt
    exact hf.comp 0 c.symm.toContinuousLinearMap.hasFDerivAt
  have hDer : HasFDerivAt (complexTransition c f) (complexDerivative c f) 0 :=
    c.toContinuousLinearMap.hasFDerivAt.comp 0 hInner
  have hZero : complexTransition c f 0 = 0 := by
    simp only [complexTransition, map_zero, h0]
  have hJ : 0 < (realMatrix (complexDerivative c f)).det := by
    rw [complexDerivative_det]
    exact hPos
  obtain ⟨η,hη,hError⟩ :=
    exists_derivative_error_radius hDer hZero hJ.ne'
  have hWopen : IsOpen (c.symm ⁻¹' V) := hVopen.preimage c.symm.continuous
  have hW0 : (0 : ℂ) ∈ c.symm ⁻¹' V := by
    simpa only [mem_preimage, map_zero] using hV0
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hW0)
  let δ : ℝ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  have hMaps : ∀ z : ℂ, ‖z‖ < δ → c.symm z ∈ V := by
    intro z hz
    apply hBall
    simpa only [Metric.mem_ball, dist_zero_right] using
      lt_of_lt_of_le hz (min_le_left ε η)
  have hContinuous : ContinuousOn (complexTransition c f) (Metric.ball (0 : ℂ) δ) := by
    have hf : ContinuousOn f (c.symm '' Metric.ball (0 : ℂ) δ) :=
      hSmooth.continuousOn.mono (by
        rintro _ ⟨z,hz,rfl⟩
        exact hMaps z (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
    exact c.continuous.comp_continuousOn'
      (hf.comp' c.symm.continuous.continuousOn (by intro z hz; exact ⟨z,hz,rfl⟩))
  have hEstimate : ∀ z : ℂ, ‖z‖ < δ →
      ‖complexTransition c f z - complexDerivative c f z‖ ≤
        (linearGap (complexDerivative c f) / 2) * ‖z‖ := by
    intro z hz
    exact hError z (lt_of_lt_of_le hz (min_le_right ε η))
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  exact ⟨{
    derivative_positive := hJ
    δ := δ
    r := r
    domain_positive := hδ
    radius_positive := hr
    radius_lt_domain := hrδ
    maps_to_neighborhood := hMaps
    continuous := hContinuous
    error := hEstimate
    winding := positive_derivative_circle_winding
      (complexTransition c f) (complexDerivative c f) hJ δ r hr hrδ
        hContinuous hEstimate }⟩

private def circleBase : ULift.{u} Circle := ULift.up (1 : Circle)

private def circleDown : C(ULift.{u} Circle, Circle) :=
  ⟨ULift.down, continuous_uliftDown⟩

private instance circleLift_pathConnected : PathConnectedSpace (ULift.{u} Circle) :=
  (Homeomorph.ulift (X := Circle)).symm.pathConnectedSpace

private def circlePositiveLoop : Path (circleBase : ULift.{u} Circle) circleBase :=
  positiveLoop.map continuous_uliftUp

private def rawDirectionMap (F : C(Circle, NonzeroComplex)) : C(Circle, Circle) :=
  ⟨fun z => unitDirection (F z), unitDirection_continuous.comp F.continuous⟩

private def liftCircleMap (f : C(Circle, Circle)) :
    C(ULift.{u} Circle, ULift.{u} Circle) :=
  ⟨fun z => ULift.up (f z.down),
    continuous_uliftUp.comp (f.continuous.comp continuous_uliftDown)⟩

private def circleMapLoop (f : C(Circle, Circle)) :
    Path (ULift.up (f 1) : ULift.{u} Circle) (ULift.up (f 1)) :=
  (positiveLoop.map f.continuous).map continuous_uliftUp

/-- The rotation is a genuine homotopy of actual maps. Its basepoint moves. -/
private def phaseRotationHomotopy (F : C(Circle, NonzeroComplex)) :
    (liftCircleMap.{u} (basedDirectionMap F)).Homotopy
      (liftCircleMap.{u} (rawDirectionMap F)) := by
  let alpha : Path (1 : Circle) (unitDirection (F 1)) :=
    PathConnectedSpace.somePath (1 : Circle) (unitDirection (F 1))
  exact {
    toFun := fun q => ULift.up (basedDirectionMap F q.2.down * alpha q.1)
    continuous_toFun := continuous_uliftUp.comp
      (((basedDirectionMap F).continuous.comp
        (continuous_uliftDown.comp continuous_snd)).mul
        (alpha.continuous.comp continuous_fst))
    map_zero_left := by
      intro z
      apply ULift.ext
      change basedDirectionMap F z.down * alpha 0 = basedDirectionMap F z.down
      rw [alpha.source, mul_one]
    map_one_left := by
      intro z
      apply ULift.ext
      change basedDirectionMap F z.down * alpha 1 = unitDirection (F z.down)
      rw [alpha.target]
      change (unitDirection (F z.down) * (unitDirection (F 1))⁻¹) *
        unitDirection (F 1) = unitDirection (F z.down)
      rw [mul_assoc, inv_mul_cancel, mul_one] }

/-- Equality holds for the full original integer coefficient morphisms. This
compares only maps into Circle; it is not agreement of local functionals. -/
private theorem raw_based_circleLoopClassMapZ (F : C(Circle, NonzeroComplex)) :
    loopClassMapZ (circleMapLoop.{u} (rawDirectionMap F)) =
      loopClassMapZ (circleMapLoop.{u} (basedDirectionMap F)) := by
  have h := Hn_map_eq_of_homotopy 1 (phaseRotationHomotopy.{u} F)
  have hm :
      loopClassMapZ (circlePositiveLoop : Path
        (circleBase : ULift.{u} Circle) circleBase) ≫
          (H1ZFunctor.{u}).map (TopCat.ofHom (liftCircleMap (rawDirectionMap F))) =
      loopClassMapZ (circlePositiveLoop : Path
        (circleBase : ULift.{u} Circle) circleBase) ≫
          (H1ZFunctor.{u}).map (TopCat.ofHom (liftCircleMap (basedDirectionMap F))) :=
    congrArg (fun k => loopClassMapZ (circlePositiveLoop : Path
      (circleBase : ULift.{u} Circle) circleBase) ≫ k) h.symm
  rw [loopClassMapZ_map, loopClassMapZ_map] at hm
  exact hm

private theorem raw_based_circleLoopClassZ (F : C(Circle, NonzeroComplex)) :
    loopClassZ (circleMapLoop.{u} (rawDirectionMap F)) =
      loopClassZ (circleMapLoop.{u} (basedDirectionMap F)) := by
  exact congrArg (fun phi : integerCoefficient.{u} ⟶ H1ZObject (ULift.{u} Circle) =>
    phi.hom (ULift.up (1 : ℤ))) (raw_based_circleLoopClassMapZ.{u} F)

private theorem loopClassZ_cast {X : Type u} [TopologicalSpace X]
    {x y : X} (h : x = y) (gamma : Path x x) :
    loopClassZ (gamma.cast h.symm h.symm) = loopClassZ gamma := by
  cases h
  rfl

/-- Unfolding the actual parent functional only recovers its already constructed
Hurewicz inverse and exponential-cover integer homomorphism. -/
private theorem circleFunctional_loop
    (gamma : Path (circleBase : ULift.{u} Circle) circleBase) :
    liftedCircleFunctional (loopClassZ gamma) = Multiplicative.toAdd
      (circlePi1EquivInt (FundamentalGroup.mapOfEq circleDown rfl
        (FundamentalGroup.fromPath ⟦gamma⟧))) := by
  rw [← degreeOneHurewiczZ_loop (circleBase : ULift.{u} Circle) gamma]
  let theta : FundamentalGroup (ULift.{u} Circle) circleBase →* Multiplicative ℤ :=
    circlePi1EquivInt.toMonoidHom.comp (FundamentalGroup.mapOfEq circleDown rfl)
  change (Abelianization.lift theta).toAdditiveLeft
    ((degreeOneHurewiczZ (circleBase : ULift.{u} Circle)).symm
      (degreeOneHurewiczZ (circleBase : ULift.{u} Circle)
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦gamma⟧))))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem circleFunctional_based_positive (F : C(Circle, NonzeroComplex))
    (hWinding : FundamentalGroup.mapOfEq (basedDirectionMap F)
      (basedDirectionMap_one F) positiveClass = positiveClass) :
    liftedCircleFunctional
      (loopClassZ (circleMapLoop.{u} (basedDirectionMap F))) = 1 := by
  let B : C(Circle, Circle) := basedDirectionMap F
  have hb : B 1 = (1 : Circle) := basedDirectionMap_one F
  let delta : Path (1 : Circle) 1 :=
    (positiveLoop.map B.continuous).cast hb.symm hb.symm
  have hDelta : FundamentalGroup.fromPath ⟦delta⟧ =
      FundamentalGroup.mapOfEq B hb positiveClass := by
    rw [FundamentalGroup.mapOfEq_apply]
    change (⟦delta⟧ : Path.Homotopic.Quotient (1 : Circle) 1) =
      ((Path.Homotopic.Quotient.mk positiveLoop).map B).cast hb.symm hb.symm
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    rfl
  have hDown : FundamentalGroup.mapOfEq
      (circleDown : C(ULift.{u} Circle, Circle)) rfl
      (FundamentalGroup.fromPath ⟦delta.map continuous_uliftUp⟧) =
      FundamentalGroup.fromPath ⟦delta⟧ := by
    simp only [FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    change (⟦(delta.map continuous_uliftUp).map continuous_uliftDown⟧ :
      Path.Homotopic.Quotient (1 : Circle) 1) = ⟦delta⟧
    congr 1
  have hPositive : liftedCircleFunctional
      (loopClassZ (delta.map continuous_uliftUp :
        Path (circleBase : ULift.{u} Circle) circleBase)) = 1 := by
    refine (circleFunctional_loop (delta.map continuous_uliftUp :
      Path (circleBase : ULift.{u} Circle) circleBase)).trans ?_
    calc
      _ = Multiplicative.toAdd (circlePi1EquivInt
          (FundamentalGroup.fromPath ⟦delta⟧)) :=
        congrArg (fun q => Multiplicative.toAdd (circlePi1EquivInt q)) hDown
      _ = Multiplicative.toAdd (circlePi1EquivInt
          (FundamentalGroup.mapOfEq B hb positiveClass)) :=
        congrArg (fun q => Multiplicative.toAdd (circlePi1EquivInt q)) hDelta
      _ = 1 := by
        change Multiplicative.toAdd (circlePi1EquivInt
          (FundamentalGroup.mapOfEq (basedDirectionMap F)
            (basedDirectionMap_one F) positiveClass)) = 1
        rw [hWinding, positive_generator_normalization]
        rfl
  have hbLift : (ULift.up (B 1) : ULift.{u} Circle) = circleBase :=
    congrArg ULift.up hb
  have hPath : (circleMapLoop.{u} B).cast hbLift.symm hbLift.symm =
      delta.map continuous_uliftUp := by
    apply Path.ext
    rfl
  have hClass := loopClassZ_cast hbLift (circleMapLoop.{u} B)
  rw [← hClass, hPath]
  exact hPositive

private theorem circleFunctional_raw_positive (F : C(Circle, NonzeroComplex))
    (hWinding : FundamentalGroup.mapOfEq (basedDirectionMap F)
      (basedDirectionMap_one F) positiveClass = positiveClass) :
    liftedCircleFunctional
      (loopClassZ (circleMapLoop.{u} (rawDirectionMap F))) = 1 := by
  rw [raw_based_circleLoopClassZ]
  exact circleFunctional_based_positive.{u} F hWinding

private theorem outgoing_evaluation (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
    (a : Plane) (D : OverlapCircleData c Ep Eq K a)
    (F : C(Circle, NonzeroComplex))
    (hCoordinate : ∀ z : Circle,
      localNormalCoordinate c Eq K hZero (outgoingPhysicalCircle c Ep Eq K a D z) = F z)
    (hWinding : FundamentalGroup.mapOfEq (basedDirectionMap F)
      (basedDirectionMap_one F) positiveClass = positiveClass) :
    localMeridianFunctional c Eq K hZero
      (loopClassZ (liftedOutgoingPhysicalPositiveLoop c Ep Eq K a D :
        Path (ULift.up (outgoingPhysicalCircle c Ep Eq K a D 1) :
          ULift.{u} (localCarrier Eq K))
          (ULift.up (outgoingPhysicalCircle c Ep Eq K a D 1)))) = 1 := by
  have hb : liftedLocalDirection c Eq K hZero
      (ULift.up (outgoingPhysicalCircle c Ep Eq K a D 1) :
        ULift.{u} (localCarrier Eq K)) =
      (ULift.up (rawDirectionMap F 1) : ULift.{u} Circle) := by
    apply ULift.ext
    exact congrArg unitDirection (hCoordinate 1)
  have hPath :
      ((liftedOutgoingPhysicalPositiveLoop c Ep Eq K a D).map
        (liftedLocalDirection c Eq K hZero).continuous).cast hb.symm hb.symm =
      circleMapLoop.{u} (rawDirectionMap F) := by
    apply Path.ext
    funext t
    apply ULift.ext
    exact congrArg unitDirection (hCoordinate (positiveLoop t))
  rw [localMeridianFunctional_loop_naturality]
  have hClass := loopClassZ_cast hb
    ((liftedOutgoingPhysicalPositiveLoop c Ep Eq K a D).map
      (liftedLocalDirection c Eq K hZero).continuous)
  rw [← hClass, hPath]
  exact circleFunctional_raw_positive.{u} F hWinding

/-- Any smaller positive radius gives the actual physical circle inside the
SAME product patch, with avoidance of the whole original K. -/
private def patchCircleAtRadius (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (r : ℝ) (hr : 0 < r) (hrη : r < D.η) :
    C(Circle, PuncturedPatch c E K a D) := by
  have hBall : ∀ z : Circle, r • (z : ℂ) ∈ Metric.ball (0 : ℂ) D.η := by
    intro z
    simpa only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,Circle.norm_coe,mul_one] using hrη
  have hTarget : ∀ z : Circle, (a,c.symm (r • (z : ℂ))) ∈ E.target :=
    fun z => D.target a (Metric.mem_ball_self D.tangent_positive) _ (hBall z)
  refine ⟨fun z => ⟨incomingCircle c E a r z,?_,?_⟩,?_⟩
  · refine ⟨E.map_target (hTarget z),?_,?_⟩
    · change (E (E.symm (a,c.symm (r • (z : ℂ))))).1 ∈ Metric.ball a D.ρ
      rw [E.right_inv (hTarget z)]
      exact Metric.mem_ball_self D.tangent_positive
    · change c ((E (E.symm (a,c.symm (r • (z : ℂ))))).2) ∈ Metric.ball (0 : ℂ) D.η
      rw [E.right_inv (hTarget z),c.apply_symm_apply]
      exact hBall z
  · intro hk
    have hz := (hZero _ (E.map_target (hTarget z))).mp hk
    change (E (E.symm (a,c.symm (r • (z : ℂ))))).2 = 0 at hz
    rw [E.right_inv (hTarget z)] at hz
    have hComplex : r • (z : ℂ) = 0 := by
      simpa only [c.apply_symm_apply,map_zero] using congrArg c hz
    exact (smul_ne_zero hr.ne' (Circle.coe_ne_zero z)) hComplex
  · apply Continuous.subtype_mk
    exact E.symm.continuousOn.comp_continuous
      (continuous_const.prodMk (c.symm.continuous.comp (by fun_prop))) hTarget

/-- Positivity is a hypothesis about the actual nonlinear transition germ,
not a winding, evaluation, or functional-agreement provider. -/
theorem actual_positive_transition_product_patch_meridian_agreement :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
      (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
      (a : Plane) (D : ProductBallData c Ep a)
      (hDq : patchSet c Ep a D ⊆ Eq.source)
      (hPos : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => (Eq (Ep.symm (a,z))).2) 0).toLinearMap)
      (h0 : (Eq (Ep.symm (a,0))).2 = 0)
      (hSmooth : ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
        (∀ z ∈ V, (a,z) ∈ Ep.target ∧ Ep.symm (a,z) ∈ Eq.source) ∧
        ContDiffOn ℝ ∞ (fun z : Plane => (Eq (Ep.symm (a,z))).2) V),
      (localMeridianFunctional c Eq K hZeroQ).comp
        (((H1ZFunctor.{u}).map (TopCat.ofHom
          (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq))).hom) =
        restrictedMeridianFunctional.{u} c Ep K hZeroP a D := by
  intro c Ep Eq K hZeroP hZeroQ a D hDq hPos h0 hSmooth
  classical
  let f : Plane → Plane := fun z => (Eq (Ep.symm (a,z))).2
  obtain ⟨V,hVopen,hV0,hDomain,hSmooth⟩ := hSmooth
  obtain ⟨C0⟩ := actual_small_coordinate_circle c f hPos h0 V hVopen hV0 hSmooth
  let r : ℝ := min C0.r (D.η / 2)
  have hr : 0 < r := lt_min C0.radius_positive (half_pos D.normal_positive)
  have hrδ : r < C0.δ := lt_of_le_of_lt (min_le_left _ _) C0.radius_lt_domain
  have hrη : r < D.η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self D.normal_positive)
  let B : C(Circle, PuncturedPatch c Ep K a D) :=
    patchCircleAtRadius c Ep K hZeroP a D r hr hrη
  have hBall : ∀ z : Circle, r • (z : ℂ) ∈ Metric.ball (0 : ℂ) D.η := by
    intro z
    simpa only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,Circle.norm_coe,mul_one] using hrη
  let L : LocalCircleData c Ep K a := {
    r := r
    radius_positive := hr
    target := fun z => D.target a (Metric.mem_ball_self D.tangent_positive) _ (hBall z)
    continuous := continuous_subtype_val.comp B.continuous
    source_and_avoidance := fun z => ⟨(B z).property.1.1,(B z).property.2⟩ }
  let O : OverlapCircleData c Ep Eq K a := {
    incoming := L
    outgoing_source := fun z => hDq (B z).property.1 }
  let F : C(Circle, NonzeroComplex) :=
    derivativeCircleMap (complexTransition c f) (complexDerivative c f)
      C0.derivative_positive.ne' C0.δ r hr hrδ C0.continuous C0.error
  have hCoordinate : ∀ z : Circle,
      localNormalCoordinate c Eq K hZeroQ (outgoingPhysicalCircle c Ep Eq K a O z) =
        F z := by
    intro z
    apply Subtype.ext
    rfl
  have hWinding : FundamentalGroup.mapOfEq (basedDirectionMap F)
      (basedDirectionMap_one F) positiveClass = positiveClass :=
    positive_derivative_circle_winding (complexTransition c f) (complexDerivative c f)
      C0.derivative_positive C0.δ r hr hrδ C0.continuous C0.error
  let γ : Path (ULift.up (B 1) : ULift.{u} (PuncturedPatch c Ep K a D))
      (ULift.up (B 1)) :=
    (positiveLoop.map B.continuous).map continuous_uliftUp
  let Fin : H1Z (ULift.{u} (PuncturedPatch c Ep K a D)) →ₗ[ℤ] ℤ :=
    restrictedMeridianFunctional c Ep K hZeroP a D
  let Fout : H1Z (ULift.{u} (PuncturedPatch c Ep K a D)) →ₗ[ℤ] ℤ :=
    (localMeridianFunctional c Eq K hZeroQ).comp
      (((H1ZFunctor.{u}).map (TopCat.ofHom
        (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq))).hom)
  let g : H1Z (ULift.{u} (PuncturedPatch c Ep K a D)) := loopClassZ γ
  have hIn : Fin g = 1 := by
    change restrictedMeridianFunctional c Ep K hZeroP a D (loopClassZ γ) = 1
    unfold restrictedMeridianFunctional
    rw [LinearMap.comp_apply,loopClassZ_map]
    change localMeridianFunctional c Ep K hZeroP
      (loopClassZ (liftedLocalPhysicalPositiveLoop c Ep K a L :
        Path (ULift.up (localPhysicalCircle c Ep K a L 1) :
          ULift.{u} (localCarrier Ep K))
          (ULift.up (localPhysicalCircle c Ep K a L 1)))) = 1
    exact localMeridianFunctional_positive c Ep K hZeroP a L
  have hOut : Fout g = 1 := by
    change localMeridianFunctional c Eq K hZeroQ
      (((H1ZFunctor.{u}).map (TopCat.ofHom
        (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq))).hom (loopClassZ γ)) = 1
    rw [loopClassZ_map]
    change localMeridianFunctional c Eq K hZeroQ
      (loopClassZ (liftedOutgoingPhysicalPositiveLoop c Ep Eq K a O :
        Path (ULift.up (outgoingPhysicalCircle c Ep Eq K a O 1) :
          ULift.{u} (localCarrier Eq K))
          (ULift.up (outgoingPhysicalCircle c Ep Eq K a O 1)))) = 1
    exact outgoing_evaluation c Ep Eq K hZeroQ a O F hCoordinate hWinding
  have hgen (v : H1Z (ULift.{u} (PuncturedPatch c Ep K a D))) :
      v = (Fin v) • g := by
    apply (restrictedMeridianFunctional_bijective c Ep K hZeroP a D).1
    change Fin v = Fin ((Fin v) • g)
    rw [map_zsmul,hIn]
    simp
  apply LinearMap.ext
  intro v
  change Fout v = Fin v
  calc
    Fout v = Fout ((Fin v) • g) := congrArg Fout (hgen v)
    _ = Fin v := by rw [map_zsmul,hOut]; simp

/-- One call fixes one actual positive family; each overlap point then admits
an actual incoming product patch inside the outgoing source. The two existing
functionals agree on the whole punctured patch H1 for every original P. -/
theorem ball_safe_packet_actual_patch_meridian_agreements :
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
                ∀ (p q : P.Sigma) (x : SphereChart.E4),
                  x ∈ P.K → x ∈ (A p).E.source → x ∈ (A q).E.source →
                  let a := ((A p).E x).1
                  ∃ D : ProductBallData c (A p).E a,
                    ∃ hDq : patchSet c (A p).E a D ⊆ (A q).E.source,
                      x ∈ patchSet c (A p).E a D ∧
                      (localMeridianFunctional c (A q).E P.K (hZero q)).comp
                        (((H1ZFunctor.{u}).map (TopCat.ofHom
                          (patchToOutgoingLocalCarrier.{u}
                            c (A p).E (A q).E P.K a D hDq))).hom) =
                        restrictedMeridianFunctional.{u} c (A p).E P.K (hZero p) a D := by
  intro e c m hm h2 w P
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hCircles⟩ :=
    ball_safe_packet_actual_positive_normal_circles e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  have hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
      y ∈ P.K ↔ ((A p).E y).2 = 0 := by
    intro p y hy
    simpa only [hRange] using (A p).whole_zero y hy
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  intro p q x hx hxP hxQ
  let a := ((A p).E x).1
  have hxZero : ((A p).E x).2 = 0 := (hZero p x hxP).mp hx
  obtain ⟨D,hxD,_hDopen,hDq⟩ :=
    exists_productBallData_patch_subset_at_zero c (A p).E x hxP hxZero
      (A q).E.source (A q).E.open_source hxQ
  obtain ⟨hPos,h0,V,hVopen,hV0,hDomain,hSmooth,_CircleD,_hContinuous,_hMembership⟩ :=
    hCircles p q x hx hxP hxQ
  exact ⟨D,hDq,hxD,
    actual_positive_transition_product_patch_meridian_agreement
      c (A p).E (A q).E P.K (hZero p) (hZero q) a D hDq hPos h0
      ⟨V,hVopen,hV0,hDomain,hSmooth⟩⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualPatchMeridianAgreement

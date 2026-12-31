import KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional

/-!
The same sufficiently small physical incoming normal circle is evaluated in two
actual punctured normal-chart sources. The outgoing RAW normal direction and
its phase-normalized based direction are related by a literal fixed Circle
rotation homotopy. Homotopy invariance uses the original singular H1Z functor
with the same ULift integer coefficient, even though the loop basepoints differ.
No equality of the functionals on all overlap H1, global meridian functional,
frame, Thom value, boundary winding or core 03.04 conclusion is asserted.
The explicit coordinate choices e and c are retained throughout.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory
open scoped Manifold ContDiff Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOverlapMeridianEvaluation

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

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

/-- Transparent common-circle data. The incoming circle data and outgoing source
membership construct both actual subtype-valued maps. No winding, degree,
functional value or agreement hypothesis is a field. -/
structure OverlapCircleData (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) where
  incoming : LocalCircleData c Ep K a
  outgoing_source : ∀ z : Circle,
    incomingCircle c Ep a incoming.r z ∈ Eq.source

/-- The exact same physical incoming circle, valued in the outgoing local source. -/
def outgoingPhysicalCircle (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : OverlapCircleData c Ep Eq K a) :
    C(Circle, localCarrier Eq K) :=
  ⟨fun z => ⟨incomingCircle c Ep a D.incoming.r z,
      D.outgoing_source z,(D.incoming.source_and_avoidance z).2⟩,
    D.incoming.continuous.subtype_mk _⟩

/-- The two maps have literally the same ambient physical point at every time. -/
theorem outgoingPhysicalCircle_same (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : OverlapCircleData c Ep Eq K a)
    (z : Circle) :
    (outgoingPhysicalCircle c Ep Eq K a D z).val =
      (localPhysicalCircle c Ep K a D.incoming z).val := rfl

/-- Literal positiveLoop and ULift, with the outgoing subtype's own basepoint. -/
def liftedOutgoingPhysicalPositiveLoop (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : OverlapCircleData c Ep Eq K a) :
    Path (ULift.up (outgoingPhysicalCircle c Ep Eq K a D 1) :
      ULift.{u} (localCarrier Eq K))
      (ULift.up (outgoingPhysicalCircle c Ep Eq K a D 1)) :=
  (positiveLoop.map (outgoingPhysicalCircle c Ep Eq K a D).continuous).map
    continuous_uliftUp

/-- A generic local consumer of proved outgoing winding. Its two hypotheses are
supplied definitionally and by CircleD.winding in the original-packet caller. -/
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

/-- For all original m/hm/h2, broad w, every SAME packet P and every actual
surface overlap point x, the SAME positive chart family supplies a sufficiently
small literal incoming normal circle. Both actual local integral functionals
return +1 on its own subtype-valued ULift positiveLoop. The complete original
ULift integer coefficient is retained. No equality on all overlap H1 follows. -/
theorem ball_safe_packet_actual_overlap_meridian_evaluations
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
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
                ∃ D : OverlapCircleData c (A p).E (A q).E P.K a,
                  localMeridianFunctional c (A p).E P.K (hZero p)
                    (loopClassZ (liftedLocalPhysicalPositiveLoop
                      c (A p).E P.K a D.incoming :
                      Path (ULift.up (localPhysicalCircle
                        c (A p).E P.K a D.incoming 1) :
                        ULift.{u} (localCarrier (A p).E P.K))
                        (ULift.up (localPhysicalCircle
                          c (A p).E P.K a D.incoming 1)))) = 1 ∧
                  localMeridianFunctional c (A q).E P.K (hZero q)
                    (loopClassZ (liftedOutgoingPhysicalPositiveLoop
                      c (A p).E (A q).E P.K a D :
                      Path (ULift.up (outgoingPhysicalCircle
                        c (A p).E (A q).E P.K a D 1) :
                        ULift.{u} (localCarrier (A q).E P.K))
                        (ULift.up (outgoingPhysicalCircle
                          c (A p).E (A q).E P.K a D 1)))) = 1 ∧
                  (∀ v : integerCoefficient.{u},
                    localMeridianFunctional c (A p).E P.K (hZero p)
                      ((loopClassMapZ (liftedLocalPhysicalPositiveLoop
                        c (A p).E P.K a D.incoming)).hom v) = v.down) ∧
                  (∀ v : integerCoefficient.{u},
                    localMeridianFunctional c (A q).E P.K (hZero q)
                      ((loopClassMapZ (liftedOutgoingPhysicalPositiveLoop
                        c (A p).E (A q).E P.K a D)).hom v) = v.down) := by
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
  let f : Plane → Plane := fun z => ((A q).E ((A p).E.symm (a,z))).2
  obtain ⟨_hPos,_h0,V,_hVopen,_hV0,hDomain,_hSmooth,CircleD,hContinuous,hMembership⟩ :=
    hCircles p q x hx hxP hxQ
  have hRadius : ∀ z : Circle, ‖CircleD.r • (z : ℂ)‖ < CircleD.δ := by
    intro z
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos CircleD.radius_positive,
      Circle.norm_coe, mul_one] using CircleD.radius_lt_domain
  let L : LocalCircleData c (A p).E P.K a := {
    r := CircleD.r
    radius_positive := CircleD.radius_positive
    target := by
      intro z
      exact (hDomain _ (CircleD.maps_to_neighborhood _ (hRadius z))).1
    continuous := hContinuous
    source_and_avoidance := by
      intro z
      exact ⟨(hMembership z).1,(hMembership z).2.2⟩ }
  let D : OverlapCircleData c (A p).E (A q).E P.K a := {
    incoming := L
    outgoing_source := fun z => (hMembership z).2.1 }
  let F : C(Circle, NonzeroComplex) :=
    derivativeCircleMap (complexTransition c f) (complexDerivative c f)
      CircleD.derivative_positive.ne' CircleD.δ CircleD.r
      CircleD.radius_positive CircleD.radius_lt_domain CircleD.continuous CircleD.error
  have hCoordinate : ∀ z : Circle,
      localNormalCoordinate c (A q).E P.K (hZero q)
        (outgoingPhysicalCircle c (A p).E (A q).E P.K a D z) = F z := by
    intro z
    apply Subtype.ext
    rfl
  have hIn : localMeridianFunctional c (A p).E P.K (hZero p)
      (loopClassZ (liftedLocalPhysicalPositiveLoop c (A p).E P.K a D.incoming :
        Path (ULift.up (localPhysicalCircle c (A p).E P.K a D.incoming 1) :
          ULift.{u} (localCarrier (A p).E P.K))
          (ULift.up (localPhysicalCircle c (A p).E P.K a D.incoming 1)))) = 1 :=
    localMeridianFunctional_positive c (A p).E P.K (hZero p) a D.incoming
  have hOut : localMeridianFunctional c (A q).E P.K (hZero q)
      (loopClassZ (liftedOutgoingPhysicalPositiveLoop
        c (A p).E (A q).E P.K a D :
        Path (ULift.up (outgoingPhysicalCircle c (A p).E (A q).E P.K a D 1) :
          ULift.{u} (localCarrier (A q).E P.K))
          (ULift.up (outgoingPhysicalCircle c (A p).E (A q).E P.K a D 1)))) = 1 :=
    outgoing_evaluation c (A p).E (A q).E P.K (hZero q) a D F hCoordinate CircleD.winding
  refine ⟨D,hIn,hOut,?_,?_⟩
  · intro v
    rw [localMeridianFunctional_coefficient, hIn]
    simp
  · intro v
    rw [localMeridianFunctional_coefficient, hOut]
    simp

end KnotHolonomy.ProofExecution20261021.Task0304ActualOverlapMeridianEvaluation

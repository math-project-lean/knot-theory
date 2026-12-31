import KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import KnotHolonomy.Topology.CircleFundamentalGroup

/-!
Actual LOCAL integral meridian evaluation. The carrier is the actual punctured
source of one physical ambient normal chart. Its direction map uses the actual
second coordinate, and its integer functional uses the original integral
Hurewicz inverse and the actual exponential-covering normalization of Circle.
No functional on the whole complement, global primitive inclusion, frame, tube,
Thom evaluation, filling or core 03.04 conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory
open scoped Manifold ContDiff Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The actual local complement, without replacing the original ambient carrier. -/
def localCarrier (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) : Type := {y : SphereChart.E4 // y ∈ E.source ∧ y ∉ K}

instance localCarrier_topologicalSpace
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) : TopologicalSpace (localCarrier E K) :=
  inferInstanceAs (TopologicalSpace {y : SphereChart.E4 // y ∈ E.source ∧ y ∉ K})

/-- The literal nonzero normal coordinate of an actual local-complement point. -/
def localNormalCoordinate (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0) :
    C(localCarrier E K, NonzeroComplex) where
  toFun y := ⟨c ((E y.val).2), by
    have hn : c ((E y.val).2) ≠ 0 := by
      intro h
      apply y.property.2
      apply (hZero y.val y.property.1).mpr
      apply c.injective
      simpa only [map_zero] using h
    simpa only [mem_compl_iff, mem_singleton_iff] using hn⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact c.continuous.comp (continuous_snd.comp
      (E.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property.1)))

/-- Actual normalized normal direction on the entire actual local carrier. -/
def localDirection (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0) :
    C(localCarrier E K, Circle) :=
  ⟨fun y => unitDirection (localNormalCoordinate c E K hZero y),
    unitDirection_continuous.comp (localNormalCoordinate c E K hZero).continuous⟩

private def liftedCircleBase : ULift.{u} Circle := ULift.up (1 : Circle)

private def liftedCircleDown : C(ULift.{u} Circle, Circle) :=
  ⟨ULift.down, continuous_uliftDown⟩

private instance liftedCircle_pathConnected : PathConnectedSpace (ULift.{u} Circle) :=
  (Homeomorph.ulift (X := Circle)).symm.pathConnectedSpace

private def liftedCircleIntegerHom :
    FundamentalGroup (ULift.{u} Circle) liftedCircleBase →* Multiplicative ℤ :=
  circlePi1EquivInt.toMonoidHom.comp
    (FundamentalGroup.mapOfEq liftedCircleDown rfl)

/-- Only type tags are changed: this is the actual circle integer homomorphism
factored through the actual commutator quotient, over arbitrary universe u. -/
private def liftedCircleAbelianInteger :
    AbelianLoopModuleZ (liftedCircleBase : ULift.{u} Circle) →ₗ[ℤ] ℤ where
  toFun := (Abelianization.lift liftedCircleIntegerHom).toAdditiveLeft
  map_add' := (Abelianization.lift liftedCircleIntegerHom).toAdditiveLeft.map_add
  map_smul' n a := by
    simpa using map_intCast_smul
      (Abelianization.lift liftedCircleIntegerHom).toAdditiveLeft ℤ ℤ n a

/-- The original integral Hurewicz inverse supplies genuine all-u H1 coordinates.
No abstract replacement of H1Z, basis or assumed normalization is used. -/
def liftedCircleFunctional : H1Z (ULift.{u} Circle) →ₗ[ℤ] ℤ :=
  liftedCircleAbelianInteger.comp
    (degreeOneHurewiczZ (liftedCircleBase : ULift.{u} Circle)).symm.toLinearMap

private theorem liftedCircleFunctional_loop
    (γ : Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase) :
    liftedCircleFunctional (loopClassZ γ) = Multiplicative.toAdd
      (circlePi1EquivInt (FundamentalGroup.mapOfEq liftedCircleDown rfl
        (FundamentalGroup.fromPath ⟦γ⟧))) := by
  rw [← degreeOneHurewiczZ_loop liftedCircleBase γ]
  change liftedCircleAbelianInteger
    ((degreeOneHurewiczZ liftedCircleBase).symm
      (degreeOneHurewiczZ liftedCircleBase
        (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private def liftedPositiveLoop :
    Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase :=
  positiveLoop.map continuous_uliftUp

private theorem liftedCircleFunctional_positive :
    liftedCircleFunctional (loopClassZ (liftedPositiveLoop :
      Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase)) = 1 := by
  refine (liftedCircleFunctional_loop (liftedPositiveLoop :
    Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase)).trans ?_
  have hd : FundamentalGroup.mapOfEq
      (liftedCircleDown : C(ULift.{u} Circle, Circle))
      (show liftedCircleDown (liftedCircleBase : ULift.{u} Circle) = (1 : Circle) from rfl)
      (FundamentalGroup.fromPath ⟦(liftedPositiveLoop :
        Path (liftedCircleBase : ULift.{u} Circle) liftedCircleBase)⟧) =
      positiveClass := by
    simp only [FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    change (⟦(positiveLoop.map continuous_uliftUp).map continuous_uliftDown⟧ :
      Path.Homotopic.Quotient (1 : Circle) 1) = ⟦positiveLoop⟧
    congr 1
  calc
    _ = Multiplicative.toAdd (circlePi1EquivInt positiveClass) :=
      congrArg (fun q => Multiplicative.toAdd (circlePi1EquivInt q)) hd
    _ = 1 := by rw [positive_generator_normalization]; rfl

/-- Same-universe lift of the actual normal-direction map. -/
def liftedLocalDirection (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0) :
    C(ULift.{u} (localCarrier E K), ULift.{u} Circle) :=
  ⟨fun y => ULift.up (localDirection c E K hZero y.down),
    continuous_uliftUp.comp
      ((localDirection c E K hZero).continuous.comp continuous_uliftDown)⟩

/-- Actual LOCAL integer functional on the original integral singular homology. -/
def localMeridianFunctional (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0) :
    H1Z (ULift.{u} (localCarrier E K)) →ₗ[ℤ] ℤ :=
  liftedCircleFunctional.comp
    ((H1ZFunctor.{u}).map (TopCat.ofHom (liftedLocalDirection c E K hZero))).hom

/-- Naturality for every literal loop and the original actual integral chain map. -/
theorem localMeridianFunctional_loop_naturality (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    {b : ULift.{u} (localCarrier E K)} (γ : Path b b) :
    localMeridianFunctional c E K hZero (loopClassZ γ) =
      liftedCircleFunctional
        (loopClassZ (γ.map (liftedLocalDirection c E K hZero).continuous)) := by
  change liftedCircleFunctional
    (((H1ZFunctor.{u}).map
      (TopCat.ofHom (liftedLocalDirection c E K hZero))).hom (loopClassZ γ)) = _
  rw [loopClassZ_map]

/-- All actual ULift integer coefficients are retained; this is not merely a
rational calculation or an equality only after changing the coefficient object. -/
theorem localMeridianFunctional_coefficient (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    {b : ULift.{u} (localCarrier E K)} (γ : Path b b)
    (v : integerCoefficient.{u}) :
    localMeridianFunctional c E K hZero ((loopClassMapZ γ).hom v) =
      v.down • localMeridianFunctional c E K hZero (loopClassZ γ) := by
  have hv : v = v.down • (ULift.up (1 : ℤ) : integerCoefficient.{u}) := by
    apply ULift.ext
    simp
  calc
    localMeridianFunctional c E K hZero ((loopClassMapZ γ).hom v) =
        localMeridianFunctional c E K hZero
          ((loopClassMapZ γ).hom (v.down • (ULift.up (1 : ℤ)))) :=
      congrArg (fun q => localMeridianFunctional c E K hZero
        ((loopClassMapZ γ).hom q)) hv
    _ = _ := by simp only [map_zsmul, loopClassZ]

/-- Radius and domain data for the literal physical circle. These fields are
constructed from M161; no functional or normalization is an input field. -/
structure LocalCircleData (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) where
  r : ℝ
  radius_positive : 0 < r
  target : ∀ z : Circle, (a,c.symm (r • (z : ℂ))) ∈ E.target
  continuous : Continuous (incomingCircle c E a r)
  source_and_avoidance : ∀ z : Circle,
    incomingCircle c E a r z ∈ E.source ∧ incomingCircle c E a r z ∉ K

/-- Literal physical circle, now valued in its actual local complement. -/
def localPhysicalCircle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : LocalCircleData c E K a) :
    C(Circle, localCarrier E K) :=
  ⟨fun z => ⟨incomingCircle c E a D.r z,D.source_and_avoidance z⟩,
    D.continuous.subtype_mk _⟩

/-- Literal ULift of the actual physical positiveLoop circle, with its exact
basepoint inherited from the actual circle at 1. -/
def liftedLocalPhysicalPositiveLoop (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : LocalCircleData c E K a) :
    Path (ULift.up (localPhysicalCircle c E K a D 1) :
      ULift.{u} (localCarrier E K)) (ULift.up (localPhysicalCircle c E K a D 1)) :=
  (positiveLoop.map (localPhysicalCircle c E K a D).continuous).map continuous_uliftUp

private theorem localDirection_physicalCircle (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : LocalCircleData c E K a) (z : Circle) :
    localDirection c E K hZero (localPhysicalCircle c E K a D z) = z := by
  apply Circle.ext
  change (unitDirection (localNormalCoordinate c E K hZero
    (localPhysicalCircle c E K a D z)) : ℂ) = (z : ℂ)
  rw [unitDirection_coe]
  change ‖c ((E (E.symm (a,c.symm (D.r • (z : ℂ))))).2)‖⁻¹ •
    c ((E (E.symm (a,c.symm (D.r • (z : ℂ))))).2) = (z : ℂ)
  rw [E.right_inv (D.target z)]
  simp only [c.apply_symm_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos D.radius_positive, Circle.norm_coe, mul_one, smul_smul,
    inv_mul_cancel₀ D.radius_positive.ne', one_smul]

private theorem loopClassZ_cast {X : Type u} [TopologicalSpace X]
    {x y : X} (h : x = y) (γ : Path x x) :
    loopClassZ (γ.cast h.symm h.symm) = loopClassZ γ := by
  cases h
  rfl

/-- The actual LOCAL functional evaluates the literal lifted physical positive
circle to +1. The based mapped path is explicitly cast at both endpoints. -/
theorem localMeridianFunctional_positive (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : LocalCircleData c E K a) :
    localMeridianFunctional c E K hZero
      (loopClassZ (liftedLocalPhysicalPositiveLoop c E K a D :
        Path (ULift.up (localPhysicalCircle c E K a D 1) :
          ULift.{u} (localCarrier E K))
          (ULift.up (localPhysicalCircle c E K a D 1)))) = 1 := by
  have hb : liftedLocalDirection c E K hZero
      (ULift.up (localPhysicalCircle c E K a D 1) :
        ULift.{u} (localCarrier E K)) = liftedCircleBase := by
    apply ULift.ext
    exact localDirection_physicalCircle c E K hZero a D 1
  have hPath :
      ((liftedLocalPhysicalPositiveLoop c E K a D).map
        (liftedLocalDirection c E K hZero).continuous).cast hb.symm hb.symm =
      (liftedPositiveLoop : Path
        (liftedCircleBase : ULift.{u} Circle) liftedCircleBase) := by
    apply Path.ext
    funext t
    apply ULift.ext
    exact localDirection_physicalCircle c E K hZero a D (positiveLoop t)
  rw [localMeridianFunctional_loop_naturality]
  have hClass := loopClassZ_cast hb
    ((liftedLocalPhysicalPositiveLoop c E K a D).map
      (liftedLocalDirection c E K hZero).continuous)
  rw [← hClass, hPath, liftedCircleFunctional_positive]

/-- Actual local split primitivity, expressed by an explicit integer-linear
section. This says nothing about inclusion into the whole ambient complement. -/
theorem localMeridianFunctional_split (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : LocalCircleData c E K a) :
    ∃ σ : ℤ →ₗ[ℤ] H1Z (ULift.{u} (localCarrier E K)),
      (localMeridianFunctional c E K hZero).comp σ = LinearMap.id := by
  let g : H1Z (ULift.{u} (localCarrier E K)) :=
    loopClassZ (liftedLocalPhysicalPositiveLoop c E K a D)
  refine ⟨LinearMap.toSpanSingleton ℤ _ g, ?_⟩
  rw [LinearMap.comp_toSpanSingleton]
  have hg : localMeridianFunctional c E K hZero g = 1 :=
    localMeridianFunctional_positive c E K hZero a D
  rw [hg]
  apply LinearMap.ext
  intro n
  simp

/-- All original m/hm/h2/w and every supplied SAME packet are retained. M161 is
applied at p=q and x=iSigma p; every radius, chart-source and whole-K avoidance
premise is discharged from that actual packet. The output is exclusively local. -/
theorem ball_safe_packet_actual_local_meridian_functionals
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
            ∀ p : P.Sigma,
              ∃ hZero : ∀ y ∈ (A p).E.source,
                  y ∈ P.K ↔ ((A p).E y).2 = 0,
                ∃ D : LocalCircleData c (A p).E P.K 0,
                  localMeridianFunctional c (A p).E P.K hZero
                    (loopClassZ (liftedLocalPhysicalPositiveLoop
                      c (A p).E P.K 0 D :
                      Path (ULift.up (localPhysicalCircle c (A p).E P.K 0 D 1) :
                        ULift.{u} (localCarrier (A p).E P.K))
                        (ULift.up (localPhysicalCircle c (A p).E P.K 0 D 1)))) = 1 ∧
                  ∃ σ : ℤ →ₗ[ℤ] H1Z (ULift.{u} (localCarrier (A p).E P.K)),
                    (localMeridianFunctional c (A p).E P.K hZero).comp σ =
                      LinearMap.id := by
  classical
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hCircles⟩ :=
    ball_safe_packet_actual_positive_normal_circles e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,?_⟩
  intro p
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  have hZero : ∀ y ∈ (A p).E.source,
      y ∈ P.K ↔ ((A p).E y).2 = 0 := by
    intro y hy
    simpa only [hRange] using (A p).whole_zero y hy
  obtain ⟨_hPos,_h0,V,_hVopen,_hV0,hDomain,_hSmooth,D,hContinuous,hMembership⟩ :=
    hCircles p p (P.iSigma p) p.down.property
      (A p).ambient_source (A p).ambient_source
  have ha : ((A p).E (P.iSigma p)).1 = 0 :=
    congrArg Prod.fst (A p).center
  have hRadius : ∀ z : Circle, ‖D.r • (z : ℂ)‖ < D.δ := by
    intro z
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos D.radius_positive,
      Circle.norm_coe, mul_one] using D.radius_lt_domain
  let L : LocalCircleData c (A p).E P.K 0 := {
    r := D.r
    radius_positive := D.radius_positive
    target := by
      intro z
      simpa only [ha] using
        (hDomain _ (D.maps_to_neighborhood _ (hRadius z))).1
    continuous := by simpa only [ha] using hContinuous
    source_and_avoidance := by
      intro z
      have hz := hMembership z
      simpa only [ha] using And.intro hz.1 hz.2.2 }
  exact ⟨hZero,L,localMeridianFunctional_positive c (A p).E P.K hZero 0 L,
    localMeridianFunctional_split c (A p).E P.K hZero 0 L⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional

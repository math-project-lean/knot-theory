import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality
import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily
import KnotHolonomy.ProofExecution20261021.Task0304SameBallIntegralGaussZero
import KnotHolonomy.ProofExecution20261021.Task0304CrossUniverseIntegralLoopFilling
import Batteries.Tactic.OpenPrivate

/-!
A source-only original all-u consumer. One original raw5503 factory is selected
once. Its same W0 and H receive the existing private north-avoidance helpers;
only eps is shrunk. All raw fields, including alpha(rawV) != 0, are retained.
The same zero loop is filled anew in its two actual Type0 physical images.
No target path-connectedness, global H1 zero, or H2 universe transport is used.
Native execution waits for exact parent publication, Root gate and registration.
This is not the original SAME-c3 filling, nonzero-z, raw-annulus or NoZero proof.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Opposite
open Set Function Filter
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalW0IntegralGaussZero
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality (rawV)
open KnotHolonomy.ProofExecution20261021.Task0304IntegralLowDegreeShuffle
open KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
  (BallDomain spatial north norm_north)
open private original_packet_iF_ne_north compact_family_avoids_north from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily

open scoped Simplicial in
private theorem pathChainZ_eq_mapDegree_literalCircle
    {Y : Type} [TopologicalSpace Y] {y : Y} (gamma : Path y y) :
    (pathChainZ gamma).hom (ULift.up (1 : ℤ)) =
      mapDegree 1 (closedLoopMap gamma) literalCircleChain := by
  have hs : mapSimplex (closedLoopMap gamma) literalCircleSimplex = pathSimplex gamma := by
    apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋1⦌)).injective
    change simplexContinuous (mapSimplex (closedLoopMap gamma) literalCircleSimplex) =
      simplexContinuous (pathSimplex gamma)
    simp only [mapSimplex, simplexContinuous_postcompose, literalCircleSimplex,
      pathSimplex, simplexContinuous_singularSimplex]
    apply ContinuousMap.ext
    intro z
    change closedLoopMap gamma
        (((oneSimplexHomeomorph z : unitInterval) : ℝ) : LoopCircle) =
      gamma (oneSimplexHomeomorph z)
    exact closedLoopMap_apply gamma (oneSimplexHomeomorph z)
  rw [literalCircleChain, mapDegree_unit, hs]
  rfl

/-- The original all-u source stays unchanged; only the two physical images
are Type0. The two new chain fillings come from the same given zero loop. -/
theorem same_physical_image_gauss_zero_of_zero_loop :
    ∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (p q : C(X, BallDomain))
    (hdisjoint : ∀ x y : X, (p x).val ≠ (q y).val)
    (x0 : X) (gamma : Path x0 x0) (hgamma : loopClassZ gamma = 0)
    (hpSphere : ∀ r : unitInterval, ‖(p (gamma r)).val‖ = 1)
    (hqSphere : ∀ r : unitInterval, ‖(q (gamma r)).val‖ = 1),
    ∃ G : C(Torus, Sphere2),
      (∀ s t, (G (s,t) : KnotHolonomy.Unknotting.SphereChart.E3) =
        ‖spatial (q (closedLoopMap gamma t)).val -
            spatial (p (closedLoopMap gamma s)).val‖⁻¹ •
          (spatial (q (closedLoopMap gamma t)).val -
            spatial (p (closedLoopMap gamma s)).val)) ∧
      ((HnFunctorZ 2).map (TopCat.ofHom G)).hom torus2ClassZ = 0 := by
  intro X instX instPath p q hdisjoint x0 gamma hgamma hpSphere hqSphere
  let A : Type := ↥(Set.range p)
  let B : Type := ↥(Set.range q)
  let toA : C(X, A) :=
    ⟨fun x => ⟨p x, ⟨x,rfl⟩⟩, p.continuous.subtype_mk _⟩
  let toB : C(X, B) :=
    ⟨fun x => ⟨q x, ⟨x,rfl⟩⟩, q.continuous.subtype_mk _⟩
  let fA : C(A, BallDomain) := ⟨Subtype.val,continuous_subtype_val⟩
  let fB : C(B, BallDomain) := ⟨Subtype.val,continuous_subtype_val⟩
  let gammaA : Path (toA x0) (toA x0) := gamma.map toA.continuous
  let gammaB : Path (toB x0) (toB x0) := gamma.map toB.continuous
  let alpha : C(LoopCircle,A) := closedLoopMap gammaA
  let beta : C(LoopCircle,B) := closedLoopMap gammaB
  have hAB : ∀ a b, (fA a).val ≠ (fB b).val := by
    intro a b hab
    rcases a.property with ⟨x,hx⟩
    rcases b.property with ⟨y,hy⟩
    apply hdisjoint x y
    rw [hx,hy]
    exact hab
  have hAlphaPhysical (s : LoopCircle) :
      fA (alpha s) = p (closedLoopMap gamma s) := by
    exact congrArg (fun a : A => a.val) (closedLoopMap_map gamma toA.continuous s)
  have hBetaPhysical (t : LoopCircle) :
      fB (beta t) = q (closedLoopMap gamma t) := by
    exact congrArg (fun b : B => b.val) (closedLoopMap_map gamma toB.continuous t)
  have hAlphaSphere : ∀ s, ‖(fA (alpha s)).val‖ = 1 := by
    intro s
    rw [hAlphaPhysical]
    rcases unitInterval_coe_surjective s with ⟨r,rfl⟩
    rw [closedLoopMap_apply]
    exact hpSphere r
  have hBetaSphere : ∀ t, ‖(fB (beta t)).val‖ = 1 := by
    intro t
    rw [hBetaPhysical]
    rcases unitInterval_coe_surjective t with ⟨r,rfl⟩
    rw [closedLoopMap_apply]
    exact hqSphere r
  obtain ⟨A2,hA2⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304CrossUniverseIntegralLoopFilling.cross_universe_integral_loop_has_actual_two_chain
      X A toA x0 gamma hgamma
  obtain ⟨B2,hB2⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304CrossUniverseIntegralLoopFilling.cross_universe_integral_loop_has_actual_two_chain
      X B toB x0 gamma hgamma
  have hA : boundary A 1 A2 = mapDegree 1 alpha literalCircleChain := by
    change ((chainComplexZ A).d 2 1).hom A2 =
      mapDegree 1 (closedLoopMap (gamma.map toA.continuous)) literalCircleChain
    exact hA2.trans (pathChainZ_eq_mapDegree_literalCircle (gamma.map toA.continuous))
  have hB : boundary B 1 B2 = mapDegree 1 beta literalCircleChain := by
    change ((chainComplexZ B).d 2 1).hom B2 =
      mapDegree 1 (closedLoopMap (gamma.map toB.continuous)) literalCircleChain
    exact hB2.trans (pathChainZ_eq_mapDegree_literalCircle (gamma.map toB.continuous))
  obtain ⟨G,hG,hGzero⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304SameBallIntegralGaussZero.sameBall_integral_gauss_zero
      A B fA fB hAB alpha beta hAlphaSphere hBetaSphere A2 B2 hA hB
  refine ⟨G,?_,hGzero⟩
  intro s t
  simpa only [hAlphaPhysical,hBetaPhysical] using hG s t

/-- Preserve ONE original raw5503 selection, shrink only its epsilon, and
supply the actual integral B-minus-A Gauss vanishing for every sphere-valued
zero loop in that same W0. No second NF factory is selected. -/
theorem ball_safe_packet_actual_original_w0_integral_gauss_zero :
∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w),
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Function.Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,E4) P.iSigma p)) ∧
        ∃ (nu : P.Sigma → E4) (J : P.Sigma → (E4 →L[ℝ] E4))
          (PsiReg : C(ULift.{u} {x : E4 // x ∉ P.K}, Circle)),
          Continuous J ∧
          ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ nu ∧
          (∀ p : P.Sigma,
            nu p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nu p‖ = 1) ∧
          (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 →
            ⟪P.iSigma p,nu p⟫_ℝ < 0) ∧
          ∃ hClosedK : IsClosed P.K,
            let O : TopologicalSpace.Opens E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
            ContMDiff 𝓘(ℝ,E4) (𝓡 1) ∞
              (fun x : O => PsiReg (ULift.up x)) ∧
            (∀ x : O,
              1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
            let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
              PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
            let W : Type u := ULift.{u} ↥S
            let incl : W → E4 := fun z => z.down.val
            ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
              letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
              ∃ hMW : IsManifold (𝓡∂ 3) ∞ W,
                letI : IsManifold (𝓡∂ 3) ∞ W := hMW
                ∃ (C0 : Set W) (hC0 : IsClopen C0),
                  let W0 : Type u := ↥C0
                  let incl0 : W0 → E4 := fun z => incl z.val
                  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                  ∃ hM0 : IsManifold (𝓡∂ 3) ∞ W0,
                    letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                    CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                    Topology.IsEmbedding incl0 ∧ (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                    ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0 ∧
                    (∀ z : W0, Function.Injective
                      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z)) ∧
                    ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                      {z : W0 | incl0 z ∈ P.K} ∧
                    ∃ bC : P.Sigma ≃ₜ
                        ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                      (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                    ∃ alpha0 : W0 → (E4 →L[ℝ] ℝ),
                      Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                      (∀ z : W0, (alpha0 z).comp
                        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0) ∧
                      (∀ p : P.Sigma, alpha0 (bC p).val (nu p) = 0) ∧
                      (∀ p : P.Sigma, 0 < alpha0 (bC p).val (J p (nu p))) ∧
                      (∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF) ∧
                      let n : W0 → E4 := fun z =>
                        (InnerProductSpace.toDual ℝ E4).symm (alpha0 z)
                      let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
                      let V : W0 → E4 := fun z => n z - a z • incl0 z
                      let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
                      let Wvec : W0 → E4 := fun z => kappa z • V z
                      let H : ℝ × W0 → E4 := fun q =>
                        (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
                          (incl0 q.2 + q.1 • Wvec q.2)
                      Continuous Wvec ∧ Continuous H ∧
                      (∀ z : W0, 0 < kappa z) ∧
                      (∀ z : W0, 0 < alpha0 z (Wvec z)) ∧
                      (∀ z : W0, H (0,z) = incl0 z) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖H (t,z)‖ ≤ 1) ∧
                      (∀ (t : ℝ) (z : W0), ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 →
                        ‖incl0 z‖ < 1 → ‖H (t,z)‖ < 1) ∧
                      (∀ z : W0, HasDerivAt (fun t : ℝ => H (t,z)) (Wvec z) 0) ∧
                      ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
                        (∀ t : ℝ, 0 < |t| → |t| < eps →
                          Disjoint (Set.range (fun z : W0 => H (t,z)))
                            (Set.range incl0)) ∧
                        (∀ p : ↥P.RF,
                          HasDerivAt
                            (fun t : ℝ => OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-t) p.val))
                            (rawV P p.val) 0 ∧
                          alpha0 (bC (P.jF (ULift.up p))).val (rawV P p.val) ≠ 0) ∧
                        (∀ t : ℝ, |t| < eps →
                          ∀ z : W0, H (t,z) ≠ north) ∧
                        ∀ (z0 : W0) (gamma : Path z0 z0),
                          loopClassZ gamma = 0 →
                          (∀ r : unitInterval, ‖incl0 (gamma r)‖ = 1) →
                          ∀ t : ℝ, 0 < |t| → |t| < eps →
                            ∃ G : C(Torus, Sphere2),
                              (∀ s r,
                                (G (s,r) : KnotHolonomy.Unknotting.SphereChart.E3) =
                                  ‖spatial (incl0 (closedLoopMap gamma r)) -
                                      spatial (H (t,closedLoopMap gamma s))‖⁻¹ •
                                    (spatial (incl0 (closedLoopMap gamma r)) -
                                      spatial (H (t,closedLoopMap gamma s)))) ∧
                              ((HnFunctorZ 2).map (TopCat.ofHom G)).hom
                                torus2ClassZ = 0 := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    epsSep,hSepPos,hSepOne,hSepDisjoint,hRaw⟩ :=
      KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality.ball_safe_packet_actual_original_rf_raw_transversality
        e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
    PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
  let W : Type u := ULift.{u} ↥S
  let incl : W → E4 := fun z => z.down.val
  letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
  letI : IsManifold (𝓡∂ 3) ∞ W := hMW
  let W0 : Type u := ↥C0
  let incl0 : W0 → E4 := fun z => incl z.val
  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
  letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
  letI : CompactSpace W0 := hCompact
  letI : PathConnectedSpace W0 := hPath
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ • (incl0 q.2 + q.1 • Wvec q.2)
  have hBase : ∀ z : W0, incl0 z ≠ north := by
    intro z hz
    have hSphere : ‖incl0 z‖ = 1 := by
      rw [hz]
      exact norm_north
    obtain ⟨p,hpRF,hpPoint⟩ := (hContact z).mp hSphere
    exact (original_packet_iF_ne_north P p) (hpPoint.trans hz)
  have hZeroNorth : ∀ z : W0, H (0,z) ≠ north := by
    intro z
    have hz : H (0,z) = incl0 z := hHZero z
    exact fun hn => hBase z (hz.symm.trans hn)
  obtain ⟨r,hr,hTube⟩ := compact_family_avoids_north H hH hZeroNorth
  let eps : ℝ := min epsSep r
  have hEpsPos : 0 < eps := lt_min hSepPos hr
  have hEpsOne : eps ≤ 1 := (min_le_left epsSep r).trans hSepOne
  have hSeparate : ∀ t : ℝ, 0 < |t| → |t| < eps →
      Disjoint (Set.range (fun z : W0 => H (t,z))) (Set.range incl0) := by
    intro t ht hteps
    exact hSepDisjoint t ht (lt_of_lt_of_le hteps (min_le_left epsSep r))
  have hNorth : ∀ t : ℝ, |t| < eps → ∀ z : W0, H (t,z) ≠ north := by
    intro t hteps z
    exact hTube t (lt_of_lt_of_le hteps (min_le_right epsSep r)) z
  have hGauss : ∀ (z0 : W0) (gamma : Path z0 z0),
      loopClassZ gamma = 0 →
      (∀ r : unitInterval, ‖incl0 (gamma r)‖ = 1) →
      ∀ t : ℝ, 0 < |t| → |t| < eps →
        ∃ G : C(Torus,Sphere2),
          (∀ s r, (G (s,r) : KnotHolonomy.Unknotting.SphereChart.E3) =
            ‖spatial (incl0 (closedLoopMap gamma r)) -
                spatial (H (t,closedLoopMap gamma s))‖⁻¹ •
              (spatial (incl0 (closedLoopMap gamma r)) -
                spatial (H (t,closedLoopMap gamma s)))) ∧
          ((HnFunctorZ 2).map (TopCat.ofHom G)).hom torus2ClassZ = 0 := by
    intro z0 gamma hgamma hSphere t ht hteps
    have htOne : |t| ≤ 1 := (le_of_lt hteps).trans hEpsOne
    let p : C(W0,BallDomain) :=
      ⟨fun z => ⟨H (t,z), ⟨by
          simpa only [Metric.mem_closedBall,dist_zero_right] using hHBall t z htOne,
        hNorth t hteps z⟩⟩,
        (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    let q : C(W0,BallDomain) :=
      ⟨fun z => ⟨incl0 z, ⟨by
          simpa only [Metric.mem_closedBall,dist_zero_right] using hBall z,
        hBase z⟩⟩,
        hEmbedding.continuous.subtype_mk _⟩
    have hpq : ∀ x y : W0, (p x).val ≠ (q y).val := by
      intro x y hxy
      exact (Set.disjoint_left.mp (hSeparate t ht hteps))
        (show H (t,x) ∈ Set.range (fun z : W0 => H (t,z)) from ⟨x,rfl⟩)
        (show H (t,x) ∈ Set.range incl0 from ⟨y,hxy.symm⟩)
    have hpSphere : ∀ r : unitInterval, ‖(p (gamma r)).val‖ = 1 := by
      intro r
      exact hHSphere t (gamma r) (hSphere r)
    have hqSphere : ∀ r : unitInterval, ‖(q (gamma r)).val‖ = 1 := by
      intro r
      exact hSphere r
    have hCompare := same_physical_image_gauss_zero_of_zero_loop
      W0 p q hpq z0 gamma hgamma hpSphere hqSphere
    simpa only [p,q,ContinuousMap.coe_mk] using hCompare
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  exact ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,hEpsPos,hEpsOne,hSeparate,hRaw,hNorth,hGauss⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalW0IntegralGaussZero

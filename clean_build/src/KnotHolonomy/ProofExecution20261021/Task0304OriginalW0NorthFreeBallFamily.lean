import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily
import KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! A single original-P separated-family consumer on the same physical W0.
The original tuple and normalized H are retained. Only the common separation
interval is shortened so that every point of H also avoids the fixed north pole,
including time zero. Native execution waits for Root gate and registration. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily
open KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
  (north norm_north embedding_ne_north)

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily

/-- The retained physical surface is the actual bare-chart final embedding. -/
private theorem original_packet_iF_ne_north
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w)
    (p : P.SF.core.carrier) : P.iF p ≠ north := by
  letI :=
    KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveChartedSpace m hm
  letI :=
    KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positive_isManifold m hm
  change
    (KnotHolonomy.Geometry.OrientedSphereChart.embedding
      ((KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveRawStrongEmbedding
        m hm) p) : E4) ≠ north
  exact embedding_ne_north
    ((KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveRawStrongEmbedding
      m hm) p)

/-- Compactness turns joint continuity and actual time-zero avoidance into
one common interval. No derivative or quantitative remainder is used. -/
private theorem compact_family_avoids_north
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (H : ℝ × X → E4) (hH : Continuous H)
    (h0 : ∀ z : X, H (0,z) ≠ north) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → ∀ z : X, H (t,z) ≠ north := by
  have hnear :
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ∀ z ∈ (Set.univ : Set X), H (t,z) ≠ north := by
    apply IsCompact.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (K := (Set.univ : Set X))
      (P := fun t z => H (t,z) ≠ north) isCompact_univ
    intro z _
    exact hH.continuousAt.eventually_ne (h0 z)
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨r, hr, ?_⟩
  intro t ht z
  apply hbound ?_ z (Set.mem_univ z)
  simpa only [Real.dist_eq, sub_zero] using ht

/-- One separated factory retains the original full tuple and H, with one
common interval for both same-W0 separation and north avoidance. -/
theorem ball_safe_packet_actual_original_w0_north_free_ball_family :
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
                        ∀ t : ℝ, |t| < eps →
                          ∀ z : W0, H (t,z) ≠ north := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,hSep⟩ :=
      ball_safe_packet_actual_original_w0_separated_ball_family e c m hm h2 w P
  let : ChartedSpace Plane P.Sigma := cSigma
  let : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
    PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
  let W : Type u := ULift.{u} ↥S
  let incl : W → E4 := fun z => z.down.val
  let : ChartedSpace (EuclideanHalfSpace 3) W := csW
  let : IsManifold (𝓡∂ 3) ∞ W := hMW
  let W0 : Type u := ↥C0
  let incl0 : W0 → E4 := fun z => incl z.val
  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
  let : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
  let : IsManifold (𝓡∂ 3) ∞ W0 := hM0
  let : CompactSpace W0 := hCompact
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  have hBase : ∀ z : W0, incl0 z ≠ north := by
    intro z hz
    have hSphere : ‖incl0 z‖ = 1 := by
      rw [hz]
      exact norm_north
    obtain ⟨p, hpRF, hpPoint⟩ := (hContact z).mp hSphere
    exact (original_packet_iF_ne_north P p) (hpPoint.trans hz)
  have hZeroNorth : ∀ z : W0, H (0,z) ≠ north := by
    intro z
    have hz : H (0,z) = incl0 z := hHZero z
    exact fun hn => hBase z (hz.symm.trans hn)
  obtain ⟨r, hr, hTube⟩ := compact_family_avoids_north H hH hZeroNorth
  obtain ⟨epsSep, hSepPos, hSepOne, hSepDisjoint⟩ := hSep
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
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  exact ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,hEpsPos,hEpsOne,hSeparate,hNorth⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily

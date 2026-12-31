import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus
import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0IntegralGaussZero
import KnotHolonomy.ProofExecution20261021.Task0304BallAnnulusIntegralGaussZero
import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily
import KnotHolonomy.ProofExecution20261020.Task0303FinalPairing
import Batteries.Tactic.OpenPrivate

/-! One original annulus family and its actual retained integral kernel.
The actual RF-to-W0 map is returned with its complete pointwise binding.
The Gauss convention remains SECOND unshifted minus FIRST negative raw time. -/
noncomputable section
open CategoryTheory Set Function
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalRFKernelSelfPairZero
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle (torus2ClassZ)
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
  (E3 Torus Sphere2 LoopCircle closedLoopMap closedLoopMap_map
    positiveGaussSize positiveGaussSize_mem r3ToE3 r3ToE3_apply)
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality (rawV)
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus
  (ball_safe_packet_actual_original_rf_negative_annulus)
open KnotHolonomy.ProofExecution20261021.Task0304OriginalW0IntegralGaussZero
  (same_physical_image_gauss_zero_of_zero_loop)
open KnotHolonomy.ProofExecution20261021.Task0304BallAnnulusIntegralGaussZero
  (ball_annulus_integral_gauss_zero)
open KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates
  (BallDomain spatial north norm_north spatial_embedding)
open KnotHolonomy.ProofExecution20261020.Task0303ActualPairing
  (actualLoopGaussMap actualLoopGaussMap_isActual isActualLoopGaussMap_unique
    actualLoopGaussMap_coordinate_size_independent)
open private original_packet_iF_ne_north compact_family_avoids_north from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalW0NorthFreeBallFamily

private theorem rf_physical_map_defeq
    {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
    {w : ClassicalSliceWitness.{u} (targetKnot m)}
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    P.iF p = OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val := rfl

private theorem bare_spatial_recovery (x : Fin 3 → ℝ) :
    spatial (OrientedSphereChart.ambientMap x) = r3ToE3 x := by
  exact (spatial_embedding x).trans (r3ToE3_apply x).symm

private theorem same_original_rf_kernel_self_pair_zero
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (W0 : Type u) [TopologicalSpace W0] [CompactSpace W0] [PathConnectedSpace W0]
    (incl0 : W0 → E4) (hEmbedding : Topology.IsEmbedding incl0)
    (hBall : ∀ z : W0, ‖incl0 z‖ ≤ 1)
    (bRF : C(↥P.RF,W0))
    (hRFphys : ∀ p : ↥P.RF, incl0 (bRF p) = P.iF p.val)
    (hContact : ∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF)
    (alpha : W0 → (E4 →L[ℝ] ℝ))
    (H : ℝ × W0 → E4) (hH : Continuous H)
    (hHZero : ∀ z : W0, H (0,z) = incl0 z)
    (hHBall : ∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖H (t,z)‖ ≤ 1)
    (hHSphere : ∀ (t : ℝ) (z : W0), ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1)
    (hSeparate : ∀ t : ℝ, 0 < |t| → |t| < eps →
      Disjoint (Set.range (fun z : W0 => H (t,z))) (Set.range incl0))
    (hAnnulus : ∀ (p0 : ↥P.RF) (γ : Path p0 p0) (R : ℝ), 0 < R →
      let g : C(LoopCircle,↥P.RF) := closedLoopMap γ
      let zγ : LoopCircle → W0 := fun θ => bRF (g θ)
      let N : ℝ × LoopCircle → E4 := fun q => OrientedSphereChart.ambientMap
        (TargetSeifertPairing.rawNormalOffset m hm (-q.1) (g q.2).val)
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (∀ θ : LoopCircle, 0 < σ * alpha (zγ θ) (rawV P (g θ).val)) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ eps ∧ δ ≤ R ∧
          ∀ t : ℝ, 0 < t → t < δ →
            let U : unitInterval × LoopCircle → E4 := fun q =>
              (1 - (q.1 : ℝ)) • H (σ * t,zγ q.2) + (q.1 : ℝ) • N (t,q.2)
            let A : unitInterval × LoopCircle → E4 := fun q => ‖U q‖⁻¹ • U q
            Continuous A ∧ (∀ q, U q ≠ 0) ∧
              (∀ θ, A (0,θ) = H (σ * t,zγ θ)) ∧
              (∀ θ, A (1,θ) = N (t,θ)) ∧
              (∀ q, ‖A q‖ = 1 ∧ A q ≠ north) ∧
              Disjoint (Set.range A) (Set.range incl0)) :
    ∀ (p0 : ↥P.RF) (γ : Path p0 p0),
      loopClassZ (γ.map bRF.continuous) = 0 →
      gaussBilinearForm m hm
        (loopClassZ (γ.map continuous_subtype_val))
        (loopClassZ (γ.map continuous_subtype_val)) = 0 := by
  classical
  have hRFsphere : ∀ p : ↥P.RF, ‖incl0 (bRF p)‖ = 1 := by
    intro p
    exact (hContact (bRF p)).mpr ⟨p.val,p.property,(hRFphys p).symm⟩
  have hBase : ∀ z : W0, incl0 z ≠ north := by
    intro z hz
    have hzSphere : ‖incl0 z‖ = 1 := by
      rw [hz]
      exact norm_north
    obtain ⟨p,hpRF,hpPoint⟩ := (hContact z).mp hzSphere
    exact (original_packet_iF_ne_north P p) (hpPoint.trans hz)
  have hZeroNorth : ∀ z : W0, H (0,z) ≠ north := by
    intro z
    rw [hHZero z]
    exact hBase z
  obtain ⟨rNorth,hrNorth,hNorth⟩ := compact_family_avoids_north H hH hZeroNorth
  intro p0 γ hKernel
  let g : C(LoopCircle,↥P.RF) := closedLoopMap γ
  let zγ : LoopCircle → W0 := fun θ => bRF (g θ)
  let N : ℝ × LoopCircle → E4 := fun q => OrientedSphereChart.ambientMap
    (TargetSeifertPairing.rawNormalOffset m hm (-q.1) (g q.2).val)
  let γW : Path (bRF p0) (bRF p0) := γ.map bRF.continuous
  let α : Path (p0.val : PositiveCarrier m hm) p0.val :=
    γ.map continuous_subtype_val
  have hClock : ∀ θ : LoopCircle, closedLoopMap γW θ = zγ θ := by
    intro θ
    exact closedLoopMap_map γ bRF.continuous θ
  have hAlphaClock : ∀ θ : LoopCircle, closedLoopMap α θ = (g θ).val := by
    intro θ
    exact closedLoopMap_map γ continuous_subtype_val θ
  let R : ℝ := min rNorth (TargetPushOffSeparation.separationWidth m hm)
  have hR : 0 < R := lt_min hrNorth (TargetPushOffSeparation.separationWidth_pos m hm)
  obtain ⟨σ,hσ,hSign,δ,hδ,hδε,hδR,hAnn⟩ := hAnnulus p0 γ R hR
  have hσabs : |σ| = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  let τ : ℝ := δ / 2
  have hτ : 0 < τ := div_pos hδ (by norm_num)
  have hτδ : τ < δ := by dsimp [τ]; linarith
  have hτε : τ < eps := lt_of_lt_of_le hτδ hδε
  have hτR : τ < R := lt_of_lt_of_le hτδ hδR
  have hτNorth : τ < rNorth := lt_of_lt_of_le hτR (min_le_left _ _)
  have hτWidth : τ < TargetPushOffSeparation.separationWidth m hm :=
    lt_of_lt_of_le hτR (min_le_right _ _)
  have hτAllowed : τ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨hτ,hτWidth⟩
  have hSignedAbs : |σ * τ| = τ := by rw [abs_mul,hσabs,one_mul,abs_of_pos hτ]
  have hSignedPos : 0 < |σ * τ| := hSignedAbs.symm ▸ hτ
  have hSignedEps : |σ * τ| < eps := hSignedAbs.symm ▸ hτε
  have hSignedOne : |σ * τ| ≤ 1 := hSignedEps.le.trans hepsOne
  have hSignedNorth : |σ * τ| < rNorth := hSignedAbs.symm ▸ hτNorth
  let pW : C(W0,BallDomain) :=
    ⟨fun z => ⟨H (σ * τ,z), ⟨by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hHBall (σ * τ) z hSignedOne,
      hNorth (σ * τ) hSignedNorth z⟩⟩,
      (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let qW : C(W0,BallDomain) :=
    ⟨fun z => ⟨incl0 z, ⟨by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hBall z,
      hBase z⟩⟩,hEmbedding.continuous.subtype_mk _⟩
  have hpq : ∀ x y : W0, (pW x).val ≠ (qW y).val := by
    intro x y hxy
    exact (Set.disjoint_left.mp (hSeparate (σ * τ) hSignedPos hSignedEps))
      ⟨x,rfl⟩ ⟨y,hxy.symm⟩
  have hpSphere : ∀ r : unitInterval, ‖(pW (γW r)).val‖ = 1 := by
    intro r
    exact hHSphere (σ * τ) (bRF (γ r)) (hRFsphere (γ r))
  have hqSphere : ∀ r : unitInterval, ‖(qW (γW r)).val‖ = 1 := by
    intro r
    exact hRFsphere (γ r)
  obtain ⟨G0,hG0,hG0zero⟩ := same_physical_image_gauss_zero_of_zero_loop
    W0 pW qW hpq (bRF p0) γW hKernel hpSphere hqSphere
  let U : unitInterval × LoopCircle → E4 := fun q =>
    (1 - (q.1 : ℝ)) • H (σ * τ,zγ q.2) + (q.1 : ℝ) • N (τ,q.2)
  let Araw : unitInterval × LoopCircle → E4 := fun q => ‖U q‖⁻¹ • U q
  obtain ⟨hAcont,hUne,hA0,hA1,hAunit,hAdisjoint⟩ := hAnn τ hτ hτδ
  have hA0raw : ∀ θ : LoopCircle, Araw (0,θ) = H (σ * τ,zγ θ) := by
    intro θ
    exact hA0 θ
  have hA1raw : ∀ θ : LoopCircle, Araw (1,θ) = N (τ,θ) := by
    intro θ
    exact hA1 θ
  let A : C(unitInterval × LoopCircle,BallDomain) :=
    ⟨fun q => ⟨Araw q,⟨by
        simpa only [Metric.mem_closedBall,dist_zero_right] using (hAunit q).1.le,
      (hAunit q).2⟩⟩,hAcont.subtype_mk _⟩
  let B : C(LoopCircle,BallDomain) := qW.comp (closedLoopMap γW)
  have hUnitA : ∀ q, ‖(A q).val‖ = 1 := fun q => (hAunit q).1
  have hUnitB : ∀ θ, ‖(B θ).val‖ = 1 := by
    intro θ
    change ‖incl0 (closedLoopMap γW θ)‖ = 1
    rw [hClock θ]
    exact hRFsphere (g θ)
  have hAB : ∀ q θ, (A q).val ≠ (B θ).val := by
    intro q θ heq
    exact (Set.disjoint_left.mp hAdisjoint) ⟨q,rfl⟩
      ⟨closedLoopMap γW θ,heq.symm⟩
  have hG0A : ∀ s r, (G0 (s,r) : KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.E3) =
      ‖spatial (B r).val - spatial (A (0,s)).val‖⁻¹ •
        (spatial (B r).val - spatial (A (0,s)).val) := by
    intro s r
    simpa only [A,B,pW,qW,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      hA0raw,hClock] using hG0 s r
  obtain ⟨G1,hG1,hG1zero⟩ :=
    ball_annulus_integral_gauss_zero A B hUnitA hUnitB hAB G0 hG0A hG0zero
  have hBspatial : ∀ θ, spatial (B θ).val =
      r3ToE3 ((closedLoopMap α θ : PositiveCarrier m hm).val) := by
    intro θ
    change spatial (incl0 (closedLoopMap γW θ)) = _
    rw [hClock θ,hAlphaClock θ]
    change spatial (incl0 (bRF (g θ))) = _
    rw [hRFphys (g θ),rf_physical_map_defeq]
    exact bare_spatial_recovery _
  have hNspatial : ∀ θ, spatial (N (τ,θ)) =
      r3ToE3 (TargetSeifertPairing.rawNormalOffset m hm (-τ) (closedLoopMap α θ)) := by
    intro θ
    rw [hAlphaClock θ]
    exact bare_spatial_recovery _
  have hActualG1 : IsActualLoopGaussMap m hm α α τ G1 := by
    intro q
    rcases q with ⟨s,r⟩
    have h := hG1 s r
    change (G1 (s,r) : KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.E3) =
      ‖spatial (B r).val - spatial (Araw (1,s))‖⁻¹ •
        (spatial (B r).val - spatial (Araw (1,s))) at h
    rw [hA1raw s,hBspatial r,hNspatial s] at h
    exact h
  have hG1eq : G1 = actualLoopGaussMap m hm α α τ hτAllowed :=
    isActualLoopGaussMap_unique m hm α α τ hActualG1
      (actualLoopGaussMap_isActual m hm α α τ hτAllowed)
  have hTauZero :
      ((HnFunctorZ 2).map (TopCat.ofHom
        (actualLoopGaussMap m hm α α τ hτAllowed))).hom torus2ClassZ = 0 := by
    rw [← hG1eq]
    exact hG1zero
  have hTauCoordinate : gaussCoordinate (actualLoopGaussMap m hm α α τ hτAllowed) = 0 := by
    unfold gaussCoordinate
    rw [hTauZero,map_zero]
  let εfixed : ℝ := positiveGaussSize m hm
  have hFixedAllowed : εfixed ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    positiveGaussSize_mem m hm
  have hFixedCoordinate :
      gaussCoordinate (actualLoopGaussMap m hm α α εfixed hFixedAllowed) = 0 :=
    (actualLoopGaussMap_coordinate_size_independent m hm α α τ εfixed
      hτAllowed hFixedAllowed).symm.trans hTauCoordinate
  obtain ⟨Gpair,hGpair,hPair⟩ :=
    KnotHolonomy.ProofExecution20261020.Task0303FinalPairing.actualSeifertPairing.2.1
      m hm h2 p0.val p0.val α α εfixed hFixedAllowed
  have hPairMap : Gpair = actualLoopGaussMap m hm α α εfixed hFixedAllowed :=
    isActualLoopGaussMap_unique m hm α α εfixed hGpair
      (actualLoopGaussMap_isActual m hm α α εfixed hFixedAllowed)
  rw [hPairMap] at hPair
  exact hPair.trans hFixedCoordinate


/-- Preserve the whole original annulus selection and annihilate the original
integer self-pairing of every loop in the kernel of its exact RF-to-W0 map. -/
theorem ball_safe_packet_actual_original_rf_kernel_self_pair_zero :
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
                        (∀ (p0 : ↥P.RF) (γ : Path p0 p0) (R : ℝ), 0 < R →
                          let g : C(AddCircle (1 : ℝ), ↥P.RF) :=
                            KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.closedLoopMap γ
                          let zγ : AddCircle (1 : ℝ) → W0 := fun θ =>
                            (bC (P.jF (ULift.up (g θ)))).val
                          let N : ℝ × AddCircle (1 : ℝ) → E4 := fun q =>
                            OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-q.1) (g q.2).val)
                          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
                            (∀ θ : AddCircle (1 : ℝ),
                              0 < σ * alpha0 (zγ θ) (rawV P (g θ).val)) ∧
                            ∃ δ : ℝ, 0 < δ ∧ δ ≤ eps ∧
                              δ ≤ R ∧
                              ∀ t : ℝ, 0 < t → t < δ →
                                let U : unitInterval × AddCircle (1 : ℝ) → E4 := fun q =>
                                  (1 - (q.1 : ℝ)) • H (σ * t, zγ q.2) +
                                    (q.1 : ℝ) • N (t, q.2)
                                let A : unitInterval × AddCircle (1 : ℝ) → E4 := fun q =>
                                  ‖U q‖⁻¹ • U q
                                Continuous A ∧ (∀ q, U q ≠ 0) ∧
                                (∀ θ, A (0, θ) = H (σ * t, zγ θ)) ∧
                                (∀ θ, A (1, θ) = N (t, θ)) ∧
                                (∀ q, ‖A q‖ = 1 ∧ A q ≠
                                  KnotHolonomy.ProofExecution20261021.Task0304BallHalfSpaceCoordinates.north) ∧
                                Disjoint (Set.range A) (Set.range incl0))
                        ∧ ∃ bRF : C(↥P.RF, W0),
                          (∀ p : ↥P.RF,
                            bRF p = (bC (P.jF (ULift.up p))).val) ∧
                          (∀ (p0 : ↥P.RF) (γ : Path p0 p0),
                            loopClassZ (γ.map bRF.continuous) = 0 →
                            gaussBilinearForm m hm
                              (loopClassZ (γ.map continuous_subtype_val))
                              (loopClassZ (γ.map continuous_subtype_val)) = 0) := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,hRaw,hAnnulus⟩ :=
      ball_safe_packet_actual_original_rf_negative_annulus e c m hm h2 w P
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
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  have hiRF : Continuous (fun p : ↥P.RF => P.iF p.val) := by
    have hc : Continuous (fun p : ↥P.RF => (p.val : PositiveCarrier m hm).val) :=
      continuous_subtype_val.comp continuous_subtype_val
    simpa only [rf_physical_map_defeq,Function.comp_def] using!
      OrientedSphereChart.ambientMap_contDiff.continuous.comp hc
  have hbRF : Continuous (fun p : ↥P.RF =>
      (bC (P.jF (ULift.up p))).val) := by
    apply hEmbedding.continuous_iff.mpr
    have hEq : (fun p : ↥P.RF => incl0 (bC (P.jF (ULift.up p))).val) =
        (fun p : ↥P.RF => P.iF p.val) := by
      funext p
      exact hPhysical (P.jF (ULift.up p))
    change Continuous (fun p : ↥P.RF => incl0 (bC (P.jF (ULift.up p))).val)
    rw [hEq]
    exact hiRF
  let bRF : C(↥P.RF,W0) := ⟨fun p => (bC (P.jF (ULift.up p))).val,hbRF⟩
  have hRFphys : ∀ p : ↥P.RF, incl0 (bRF p) = P.iF p.val := by
    intro p
    exact hPhysical (P.jF (ULift.up p))
  have hKernelSelf := same_original_rf_kernel_self_pair_zero m hm h2 w P W0
    incl0 hEmbedding hBall bRF hRFphys hContact alpha H hH hHZero hHBall hHSphere
    eps heps hepsOne hSeparate hAnnulus
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  refine ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,hRaw,hAnnulus,bRF,?_,hKernelSelf⟩
  intro p
  rfl

end KnotHolonomy.ProofExecution20261021.Task0304OriginalRFKernelSelfPairZero

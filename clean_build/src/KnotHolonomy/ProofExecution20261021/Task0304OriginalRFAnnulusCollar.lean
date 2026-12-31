import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus
import KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary
import KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
import Batteries.Tactic.OpenPrivate

/-! One actual M619 choice retains the full original annulus and its actual
open collar on the same W0. This is a source-only draft until Root registration
and strict verification. All analytic helpers consume this single selected tuple;
no other public existential factory is selected or identified with it. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter
open scoped _root_.Topology Manifold ContDiff InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality (rawV)
open KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant
  (compact_transverse_secant)
open private actual_positive_page_collar
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
open private m660_gamma_from_actual_positive_page_collar
  m660_smoothWithin_from_actual_ambient_recovery
  m660_smoothWithin_lift_to_open
  m660_physical_derivative_of_smooth_curve
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary
open private projected_riesz_positive scaled_time_factor normalized_family_continuous
  normalized_scaled_curve_ball normalized_curve_derivative
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalW0BallPreservingFamily
open private normalized_compact_family_separated
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily
open private packet_cut_and_inclusion
  from KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
open private negative_offset_hasDerivAt
  actual_rf_secant_annihilates_original_physical_derivative
  actual_raw_nonzero_from_annihilation
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality
open private rawNegativeN rawNegativeD continuous_rawNegativeN continuous_rawNegativeD
  rawNegativeN_hasDerivAt rawNegativeD_zero rawV_continuous continuous_nonzero_sign
  uniform_time_remainder normalized_signed_remainder collision_normalized_annulus
  rf_physical_map_defeq
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalRFNegativeAnnulus

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalRFAnnulusCollar

private abbrev LoopCircle := AddCircle (1 : ℝ)

/--
Transport the literal half of the actual page collar into the already selected
component. Gamma is used only to prove component membership and the exact
boundary value; all homeomorphism and continuity data come from Cpage.
-/
private theorem half_collar_from_actual_page_and_gamma
    {X : Type u} [TopologicalSpace X]
    (S Usigma : Set E4) (i nu : X → E4)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (Cpage : (X × ↥(Set.Ico (0 : ℝ) sigma)) ≃ₜ
      {x : ↥S // x.val ∈ Usigma})
    (hCpage : ∀ pr, (Cpage pr).val.val = i pr.1 + pr.2.val • nu pr.1)
    (hCollarOpen : IsOpen {x : ↥S | x.val ∈ Usigma})
    (C0 : Set (ULift.{u} ↥S))
    (bC : X → ↥C0)
    (Gamma : X × ℝ → ↥C0)
    (hGammaZero : ∀ p : X, Gamma (p, 0) = bC p)
    (hGammaPhysical : ∀ (p : X) (r : ℝ), 0 ≤ r → r < sigma / 2 →
      (Gamma (p, r)).val.down.val = i p + r • nu p)
    (incl0 : ↥C0 → E4)
    (hincl0 : ∀ q, incl0 q = q.val.down.val) :
    ∃ (Vc : TopologicalSpace.Opens ↥C0)
      (Ccol : (X × ↥(Set.Ico (0 : ℝ) (sigma / 2))) ≃ₜ ↥Vc),
      (∀ pr, (Ccol pr).val = Gamma (pr.1, pr.2.val)) ∧
      (∀ p : X,
        (Ccol (p, ⟨0, le_rfl, half_pos hsigma⟩)).val = bC p) ∧
      (∀ pr, incl0 (Ccol pr).val = i pr.1 + pr.2.val • nu pr.1) := by
  classical
  let rho : ℝ := sigma / 2
  have hrho : 0 < rho := half_pos hsigma
  have hrhosigma : rho ≤ sigma := by dsimp [rho]; linarith
  let Bsigma := X × ↥(Set.Ico (0 : ℝ) sigma)
  let Brho := X × ↥(Set.Ico (0 : ℝ) rho)
  let V := {x : ↥S // x.val ∈ Usigma}
  let embed : Brho → Bsigma := fun pr =>
    (pr.1, ⟨pr.2.val, pr.2.property.1, pr.2.property.2.trans_le hrhosigma⟩)
  have hEmbed : Continuous embed :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let Bsmall : Set Bsigma := {pr | pr.2.val < rho}
  have hBsmall : IsOpen Bsmall :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
  let Uhalf : Set ↥S := Subtype.val '' (Cpage '' Bsmall)
  have hUhalf : IsOpen Uhalf :=
    hCollarOpen.isOpenMap_subtype_val _ (Cpage.isOpenMap _ hBsmall)
  let Vc : TopologicalSpace.Opens ↥C0 :=
    ⟨{q : ↥C0 | q.val.down ∈ Uhalf},
      hUhalf.preimage (continuous_uliftDown.comp continuous_subtype_val)⟩
  let liftCollar : Brho → ULift.{u} ↥S :=
    fun pr => ULift.up (Cpage (embed pr)).val
  have hLiftCollar : Continuous liftCollar :=
    continuous_uliftUp.comp
      (continuous_subtype_val.comp (Cpage.continuous.comp hEmbed))
  have hLiftEqGamma : ∀ pr : Brho,
      liftCollar pr = (Gamma (pr.1, pr.2.val)).val := by
    intro pr
    apply ULift.ext
    apply Subtype.ext
    change (Cpage (embed pr)).val.val = (Gamma (pr.1, pr.2.val)).val.down.val
    calc
      _ = i pr.1 + pr.2.val • nu pr.1 := hCpage (embed pr)
      _ = _ := (hGammaPhysical pr.1 pr.2.val pr.2.property.1 pr.2.property.2).symm
  have hLiftInC0 : ∀ pr : Brho, liftCollar pr ∈ C0 := by
    intro pr
    rw [hLiftEqGamma pr]
    exact (Gamma (pr.1, pr.2.val)).property
  have hLiftInImage : ∀ pr : Brho, (liftCollar pr).down ∈ Uhalf := by
    intro pr
    refine ⟨Cpage (embed pr), ?_, rfl⟩
    exact ⟨embed pr, pr.2.property.2, rfl⟩
  let F : Brho → ↥Vc := fun pr =>
    ⟨⟨liftCollar pr, hLiftInC0 pr⟩, hLiftInImage pr⟩
  have hF : Continuous F :=
    (hLiftCollar.subtype_mk _).subtype_mk _
  let intoV : ↥Vc → V := fun y =>
    ⟨y.val.val.down, by
      rcases y.property with ⟨w, hw, he⟩
      exact he ▸ w.property⟩
  have hIntoV : Continuous intoV :=
    (continuous_uliftDown.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let coords : ↥Vc → Bsigma := Cpage.symm ∘ intoV
  have hCoords : Continuous coords := Cpage.symm.continuous.comp hIntoV
  have hCoordsSmall : ∀ y : ↥Vc, (coords y).2.val < rho := by
    intro y
    rcases y.property with ⟨w, ⟨pr, hpr, hCpr⟩, hw⟩
    have heq : intoV y = Cpage pr := by
      apply Subtype.ext
      exact hw.symm.trans (congrArg Subtype.val hCpr).symm
    have hcoordEq : coords y = pr := by
      change Cpage.symm (intoV y) = pr
      rw [heq, Cpage.symm_apply_apply]
    change pr.2.val < rho at hpr
    simpa only [hcoordEq] using hpr
  let G : ↥Vc → Brho := fun y =>
    ((coords y).1,
      ⟨(coords y).2.val, (coords y).2.property.1, hCoordsSmall y⟩)
  have hG : Continuous G :=
    hCoords.fst.prodMk
      ((continuous_subtype_val.comp hCoords.snd).subtype_mk _)
  have hIntoF : ∀ pr : Brho, intoV (F pr) = Cpage (embed pr) := by
    intro pr
    apply Subtype.ext
    rfl
  have hCoordsF : ∀ pr : Brho, coords (F pr) = embed pr := by
    intro pr
    change Cpage.symm (intoV (F pr)) = embed pr
    rw [hIntoF, Cpage.symm_apply_apply]
  have hGF : ∀ pr : Brho, G (F pr) = pr := by
    intro pr
    apply Prod.ext
    · change (coords (F pr)).1 = pr.1
      rw [hCoordsF]
    · apply Subtype.ext
      change (coords (F pr)).2.val = pr.2.val
      rw [hCoordsF]
  have hEmbedG : ∀ y : ↥Vc, embed (G y) = coords y := by
    intro y
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  have hFG : ∀ y : ↥Vc, F (G y) = y := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    apply ULift.ext
    change (Cpage (embed (G y))).val = y.val.val.down
    rw [hEmbedG]
    exact congrArg Subtype.val (Cpage.apply_symm_apply (intoV y))
  let Ccol : Brho ≃ₜ ↥Vc :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hF
      continuous_invFun := hG }
  have hSameGamma : ∀ pr : Brho, (Ccol pr).val = Gamma (pr.1, pr.2.val) := by
    intro pr
    apply Subtype.ext
    exact hLiftEqGamma pr
  refine ⟨Vc, Ccol, hSameGamma, ?_, ?_⟩
  · intro p
    exact (hSameGamma (p, ⟨0, le_rfl, hrho⟩)).trans (hGammaZero p)
  · intro pr
    rw [hSameGamma, hincl0]
    exact hGammaPhysical pr.1 pr.2.val pr.2.property.1 pr.2.property.2

/-- Elementary half-collar complement facts on the same compact carrier. -/
private theorem literal_half_collar_core_facts
    {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (A : Set Y) (b : X ≃ₜ ↥A) (p0 : X)
    (rho : ℝ) (hrho : 0 < rho) (Vc : TopologicalSpace.Opens Y)
    (Ccol : (X × ↥(Set.Ico (0 : ℝ) rho)) ≃ₜ ↥Vc)
    (hzero : ∀ p : X, (Ccol (p, ⟨0, le_rfl, hrho⟩)).val = (b p).val) :
    let Ua : Set Y :=
      (fun z : X × ↥(Set.Ico (0 : ℝ) rho) => (Ccol z).val) ''
        {z | z.2.val < rho / 2}
    let Kcore : Set Y := Uaᶜ
    let rHalf : ↥(Set.Ico (0 : ℝ) rho) :=
      ⟨rho / 2, by constructor <;> linarith⟩
    let q : Y := (Ccol (p0, rHalf)).val
    IsOpen Ua ∧ IsCompact Kcore ∧ A ⊆ Ua ∧ q ∈ Kcore ∧ q ∉ A := by
  let Ua : Set Y :=
    (fun z : X × ↥(Set.Ico (0 : ℝ) rho) => (Ccol z).val) ''
      {z | z.2.val < rho / 2}
  let Kcore : Set Y := Uaᶜ
  let rZero : ↥(Set.Ico (0 : ℝ) rho) := ⟨0, le_rfl, hrho⟩
  let rHalf : ↥(Set.Ico (0 : ℝ) rho) :=
    ⟨rho / 2, by constructor <;> linarith⟩
  let q : Y := (Ccol (p0, rHalf)).val
  change IsOpen Ua ∧ IsCompact Kcore ∧ A ⊆ Ua ∧ q ∈ Kcore ∧ q ∉ A
  have hS : IsOpen {z : X × ↥(Set.Ico (0 : ℝ) rho) | z.2.val < rho / 2} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hUa : IsOpen Ua := by
    exact (Vc.isOpen.isOpenMap_subtype_val.comp Ccol.isOpenMap) _ hS
  have hKcore : IsCompact Kcore := hUa.isClosed_compl.isCompact
  have hA : A ⊆ Ua := by
    intro a ha
    obtain ⟨p, hp⟩ := b.surjective ⟨a, ha⟩
    refine ⟨(p, rZero), ?_, ?_⟩
    · change (0 : ℝ) < rho / 2
      linarith
    · calc
        (Ccol (p, rZero)).val = (b p).val := hzero p
        _ = a := congrArg Subtype.val hp
  have hqKcore : q ∈ Kcore := by
    intro hq
    obtain ⟨z, hz, hzq⟩ := hq
    have hcol : Ccol z = Ccol (p0, rHalf) := by
      apply Subtype.ext
      exact hzq
    have hpair : z = (p0, rHalf) := Ccol.injective hcol
    have hcoord : z.2.val = rho / 2 :=
      congrArg (fun pr : X × ↥(Set.Ico (0 : ℝ) rho) => pr.2.val) hpair
    have hzlt : z.2.val < rho / 2 := hz
    rw [hcoord] at hzlt
    exact (lt_irrefl (rho / 2)) hzlt
  have hqA : q ∉ A := by
    intro hq
    obtain ⟨p, hp⟩ := b.surjective ⟨q, hq⟩
    have hcol : Ccol (p, rZero) = Ccol (p0, rHalf) := by
      apply Subtype.ext
      calc
        (Ccol (p, rZero)).val = (b p).val := hzero p
        _ = q := congrArg Subtype.val hp
    have hcoord : (0 : ℝ) = rho / 2 :=
      congrArg (fun pr : X × ↥(Set.Ico (0 : ℝ) rho) => pr.2.val)
        (Ccol.injective hcol)
    linarith
  exact ⟨hUa, hKcore, hA, hqKcore, hqA⟩

/-- The literal original annulus contract, with its SAME actual open collar and
basic compact-core data retained from the one recovered factory selection. -/
theorem ball_safe_packet_actual_original_rf_annulus_collar :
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
                                Disjoint (Set.range A) (Set.range incl0)) ∧
                        (∃ (collarRadius : ℝ) (hCollarRadius : 0 < collarRadius)
                            (Vc : TopologicalSpace.Opens W0)
                            (Ccol : (P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius)) ≃ₜ ↥Vc),
                          (∀ p : P.Sigma,
                            (Ccol (p, ⟨0, le_rfl, hCollarRadius⟩)).val = (bC p).val) ∧
                          (∀ pr : P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius),
                            incl0 (Ccol pr).val = P.iSigma pr.1 + pr.2.val • nu pr.1) ∧
                          let Ua : Set W0 :=
                            (fun z : P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius) => (Ccol z).val) ''
                              {z | z.2.val < collarRadius / 2}
                          let Kcore : Set W0 := Uaᶜ
                          let p0 : P.Sigma :=
                            P.jA (ULift.up ((1 : Circle), ⟨0, by constructor <;> norm_num⟩))
                          let rHalf : ↥(Set.Ico (0 : ℝ) collarRadius) :=
                            ⟨collarRadius / 2, by constructor <;> linarith⟩
                          let q : W0 := (Ccol (p0, rHalf)).val
                          IsOpen Ua ∧ IsCompact Kcore ∧
                          ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 ⊆ Ua ∧
                          q ∈ Kcore ∧
                          q ∉ ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0) := by

  classical
  intro e c m hm h2 w P
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas.ball_safe_packet_actual_recovered_factory_positive_atlas
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    let : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      let : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,?_⟩
        rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
          rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
          as_aux_lemma =>
            rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
            rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
            as_aux_lemma =>
              rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
              rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
              as_aux_lemma =>
                rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                    hKappaSupport,hParent⟩
                  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                  let nuInward : P.Sigma → E4 := fun p =>
                    Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                      Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
                  refine ⟨nuInward,quarterTurn,PsiReg,hActions.1,hNuSmooth,hNuNormal,hNuInward,hClosedK,hRegSmooth,hRegAvoid,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                    let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
                      PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
                    let W : Type u := ULift.{u} ↥S
                    let incl : W → E4 := fun z => z.down.val
                    rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                    let : ChartedSpace (EuclideanHalfSpace 3) W := csW
                    let : CompactSpace W := hCompactW
                    refine ⟨csW,?_⟩
                    rcases hParent with ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,hParent⟩
                    let : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                    refine ⟨hManifoldW,?_⟩
                    as_aux_lemma =>
                      rcases hParent with ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,hParent⟩
                      let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                        fun z => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans (ePage z.down)
                      rcases hParent with ⟨hAtlas,hChosen,hParent⟩
                      let Rambient : W → E4 → EuclideanSpace ℝ (Fin 3) := fun z => Fd z.down
                      rcases hParent with ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,
                        hCompactC0,hPathC0,hParent⟩
                      refine ⟨C0,hC0,?_⟩
                      let W0 : Type u := ↥C0
                      let incl0 : W0 → E4 := fun z => incl z.val
                      rcases hParent with ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,hParent⟩
                      let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                        TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                          (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                      let : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                      rcases hParent with ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,
                        hPhysical0,hSmoothBoundary0,hRankW,hRank0,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaBoundary,hParent⟩
                      let : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                      let alpha0 : W0 → (E4 →L[ℝ] ℝ) := fun z => alpha z.val
                      let ambient : Module.Basis (Fin 4) ℝ E4 :=
                        (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                          (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                            (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                      let std3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                        PiLp.basisFun 2 ℝ (Fin 3)
                      rcases hParent with ⟨Cw,hCwMax,hCwCover,hCwTransition,hCwFrame,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaBoundary0,
                        Cw0,hCw0Max,hCw0Cover,hCw0Transition,hCw0Frame⟩
                      let Np : P.Sigma → Submodule ℝ E4 := normalPlane P.Sigma P.iSigma
                      let Nt := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.normalTotalSpace P.Sigma P.iSigma
                      let T : Nt → E4 := fun z => P.iSigma z.val.1 + z.val.2
                      let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
                      let U : TopologicalSpace.Opens E4 := ⟨T '' D,hU⟩
                      let Y := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.unitNormalTotalSpace P.Sigma P.iSigma
                      let psiReg : C(↥(P.Kᶜ),Circle) :=
                        ⟨fun x => PsiReg (ULift.up x),PsiReg.continuous.comp continuous_uliftUp⟩
                      have hSigmaEps : sigmaProtect < epsilonTube := by
                        have hrho : rho < epsilonTube := by linarith
                        linarith
                      have hRange : Set.range P.iSigma = P.K := by
                        ext x
                        constructor
                        · rintro ⟨p,rfl⟩
                          exact p.down.property
                        · intro hx
                          exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
                      have hRay : ∀ (p : P.Sigma) (r : ℝ), 0 < r → r < sigmaProtect →
                          ∀ v : E4, v ∈ Np p → ‖v‖ = 1 →
                            ∀ hx : P.iSigma p + r • v ∈ P.Kᶜ,
                              psiReg ⟨P.iSigma p + r • v,hx⟩ = 1 ↔ v = nuInward p := by
                        intro p r hr hrs v hv hvNorm hx
                        let vY : Y := ⟨(p,v),hv,hvNorm⟩
                        let rv : Set.Ioo (0 : ℝ) epsilonTube × Y :=
                          (⟨r,hr,hrs.trans hSigmaEps⟩,vY)
                        have heq : Ejoint rv = ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ)) := by
                          apply ULift.ext
                          apply Subtype.ext
                          exact hJointFormula rv
                        change PsiReg (ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ))) = 1 ↔ _
                        rw [← heq]
                        exact hRegRay rv hrs
                      obtain ⟨hCollarOpen,hKSmall,Cpage,hCpage,hCzero,hCKpage,hInverseCoords⟩ :=
                        actual_positive_page_collar P.iSigma Np P.K psiReg nuInward
                          hiSmooth.continuous hNuSmooth.continuous
                          (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
                          hRange epsilonTube sigmaProtect hSigma hSigmaEps U H hForward hOffK hUsigma hRay
                      -- The next invocation is the actual subtype/ULift collar transport helper.
                      obtain ⟨Gamma,hGammaCont,hGammaZero,hGammaPhysical⟩ :=
                        m660_gamma_from_actual_positive_page_collar S
                          ((fun z : P.Sigma × E4 => P.iSigma z.1 + z.2) ''
                            {z : P.Sigma × E4 | z.2 ∈ Np z.1 ∧ ‖z.2‖ < sigmaProtect})
                          P.iSigma nuInward sigmaProtect hSigma Cpage hCpage
                          (fun p => (boundaryMap p).val) hBoundaryMap C0 hComponentAt
                          (fun p => (bC p).val) hDoubleVal
                      have hAlphaNu : ∀ p : P.Sigma, alpha0 (bC p).val (nuInward p) = 0 := by
                        as_aux_lemma =>
                          have hPhysicalWithin (p : P.Sigma) :
                              (incl0 ∘ (fun r : ℝ => Gamma (p,r))) =ᶠ[𝓝[Set.Ici 0] 0]
                                (fun r : ℝ => P.iSigma p + r • nuInward p) := by
                            have hLt : ∀ᶠ r : ℝ in 𝓝[Set.Ici 0] 0, r < sigmaProtect / 2 :=
                              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hSigma))
                            filter_upwards [self_mem_nhdsWithin,hLt] with r hr hrl
                            exact hGammaPhysical p r hr hrl
                          have hGammaSmooth : ∀ p : P.Sigma,
                              ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞
                                (fun r : ℝ => Gamma (p,r)) (Set.Ici 0) 0 := by
                            intro p
                            let F : ℝ → W0 := fun r => Gamma (p,r)
                            let Fval : ℝ → W := fun r => (F r).val
                            let g : ℝ → E4 := fun r => P.iSigma p + r • nuInward p
                            have hF : ContinuousWithinAt Fval (Set.Ici 0) 0 :=
                              (continuous_subtype_val.comp
                                (hGammaCont.comp (continuous_const.prodMk continuous_id))).continuousAt.continuousWithinAt
                            have hg : ContDiffAt ℝ ∞ g 0 :=
                              (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
                            have h0 : incl (Fval 0) = g 0 := by
                              change incl0 (Gamma (p,0)) = P.iSigma p + (0 : ℝ) • nuInward p
                              simp only [zero_smul,add_zero]
                              rw [hGammaZero p]
                              exact hPhysical0 p
                            have hLift : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ Fval (Set.Ici 0) 0 :=
                              m660_smoothWithin_from_actual_ambient_recovery incl Fval hF g hg h0
                                (hPhysicalWithin p) (Rambient (Fval 0)) (hRAt (Fval 0)) (hRLocal (Fval 0))
                            exact m660_smoothWithin_lift_to_open
                              (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W) F hLift
                          intro p
                          let F : ℝ → W0 := fun r => Gamma (p,r)
                          let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
                            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
                          let physicalD :=
                            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl0 (F 0))).toContinuousLinearMap.comp
                              (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (F 0))
                          have hAt0 : incl0 (F 0) = P.iSigma p := by
                            change incl0 (Gamma (p,0)) = P.iSigma p
                            rw [hGammaZero p]
                            exact hPhysical0 p
                          have hVelocity : physicalD v = nuInward p :=
                            m660_physical_derivative_of_smooth_curve incl0 hSmooth0 F
                              (hGammaSmooth p) (P.iSigma p) (nuInward p) hAt0
                              (hPhysicalWithin p)
                          have hz : alpha0 (F 0) (physicalD v) = 0 := by
                            change ((alpha0 (F 0)).comp
                              (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (F 0))) v = 0
                            rw [hAlpha0Ann (F 0)]
                            rfl
                          rw [hVelocity] at hz
                          simpa only [F,hGammaZero p] using hz
                      have hContact0 :
                          ∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF := by
                        intro z
                        constructor
                        · intro hz
                          have hS : incl0 z ∈ S := z.val.down.property
                          have hK : incl0 z ∈ P.K := by
                            rcases hS with hK | ⟨hx,hPsi⟩
                            · exact hK
                            · exact False.elim
                                ((hRegAvoid (⟨incl0 z,hx⟩ : {x : E4 // x ∉ P.K})
                                  (le_of_eq hz.symm)) hPsi)
                          exact (original_packet_sphere_contact_iff m hm h2 w P (incl0 z)).mp
                            ⟨hK,hz⟩
                        · intro hRetained
                          exact ((original_packet_sphere_contact_iff m hm h2 w P
                            (incl0 z)).mpr hRetained).2
                      letI : CompactSpace W0 := hCompactW0
                      have hCollarSuffix :
                        ∃ (collarRadius : ℝ) (hCollarRadius : 0 < collarRadius)
                            (Vc : TopologicalSpace.Opens W0)
                            (Ccol : (P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius)) ≃ₜ ↥Vc),
                          (∀ p : P.Sigma,
                            (Ccol (p, ⟨0, le_rfl, hCollarRadius⟩)).val = (bC p).val) ∧
                          (∀ pr : P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius),
                            incl0 (Ccol pr).val = P.iSigma pr.1 + pr.2.val • nuInward pr.1) ∧
                          let Ua : Set W0 :=
                            (fun z : P.Sigma × ↥(Set.Ico (0 : ℝ) collarRadius) => (Ccol z).val) ''
                              {z | z.2.val < collarRadius / 2}
                          let Kcore : Set W0 := Uaᶜ
                          let p0 : P.Sigma :=
                            P.jA (ULift.up ((1 : Circle), ⟨0, by constructor <;> norm_num⟩))
                          let rHalf : ↥(Set.Ico (0 : ℝ) collarRadius) :=
                            ⟨collarRadius / 2, by constructor <;> linarith⟩
                          let q : W0 := (Ccol (p0, rHalf)).val
                          IsOpen Ua ∧ IsCompact Kcore ∧
                          ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 ⊆ Ua ∧
                          q ∈ Kcore ∧
                          q ∉ ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 := by
                        obtain ⟨Vc,Ccol,hSameGamma,hCcolZero,hCcolPhysical⟩ :=
                          half_collar_from_actual_page_and_gamma S
                            ((fun z : P.Sigma × E4 => P.iSigma z.1 + z.2) ''
                              {z : P.Sigma × E4 | z.2 ∈ Np z.1 ∧ ‖z.2‖ < sigmaProtect})
                            P.iSigma nuInward sigmaProtect hSigma Cpage hCpage hCollarOpen
                            C0 (fun p => (bC p).val) Gamma hGammaZero hGammaPhysical
                            incl0 (fun _ => rfl)
                        refine ⟨sigmaProtect / 2,half_pos hSigma,Vc,Ccol,
                          hCcolZero,hCcolPhysical,?_⟩
                        exact literal_half_collar_core_facts
                          (ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0) bC
                          (P.jA (ULift.up ((1 : Circle), ⟨0, by constructor <;> norm_num⟩)))
                          (sigmaProtect / 2) (half_pos hSigma) Vc Ccol hCcolZero
                      -- SAME selected tuple: splice after hContact0, before returning the W0 prefix.
                      -- No theorem-level existential factory is called below.
                      have hContactDirection : ∀ z : W0, ‖incl0 z‖ = 1 →
                          ∃ v : E4, alpha0 z v = 0 ∧ ⟪incl0 z,v⟫_ℝ < 0 := by
                        intro z hz
                        have hRetained : incl0 z ∈ P.iF '' P.RF := (hContact0 z).mp hz
                        have hK : incl0 z ∈ P.K :=
                          ((original_packet_sphere_contact_iff m hm h2 w P (incl0 z)).mpr hRetained).1
                        have hzB : z ∈ ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 := by
                          rw [hBoundaryPhysical0]
                          exact hK
                        let zb : ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0) := ⟨z,hzB⟩
                        let p : P.Sigma := bC.symm zb
                        have hpz : (bC p).val = z := congrArg Subtype.val (bC.apply_symm_apply zb)
                        have hPoint : incl0 z = P.iSigma p := by
                          rw [← hpz]
                          exact hPhysical0 p
                        refine ⟨nuInward p,?_,?_⟩
                        · rw [← hpz]
                          exact hAlphaNu p
                        · rw [hPoint]
                          exact hNuInward p (by rw [← hPoint]; exact hz)
                      let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha0 z)
                      let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
                      let V : W0 → E4 := fun z => n z - a z • incl0 z
                      let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
                      let Wvec : W0 → E4 := fun z => kappa z • V z
                      let H : ℝ × W0 → E4 := fun q =>
                        (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
                          (incl0 q.2 + q.1 • Wvec q.2)
                      have hPointwise : ∀ z : W0,
                          0 < alpha0 z (V z) ∧ ⟪incl0 z,V z⟫_ℝ = a z * (1 - ‖incl0 z‖ ^ 2) := by
                        intro z
                        exact projected_riesz_positive (incl0 z) (alpha0 z) (hBall0 z) (hAlpha0NZ z)
                          (hContactDirection z)
                      have hKappaTime : ∀ z : W0, 0 < kappa z ∧
                          ∀ t : ℝ, |t| ≤ 1 → 0 < 1 - 2 * t * kappa z * a z := by
                        intro z
                        exact scaled_time_factor (a z)
                      have hKappa : ∀ z : W0, 0 < kappa z := fun z => (hKappaTime z).1
                      have hn : Continuous n :=
                        (InnerProductSpace.toDual ℝ E4).symm.continuous.comp hAlpha0Cont
                      have ha : Continuous a := hSmooth0.continuous.inner hn
                      have hV : Continuous V := hn.sub (ha.smul hSmooth0.continuous)
                      have hk : Continuous kappa := continuous_const.div
                        (continuous_const.add (continuous_const.mul ha.abs))
                        (fun z => ne_of_gt (by positivity : 0 < 1 + 2 * |a z|))
                      have hWvec : Continuous Wvec := hk.smul hV
                      have hH : Continuous H :=
                        normalized_family_continuous incl0 Wvec hSmooth0.continuous hWvec
                      have hAlphaW : ∀ z : W0, 0 < alpha0 z (Wvec z) := by
                        intro z
                        dsimp only [Wvec]
                        rw [map_smul,smul_eq_mul]
                        exact mul_pos (hKappaTime z).1 (hPointwise z).1
                      have hScaledInner : ∀ z : W0,
                          ⟪incl0 z,Wvec z⟫_ℝ = kappa z * a z * (1 - ‖incl0 z‖ ^ 2) := by
                        intro z
                        dsimp only [Wvec]
                        rw [real_inner_smul_right,(hPointwise z).2]
                        ring
                      have hFamily : ∀ z : W0,
                          (∀ t : ℝ, |t| ≤ 1 → ‖H (t,z)‖ ≤ 1) ∧
                          (∀ t : ℝ, ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1) ∧
                          (∀ t : ℝ, |t| ≤ 1 → ‖incl0 z‖ < 1 → ‖H (t,z)‖ < 1) := by
                        intro z
                        exact normalized_scaled_curve_ball (incl0 z) (Wvec z) (a z) (kappa z)
                          (hBall0 z) (hScaledInner z) (hKappaTime z).2
                      have hHZero : ∀ z : W0, H (0,z) = incl0 z := by
                        intro z
                        simp [H]
                      have hHBall : ∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖H (t,z)‖ ≤ 1 :=
                        fun t z ht => (hFamily z).1 t ht
                      have hHSphere : ∀ (t : ℝ) (z : W0), ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1 :=
                        fun t z hz => (hFamily z).2.1 t hz
                      have hHInterior : ∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖incl0 z‖ < 1 → ‖H (t,z)‖ < 1 :=
                        fun t z ht hz => (hFamily z).2.2 t ht hz
                      have hDeriv : ∀ z : W0,
                          HasDerivAt (fun t : ℝ => H (t,z)) (Wvec z) 0 := by
                        intro z
                        exact normalized_curve_derivative (incl0 z) (Wvec z)
                      obtain ⟨eps,heps,hepsOne,hSeparate⟩ :=
                        normalized_compact_family_separated incl0 hSmooth0 hEmbedding0 hRank0
                          alpha0 hAlpha0Cont hAlpha0Ann Wvec hWvec hAlphaW hBall0
                      let zRF : ↥P.RF → W0 := fun p => (bC (P.jF (ULift.up p))).val
                      have hzRF (p : ↥P.RF) : incl0 (zRF p) = P.iF p.val :=
                        hPhysical0 (P.jF (ULift.up p))
                      have hActualSecant := compact_transverse_secant
                        incl0 hSmooth0 hEmbedding0 hRank0 alpha0 hAlpha0Cont hAlpha0Ann
                      have hRFSecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
                          ∀ p q : ↥P.RF, ‖P.iF q.val - P.iF p.val‖ < delta →
                            |alpha0 (zRF p) (P.iF q.val - P.iF p.val)| ≤
                              eta * ‖P.iF q.val - P.iF p.val‖ := by
                        intro eta heta
                        obtain ⟨delta,hdelta,hbound⟩ := hActualSecant eta heta
                        refine ⟨delta,hdelta,?_⟩
                        intro p q hpq
                        have hdist : ‖incl0 (zRF q) - incl0 (zRF p)‖ < delta := by
                          simpa only [hzRF] using hpq
                        simpa only [hzRF] using hbound (zRF p) (zRF q) hdist
                      obtain ⟨haF,haFeps,haS,haSeps,hjF⟩ :=
                        packet_cut_and_inclusion m hm h2 w P
                      have hPhysicalAnn := actual_rf_secant_annihilates_original_physical_derivative
                        m hm h2 w P haF haFeps (fun p : ↥P.RF => alpha0 (zRF p)) hRFSecant
                      have hRaw : ∀ p : ↥P.RF,
                          HasDerivAt
                            (fun t : ℝ => OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-t) p.val))
                            (rawV P p.val) 0 ∧
                          alpha0 (bC (P.jF (ULift.up p))).val (rawV P p.val) ≠ 0 := by
                        intro p
                        refine ⟨negative_offset_hasDerivAt P p.val,?_⟩
                        have hpSphere : ‖P.iSigma (P.jF (ULift.up p))‖ = 1 := by
                          change ‖(P.FF.embedding p.val : E4)‖ = 1
                          exact _root_.mem_sphere_zero_iff_norm.mp (P.FF.embedding p.val).property
                        exact actual_raw_nonzero_from_annihilation P p.val
                          (alpha0 (zRF p)) (hAlpha0NZ (zRF p)) (nuInward (P.jF (ULift.up p)))
                          (hAlphaNu (P.jF (ULift.up p)))
                          (hNuInward (P.jF (ULift.up p)) hpSphere) (hPhysicalAnn p)
                      have hAnnulus :
                          ∀ (p0 : ↥P.RF) (γ : Path p0 p0) (R : ℝ), 0 < R →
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
                              ∃ δ : ℝ, 0 < δ ∧ δ ≤ eps ∧ δ ≤ R ∧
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
                                    Disjoint (Set.range A) (Set.range incl0) := by
                        intro p0 γ R hR
                        intro g zγ N
                        have hPhys : ∀ θ : LoopCircle, incl0 (zγ θ) = P.iF (g θ).val := by
                          intro θ
                          exact hPhysical0 (P.jF (ULift.up (g θ)))
                        have hiLoop : Continuous (fun θ : LoopCircle => P.iF (g θ).val) := by
                          have hc : Continuous (fun θ : LoopCircle =>
                              ((g θ).val : PositiveCarrier m hm).val) :=
                            continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)
                          simpa only [rf_physical_map_defeq, Function.comp_def] using!
                            OrientedSphereChart.ambientMap_contDiff.continuous.comp hc
                        have hbCont : Continuous (fun θ : LoopCircle => incl0 (zγ θ)) := by
                          simpa only [hPhys] using hiLoop
                        have hzCont : Continuous zγ := hEmbedding0.continuous_iff.mpr (by
                          simpa only [Function.comp_def] using hbCont)
                        have hRawCont : Continuous (fun θ : LoopCircle => rawV P (g θ).val) :=
                          (rawV_continuous P).comp (continuous_subtype_val.comp g.continuous)
                        have hScalarCont : Continuous (fun θ : LoopCircle =>
                            alpha0 (zγ θ) (rawV P (g θ).val)) :=
                          (hAlpha0Cont.comp hzCont).clm_apply hRawCont
                        have hScalarNZ : ∀ θ : LoopCircle,
                            alpha0 (zγ θ) (rawV P (g θ).val) ≠ 0 := by
                          intro θ
                          exact (hRaw (g θ)).2
                        obtain ⟨σ,hσ,hSign⟩ := continuous_nonzero_sign
                          (fun θ : LoopCircle => alpha0 (zγ θ) (rawV P (g θ).val))
                          hScalarCont hScalarNZ
                        have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
                        have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
                        let beta : LoopCircle → (E4 →L[ℝ] ℝ) := fun θ => σ • alpha0 (zγ θ)
                        let v0 : LoopCircle → E4 := fun θ => σ • Wvec (zγ θ)
                        let v1 : LoopCircle → E4 := fun θ => rawV P (g θ).val
                        let F0 : ℝ × LoopCircle → E4 := fun q => H (σ * q.1, zγ q.2)
                        let D : ℝ × LoopCircle → E4 := fun q =>
                          rawNegativeD m hm (q.1, (g q.2).val)
                        have hBetaCont : Continuous beta := by
                          change Continuous (fun θ : LoopCircle => σ • alpha0 (zγ θ))
                          simpa only [Function.comp_def, Pi.smul_apply] using!
                            (continuous_const : Continuous (fun _ : LoopCircle => σ)).smul
                              (hAlpha0Cont.comp hzCont)
                        have hv0Cont : Continuous v0 := by
                          change Continuous (fun θ : LoopCircle => σ • Wvec (zγ θ))
                          simpa only [Function.comp_def, Pi.smul_apply] using!
                            (continuous_const : Continuous (fun _ : LoopCircle => σ)).smul
                              (hWvec.comp hzCont)
                        have hv1Cont : Continuous v1 := hRawCont
                        have hF0Cont : Continuous F0 :=
                          hH.comp ((continuous_const.mul continuous_fst).prodMk
                            (hzCont.comp continuous_snd))
                        have hRawPoint : Continuous (fun q : ℝ × LoopCircle => (g q.2).val) :=
                          continuous_subtype_val.comp (g.continuous.comp continuous_snd)
                        have hNCont : Continuous N := by
                          simpa only [rawNegativeN, Function.comp_def] using
                            (continuous_rawNegativeN m hm).comp (continuous_fst.prodMk hRawPoint)
                        have hDCont : Continuous D :=
                          (continuous_rawNegativeD m hm).comp (continuous_fst.prodMk hRawPoint)
                        have hNDeriv : ∀ (t : ℝ) (θ : LoopCircle),
                            HasDerivAt (fun r : ℝ => N (r, θ)) (D (t, θ)) t := by
                          intro t θ
                          simpa only [rawNegativeN, D] using
                            rawNegativeN_hasDerivAt m hm ((g θ).val : PositiveCarrier m hm) t
                        have hDZero : ∀ θ : LoopCircle, D (0, θ) = v1 θ := by
                          intro θ
                          exact rawNegativeD_zero P (g θ).val
                        have hNZero : ∀ θ : LoopCircle, N (0, θ) = incl0 (zγ θ) := by
                          intro θ
                          calc
                            N (0, θ) = OrientedSphereChart.ambientMap
                                ((g θ).val : PositiveCarrier m hm).val := by
                              simp only [N, neg_zero, TargetSeifertPairing.rawNormalOffset_zero]
                            _ = P.iF (g θ).val := (rf_physical_map_defeq P (g θ).val).symm
                            _ = incl0 (zγ θ) := (hPhys θ).symm
                        have hBaseUnit : ∀ θ : LoopCircle, ‖incl0 (zγ θ)‖ = 1 := by
                          intro θ
                          rw [hPhys θ]
                          exact _root_.mem_sphere_zero_iff_norm.mp (P.FF.embedding (g θ).val).property
                        have hBaseNorth : ∀ θ : LoopCircle, incl0 (zγ θ) ≠
                            Task0304BallHalfSpaceCoordinates.north := by
                          intro θ
                          rw [hPhys θ, rf_physical_map_defeq]
                          exact Task0304BallHalfSpaceCoordinates.embedding_ne_north
                            ((g θ).val : PositiveCarrier m hm).val
                        have hPos0 : ∀ θ : LoopCircle, 0 < beta θ (v0 θ) := by
                          intro θ
                          simp only [beta, v0, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
                          rw [← mul_assoc, hσσ, one_mul]
                          exact hAlphaW (zγ θ)
                        have hPos1 : ∀ θ : LoopCircle, 0 < beta θ (v1 θ) := by
                          intro θ
                          simpa only [beta, v1, ContinuousLinearMap.smul_apply, smul_eq_mul] using hSign θ
                        have hF0Zero : ∀ θ : LoopCircle, F0 (0, θ) = incl0 (zγ θ) := by
                          intro θ
                          simpa only [F0, mul_zero] using hHZero (zγ θ)
                        have hF0Unit : ∀ (t : ℝ) (θ : LoopCircle), ‖F0 (t, θ)‖ = 1 := by
                          intro t θ
                          exact hHSphere (σ * t) (zγ θ) (hBaseUnit θ)
                        have hNUnit : ∀ (t : ℝ) (θ : LoopCircle), ‖N (t, θ)‖ = 1 := by
                          intro t θ
                          exact _root_.mem_sphere_zero_iff_norm.mp
                            (OrientedSphereChart.embedding
                              (TargetSeifertPairing.rawNormalOffset m hm (-t) (g θ).val)).property
                        have hRem0 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
                            ∀ t : ℝ, 0 < t → t < r → ∀ θ : LoopCircle,
                              ‖F0 (t, θ) - incl0 (zγ θ) - t • v0 θ‖ ≤ η * t := by
                          intro η hη
                          obtain ⟨r,hr,hbound⟩ :=
                            normalized_signed_remainder incl0 Wvec hBall0 hWvec σ hσ η hη
                          refine ⟨r,hr,?_⟩
                          intro t ht htr θ
                          simpa only [F0, H, v0] using hbound t ht htr (zγ θ)
                        have hRem1 : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
                            ∀ t : ℝ, 0 < t → t < r → ∀ θ : LoopCircle,
                              ‖N (t, θ) - incl0 (zγ θ) - t • v1 θ‖ ≤ η * t := by
                          intro η hη
                          obtain ⟨r,hr,hbound⟩ := uniform_time_remainder N D hDCont hNDeriv η hη
                          refine ⟨r,hr,?_⟩
                          intro t ht htr θ
                          simpa only [hNZero, hDZero] using hbound t ht htr θ
                        have hSignedSecant : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧
                            ∀ (θ : LoopCircle) (x : W0), ‖incl0 x - incl0 (zγ θ)‖ < d →
                              |beta θ (incl0 x - incl0 (zγ θ))| ≤
                                η * ‖incl0 x - incl0 (zγ θ)‖ := by
                          intro η hη
                          obtain ⟨d,hd,hbound⟩ := hActualSecant η hη
                          refine ⟨d,hd,?_⟩
                          intro θ x hx
                          simpa only [beta, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
                            hσabs, one_mul] using hbound (zγ θ) x hx
                        obtain ⟨δ,hδ,hδMin,hAnnulus⟩ := collision_normalized_annulus
                          incl0 zγ beta v0 v1 F0 N hbCont hBetaCont hv0Cont hv1Cont hF0Cont hNCont
                          hBaseUnit hBaseNorth hPos0 hPos1 hF0Zero hNZero hF0Unit hNUnit
                          hRem0 hRem1 hSignedSecant (min eps R) (lt_min heps hR)
                        refine ⟨σ,hσ,hSign,δ,hδ,hδMin.trans (min_le_left eps R),
                          hδMin.trans (min_le_right eps R),?_⟩
                        intro t ht htδ
                        intro U A
                        rcases hAnnulus t ht htδ with ⟨hACont,hUNe,hEnds,hNorm,hNorth,hDisjoint⟩
                        exact ⟨hACont,hUNe,(fun θ => (hEnds θ).1),(fun θ => (hEnds θ).2),
                          (fun q => ⟨hNorm q,hNorth q⟩),hDisjoint⟩
                      refine ⟨hM0,hCompactW0,hPathW0,hEmbedding0,hBall0,hSmooth0,hRank0,
                        hBoundaryPhysical0,bC,hPhysical0,hSmoothBoundary0,alpha0,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaNu,hAlphaBoundary0,hContact0,?_⟩
                      intro nOut aOut VOut kappaOut WOut HOut
                      exact ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
                        eps,heps,hepsOne,hSeparate,hRaw,hAnnulus,hCollarSuffix⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalRFAnnulusCollar

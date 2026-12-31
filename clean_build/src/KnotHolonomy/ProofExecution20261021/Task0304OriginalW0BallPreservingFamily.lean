import KnotHolonomy.ProofExecution20261021.Task0304OriginalFactoryContactSideData
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Draft original-P ball-preserving Riesz family. One canonical side-data
selection supplies the actual W0 and conormal. No image-avoidance, fixed-offset
comparison, annulus or Gauss conclusion is included. Native execution waits for
Root whole model/contract registration and resource admission. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
open KnotHolonomy.ProofExecution20261021.Task0304OriginalFactoryContactSideData

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalW0BallPreservingFamily

private theorem projected_riesz_positive
    (p : E4) (alpha : E4 →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) (hAlpha : alpha ≠ 0)
    (hContact : ‖p‖ = 1 → ∃ nu : E4, alpha nu = 0 ∧ ⟪p,nu⟫_ℝ < 0) :
    let n := (InnerProductSpace.toDual ℝ E4).symm alpha
    let a := ⟪p,n⟫_ℝ
    let V := n - a • p
    0 < alpha V ∧ ⟪p,V⟫_ℝ = a * (1 - ‖p‖ ^ 2) := by
  intro n a V
  have hEval : ∀ x : E4, alpha x = ⟪n,x⟫_ℝ := by
    intro x
    exact InnerProductSpace.toDual_symm_apply.symm
  have hn : n ≠ 0 := by
    intro hn0
    apply hAlpha
    ext x
    rw [hEval,hn0]
    simp
  have hV : V ≠ 0 := by
    intro hV0
    have hnEq : n = a • p := sub_eq_zero.mp hV0
    by_cases hSphere : ‖p‖ = 1
    · obtain ⟨nu,hAlphaNu,hStrict⟩ := hContact hSphere
      have haMul : a * ⟪p,nu⟫_ℝ = 0 := by
        rw [hEval,hnEq,real_inner_smul_left] at hAlphaNu
        exact hAlphaNu
      have ha0 : a = 0 := (mul_eq_zero.mp haMul).resolve_right (ne_of_lt hStrict)
      apply hn
      rw [hnEq,ha0,zero_smul]
    · have hNormLt : ‖p‖ < 1 := lt_of_le_of_ne hp hSphere
      have hGap : 0 < 1 - ‖p‖ ^ 2 := by
        nlinarith [norm_nonneg p]
      have haEq : a = a * ‖p‖ ^ 2 := by
        change ⟪p,n⟫_ℝ = a * ‖p‖ ^ 2
        rw [hnEq,real_inner_smul_right,real_inner_self_eq_norm_sq]
      have haMul : a * (1 - ‖p‖ ^ 2) = 0 := by nlinarith [haEq]
      have ha0 : a = 0 := (mul_eq_zero.mp haMul).resolve_right (ne_of_gt hGap)
      apply hn
      rw [hnEq,ha0,zero_smul]
  have hIdentity :
      alpha V = ⟪V,V⟫_ℝ + a ^ 2 * (1 - ‖p‖ ^ 2) := by
    rw [hEval]
    dsimp only [V,a]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right]
    simp only [real_inner_comm n p,real_inner_self_eq_norm_sq p]
    ring
  have hPositive : 0 < ⟪V,V⟫_ℝ := real_inner_self_pos.mpr hV
  have hGap : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hRest : 0 ≤ a ^ 2 * (1 - ‖p‖ ^ 2) := mul_nonneg (sq_nonneg a) hGap
  refine ⟨by nlinarith [hIdentity,hPositive,hRest],?_⟩
  dsimp only [V]
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change a - a * ‖p‖ ^ 2 = a * (1 - ‖p‖ ^ 2)
  ring

private theorem scaled_time_factor (a : ℝ) :
    let kappa := 1 / (1 + 2 * |a|)
    0 < kappa ∧
      ∀ t : ℝ, |t| ≤ 1 → 0 < 1 - 2 * t * kappa * a := by
  intro kappa
  have hDen : 0 < 1 + 2 * |a| := by positivity
  have hk : 0 < kappa := one_div_pos.mpr hDen
  have hkEq : kappa * (1 + 2 * |a|) = 1 := by
    dsimp only [kappa]
    field_simp [ne_of_gt hDen]
  refine ⟨hk,?_⟩
  intro t ht
  have hta : t * a ≤ |a| := by
    calc
      t * a ≤ |t * a| := le_abs_self _
      _ = |t| * |a| := abs_mul _ _
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right ht (abs_nonneg a)
      _ = |a| := one_mul _
  have hScaled := mul_le_mul_of_nonneg_left hta hk.le
  nlinarith [hkEq]

private theorem normalized_curve_scaled_norm
    (p v : E4) (t : ℝ) :
    let D := 1 + t ^ 2 * ‖v‖ ^ 2
    ‖(Real.sqrt D)⁻¹ • (p + t • v)‖ ^ 2 * D = ‖p + t • v‖ ^ 2 := by
  intro D
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hD.le]
  field_simp [ne_of_gt hD]

private theorem normalized_curve_numerator
    (p v : E4) (t : ℝ) :
    ‖p + t • v‖ ^ 2 =
      ‖p‖ ^ 2 + 2 * t * ⟪p,v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private theorem normalized_scaled_curve_ball
    (p v : E4) (a kappa : ℝ) (hp : ‖p‖ ≤ 1)
    (hInner : ⟪p,v⟫_ℝ = kappa * a * (1 - ‖p‖ ^ 2))
    (hTime : ∀ t : ℝ, |t| ≤ 1 → 0 < 1 - 2 * t * kappa * a) :
    let H : ℝ → E4 := fun t =>
      (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (p + t • v)
    (∀ t : ℝ, |t| ≤ 1 → ‖H t‖ ≤ 1) ∧
    (∀ t : ℝ, ‖p‖ = 1 → ‖H t‖ = 1) ∧
    (∀ t : ℝ, |t| ≤ 1 → ‖p‖ < 1 → ‖H t‖ < 1) := by
  intro H
  have hD : ∀ t : ℝ, 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    positivity
  have hScaled : ∀ t : ℝ,
      ‖H t‖ ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2) = ‖p + t • v‖ ^ 2 := by
    intro t
    exact normalized_curve_scaled_norm p v t
  have hGap : ∀ t : ℝ,
      (1 + t ^ 2 * ‖v‖ ^ 2) - ‖p + t • v‖ ^ 2 =
        (1 - ‖p‖ ^ 2) * (1 - 2 * t * kappa * a) := by
    intro t
    rw [normalized_curve_numerator,hInner]
    ring
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hSlack : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hProd : 0 ≤ (1 - ‖p‖ ^ 2) * (1 - 2 * t * kappa * a) :=
      mul_nonneg hSlack (hTime t ht).le
    have hMul : ‖H t‖ ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2) ≤
        1 * (1 + t ^ 2 * ‖v‖ ^ 2) := by
      nlinarith [hScaled t,hGap t]
    have hSq : ‖H t‖ ^ 2 ≤ 1 := (mul_le_mul_iff_left₀ (hD t)).mp hMul
    nlinarith [norm_nonneg (H t)]
  · intro t hSphere
    have hNum : ‖p + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
      have h := hGap t
      rw [hSphere] at h
      nlinarith
    have hMul : (‖H t‖ ^ 2 - 1) * (1 + t ^ 2 * ‖v‖ ^ 2) = 0 := by
      nlinarith [hScaled t]
    have hSq : ‖H t‖ ^ 2 = 1 := by
      have hZero := (mul_eq_zero.mp hMul).resolve_right (ne_of_gt (hD t))
      linarith
    nlinarith [norm_nonneg (H t)]
  · intro t ht hInterior
    have hSlack : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    have hProd : 0 < (1 - ‖p‖ ^ 2) * (1 - 2 * t * kappa * a) :=
      mul_pos hSlack (hTime t ht)
    have hMul : ‖H t‖ ^ 2 * (1 + t ^ 2 * ‖v‖ ^ 2) <
        1 * (1 + t ^ 2 * ‖v‖ ^ 2) := by
      nlinarith [hScaled t,hGap t]
    have hSq : ‖H t‖ ^ 2 < 1 := (mul_lt_mul_iff_left₀ (hD t)).mp hMul
    nlinarith [norm_nonneg (H t)]

private theorem normalized_family_continuous
    {X : Type u} [TopologicalSpace X] (p v : X → E4)
    (hp : Continuous p) (hv : Continuous v) :
    Continuous (fun q : ℝ × X =>
      (Real.sqrt (1 + q.1 ^ 2 * ‖v q.2‖ ^ 2))⁻¹ •
        (p q.2 + q.1 • v q.2)) := by
  have hD : Continuous (fun q : ℝ × X => 1 + q.1 ^ 2 * ‖v q.2‖ ^ 2) :=
    continuous_const.add ((continuous_fst.pow 2).mul ((hv.comp continuous_snd).norm.pow 2))
  have hRoot : ∀ q : ℝ × X,
      Real.sqrt (1 + q.1 ^ 2 * ‖v q.2‖ ^ 2) ≠ 0 := by
    intro q
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    positivity
  exact (hD.sqrt.inv₀ hRoot).smul
    ((hp.comp continuous_snd).add (continuous_fst.smul (hv.comp continuous_snd)))

private theorem normalized_curve_derivative (p v : E4) :
    HasDerivAt (fun t : ℝ =>
      (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (p + t • v)) v 0 := by
  have hPoly : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).const_add 1
  have hRoot : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2)) 0 0 := by
    simpa using hPoly.sqrt (by norm_num)
  have hInv : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹) 0 0 := by
    simpa [Function.comp_def] using
      (((hasFDerivAt_inv (𝕜 := ℝ)
          (x := Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2))
          (by norm_num)).comp (0 : ℝ) hRoot.hasFDerivAt).hasDerivAt)
  have hLine : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hAtZero : (Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2))⁻¹ = 1 := by norm_num
  simpa only [Pi.smul_def',hAtZero,one_smul,zero_smul,add_zero] using hInv.smul hLine

/-- One original-P factory supplies a continuous conormal-positive Riesz direction
and an explicit normalized family preserving the closed ball for |t|<=1.
No avoidance, injectivity, fixed raw offset or Gauss conclusion is asserted. -/

theorem ball_safe_packet_actual_original_w0_ball_preserving_family :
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
                      ∀ z : W0, HasDerivAt (fun t : ℝ => H (t,z)) (Wvec z) 0 := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,hOldSide⟩ :=
      ball_safe_packet_actual_original_factory_contact_side_data e c m hm h2 w P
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
  have hContactDirection : ∀ z : W0, ‖incl0 z‖ = 1 →
      ∃ v : E4, alpha z v = 0 ∧ ⟪incl0 z,v⟫_ℝ < 0 := by
    intro z hz
    have hRetained : incl0 z ∈ P.iF '' P.RF := (hContact z).mp hz
    have hK : incl0 z ∈ P.K :=
      ((original_packet_sphere_contact_iff m hm h2 w P (incl0 z)).mpr hRetained).1
    have hzB : z ∈ ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 := by
      rw [hBoundary]
      exact hK
    let zb : ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0) := ⟨z,hzB⟩
    let p : P.Sigma := bC.symm zb
    have hpz : (bC p).val = z := congrArg Subtype.val (bC.apply_symm_apply zb)
    have hPoint : incl0 z = P.iSigma p := by
      rw [← hpz]
      exact hPhysical p
    refine ⟨nu p,?_,?_⟩
    · rw [← hpz]
      exact hAlphaNu p
    · rw [hPoint]
      exact hNuContact p (by rw [← hPoint]; exact hz)
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  have hPointwise : ∀ z : W0,
      0 < alpha z (V z) ∧ ⟪incl0 z,V z⟫_ℝ = a z * (1 - ‖incl0 z‖ ^ 2) := by
    intro z
    exact projected_riesz_positive (incl0 z) (alpha z) (hBall z) (hAlphaNZ z)
      (hContactDirection z)
  have hKappa : ∀ z : W0, 0 < kappa z ∧
      ∀ t : ℝ, |t| ≤ 1 → 0 < 1 - 2 * t * kappa z * a z := by
    intro z
    exact scaled_time_factor (a z)
  have hn : Continuous n := (InnerProductSpace.toDual ℝ E4).symm.continuous.comp hAlphaCont
  have ha : Continuous a := hSmooth.continuous.inner hn
  have hV : Continuous V := hn.sub (ha.smul hSmooth.continuous)
  have hk : Continuous kappa := continuous_const.div
    (continuous_const.add (continuous_const.mul ha.abs))
    (fun z => ne_of_gt (by positivity : 0 < 1 + 2 * |a z|))
  have hWvec : Continuous Wvec := hk.smul hV
  have hH : Continuous H := normalized_family_continuous incl0 Wvec hSmooth.continuous hWvec
  have hAlphaW : ∀ z : W0, 0 < alpha z (Wvec z) := by
    intro z
    dsimp only [Wvec]
    rw [map_smul,smul_eq_mul]
    exact mul_pos (hKappa z).1 (hPointwise z).1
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
      (hBall z) (hScaledInner z) (hKappa z).2
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  refine ⟨hWvec,hH,fun z => (hKappa z).1,hAlphaW,?_,?_,?_,?_,?_⟩
  · intro z
    simp [HOut]
  · intro t z ht
    exact (hFamily z).1 t ht
  · intro t z hz
    exact (hFamily z).2.1 t hz
  · intro t z ht hz
    exact (hFamily z).2.2 t ht hz
  · intro z
    exact normalized_curve_derivative (incl0 z) (Wvec z)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalW0BallPreservingFamily

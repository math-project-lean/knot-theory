import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0BallPreservingFamily
import KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A single original-P Riesz-family consumer with a common nonzero-time
separation interval. The accepted parents and their physical coordinates are
preserved. Native execution waits for Root model gate and registration. -/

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
open KnotHolonomy.ProofExecution20261021.Task0304OriginalW0BallPreservingFamily
open KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily

/-- An elementary scalar estimate at every nonnegative argument. -/
private theorem normalized_inverse_sqrt_gap (q : ℝ) (hq : 0 ≤ q) :
    |(Real.sqrt (1 + q))⁻¹ - 1| ≤ q := by
  let r : ℝ := Real.sqrt (1 + q)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hs1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hsq : r ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
  have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr0)
  have hgap1 : 1 - r⁻¹ ≤ r - 1 := by
    have h := mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hr1)
    nlinarith
  have hgap2 : r - 1 ≤ q := by
    have h := mul_nonneg hr0.le (sub_nonneg.mpr hr1)
    nlinarith
  change |r⁻¹ - 1| ≤ q
  rw [abs_of_nonpos (sub_nonpos.mpr hs1)]
  linarith

/-- Uniform quadratic remainder of the literal normalized family. -/
private theorem normalized_remainder_bound
    (p v : E4) (M t : ℝ)
    (hp : ‖p‖ ≤ 1) (hM : 1 ≤ M) (hv : ‖v‖ ≤ M) (ht : |t| ≤ 1) :
    ‖(Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ • (p + t • v) - p - t • v‖ ≤
      (M ^ 2 * (1 + M)) * t ^ 2 := by
  let s : ℝ := (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hM2 : ‖v‖ ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (norm_nonneg v) hM0).mpr hv
  have hscalar : |s - 1| ≤ t ^ 2 * M ^ 2 := by
    have hq : 0 ≤ t ^ 2 * ‖v‖ ^ 2 := mul_nonneg (sq_nonneg t) (sq_nonneg _)
    calc
      |s - 1| ≤ t ^ 2 * ‖v‖ ^ 2 := normalized_inverse_sqrt_gap _ hq
      _ ≤ t ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (sq_nonneg t)
  have htime : |t| * ‖v‖ ≤ M := by
    have h := mul_le_mul ht hv (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using h
  have hline : ‖p + t • v‖ ≤ 1 + M := by
    calc
      ‖p + t • v‖ ≤ ‖p‖ + ‖t • v‖ := norm_add_le _ _
      _ = ‖p‖ + |t| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + M := add_le_add hp htime
  have hrem : s • (p + t • v) - p - t • v =
      (s - 1) • (p + t • v) := by
    rw [sub_smul, one_smul]
    abel
  change ‖s • (p + t • v) - p - t • v‖ ≤ _
  rw [hrem, norm_smul, Real.norm_eq_abs]
  calc
    |s - 1| * ‖p + t • v‖ ≤ (t ^ 2 * M ^ 2) * (1 + M) :=
      mul_le_mul hscalar hline (norm_nonneg _) (mul_nonneg (sq_nonneg t) (sq_nonneg M))
    _ = (M ^ 2 * (1 + M)) * t ^ 2 := by ring

private theorem sep_compact_bounds
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (alpha : X → (E4 →L[ℝ] ℝ)) (v : X → E4)
    (halpha : Continuous alpha) (hv : Continuous v)
    (hpos : ∀ z : X, 0 < alpha z (v z)) :
    ∃ beta A M : ℝ, 0 < beta ∧ 1 ≤ A ∧ 1 ≤ M ∧
      (∀ z : X, beta ≤ alpha z (v z)) ∧
      (∀ z : X, ‖alpha z‖ ≤ A) ∧ (∀ z : X, ‖v z‖ ≤ M) := by
  have hcompact : IsCompact (Set.univ : Set X) := isCompact_univ
  obtain ⟨beta, hbeta, hbelow⟩ := hcompact.exists_forall_le'
    (halpha.clm_apply hv).continuousOn (fun z _ => hpos z)
  obtain ⟨A0, hA0⟩ := hcompact.exists_bound_of_continuousOn halpha.continuousOn
  obtain ⟨M0, hM0⟩ := hcompact.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨beta, max 1 A0, max 1 M0, hbeta, le_max_left _ _, le_max_left _ _,
    fun z => hbelow z (Set.mem_univ z), ?_, ?_⟩
  · intro z
    exact (hA0 z (Set.mem_univ z)).trans (le_max_right _ _)
  · intro z
    exact (hM0 z (Set.mem_univ z)).trans (le_max_right _ _)

/-- Internal collision assembly. The caller supplies both estimates from its
actual smooth inclusion and literal normalized formula before using this helper. -/
private theorem sep_avoidance_of_error_and_secant
    {X : Type u}
    (p v : X → E4) (alpha : X → (E4 →L[ℝ] ℝ))
    (H : ℝ × X → E4) (beta A M C : ℝ)
    (hbeta : 0 < beta) (hA : 1 ≤ A) (hM : 1 ≤ M) (hC : 0 < C)
    (hbelow : ∀ z : X, beta ≤ alpha z (v z))
    (halpha : ∀ z : X, ‖alpha z‖ ≤ A)
    (hv : ∀ z : X, ‖v z‖ ≤ M)
    (herror : ∀ (t : ℝ) (z : X), |t| ≤ 1 →
      ‖H (t,z) - p z - t • v z‖ ≤ C * t ^ 2)
    (hsecant : ∀ eta : ℝ, 0 < eta → ∃ r : ℝ, 0 < r ∧
      ∀ z z' : X, ‖p z' - p z‖ < r →
        |alpha z (p z' - p z)| ≤ eta * ‖p z' - p z‖) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ t : ℝ, 0 < |t| → |t| < eps →
        Disjoint (Set.range (fun z : X => H (t,z))) (Set.range p) := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let L : ℝ := M + C
  have hL : 0 < L := add_pos hMpos hC
  let eta : ℝ := beta / (4 * L)
  have heta : 0 < eta := div_pos hbeta (by positivity)
  obtain ⟨r, hr, hsecantR⟩ := hsecant eta heta
  let eps : ℝ := min 1 (min (beta / (2 * A * C)) (r / L))
  have heps : 0 < eps := by
    dsimp only [eps]
    apply lt_min zero_lt_one
    exact lt_min (div_pos hbeta (by positivity)) (div_pos hr hL)
  have heps1 : eps ≤ 1 := min_le_left _ _
  have hepsBeta : eps ≤ beta / (2 * A * C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hepsR : eps ≤ r / L :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hetaL : eta * L = beta / 4 := by
    dsimp only [eta]
    field_simp [ne_of_gt hL] <;> ring
  refine ⟨eps, heps, heps1, ?_⟩
  intro t htpos hteps
  have ht1 : |t| ≤ 1 := (lt_of_lt_of_le hteps heps1).le
  have htBeta : |t| < beta / (2 * A * C) := lt_of_lt_of_le hteps hepsBeta
  have htR : |t| < r / L := lt_of_lt_of_le hteps hepsR
  apply Set.disjoint_left.mpr
  intro y hyH hyP
  obtain ⟨z, rfl⟩ := hyH
  obtain ⟨z', hcollision⟩ := hyP
  let Delta : E4 := p z' - p z
  let R : E4 := H (t,z) - p z - t • v z
  have hDelta : Delta = t • v z + R := by
    dsimp only [Delta, R]
    rw [hcollision]
    abel
  have hR : ‖R‖ ≤ C * t ^ 2 := herror t z ht1
  have htsq : t ^ 2 ≤ |t| := by
    have ha := abs_nonneg t
    nlinarith [sq_abs t]
  have hdisp : ‖Delta‖ ≤ L * |t| := by
    calc
      ‖Delta‖ = ‖t • v z + R‖ := congrArg norm hDelta
      _ ≤ ‖t • v z‖ + ‖R‖ := norm_add_le _ _
      _ = |t| * ‖v z‖ + ‖R‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * M + C * t ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hv z) (abs_nonneg t)) hR
      _ ≤ L * |t| := by
        have hCsq := mul_le_mul_of_nonneg_left htsq hC.le
        dsimp only [L]
        nlinarith
  have hLtime : L * |t| < r := by
    have h := (lt_div_iff₀ hL).mp htR
    nlinarith
  have hchord : ‖p z' - p z‖ < r := lt_of_le_of_lt hdisp hLtime
  have hnormalDelta : |alpha z Delta| ≤ (beta / 4) * |t| := by
    have h := hsecantR z z' hchord
    change |alpha z Delta| ≤ eta * ‖Delta‖ at h
    calc
      |alpha z Delta| ≤ eta * ‖Delta‖ := h
      _ ≤ eta * (L * |t|) := mul_le_mul_of_nonneg_left hdisp heta.le
      _ = (beta / 4) * |t| := by rw [← mul_assoc, hetaL]
  have hnormalR : |alpha z R| ≤ (A * C) * t ^ 2 := by
    calc
      |alpha z R| = ‖alpha z R‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖alpha z‖ * ‖R‖ := (alpha z).le_opNorm _
      _ ≤ A * ‖R‖ := mul_le_mul_of_nonneg_right (halpha z) (norm_nonneg R)
      _ ≤ A * (C * t ^ 2) := mul_le_mul_of_nonneg_left hR hApos.le
      _ = (A * C) * t ^ 2 := by ring
  have hACtime : A * C * |t| < beta / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * A * C)).mp htBeta
    nlinarith
  have hRsmall : |alpha z R| < (beta / 2) * |t| := by
    apply lt_of_le_of_lt hnormalR
    calc
      (A * C) * t ^ 2 = (A * C * |t|) * |t| := by rw [← sq_abs t]; ring
      _ < (beta / 2) * |t| := mul_lt_mul_of_pos_right hACtime htpos
  have hAlphaEq : t * alpha z (v z) = alpha z Delta - alpha z R := by
    rw [hDelta, map_add, map_smul, smul_eq_mul]
    ring
  have hTransverse : |t| * beta ≤ |alpha z Delta| + |alpha z R| := by
    calc
      |t| * beta ≤ |t| * alpha z (v z) :=
        mul_le_mul_of_nonneg_left (hbelow z) (abs_nonneg t)
      _ = |t * alpha z (v z)| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hbeta (hbelow z))]
      _ = |alpha z Delta - alpha z R| := congrArg abs hAlphaEq
      _ = ‖alpha z Delta - alpha z R‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖alpha z Delta‖ + ‖alpha z R‖ := norm_sub_le _ _
      _ = |alpha z Delta| + |alpha z R| := by simp only [Real.norm_eq_abs]
  nlinarith [mul_pos hbeta htpos]


/-- Both estimates are derived here from the actual smooth inclusion and the
literal normalized formula before the collision calculation is consumed. -/
private theorem normalized_compact_family_separated
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X]
    (p : X → E4) (hp : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ p)
    (hemb : Topology.IsEmbedding p)
    (hrank : ∀ z : X, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) p z))
    (alpha : X → (E4 →L[ℝ] ℝ)) (halpha : Continuous alpha)
    (hann : ∀ z : X, (alpha z).comp (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) p z) = 0)
    (v : X → E4) (hv : Continuous v)
    (hpos : ∀ z : X, 0 < alpha z (v z)) (hball : ∀ z : X, ‖p z‖ ≤ 1) :
    let H : ℝ × X → E4 := fun q =>
      (Real.sqrt (1 + q.1 ^ 2 * ‖v q.2‖ ^ 2))⁻¹ • (p q.2 + q.1 • v q.2)
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ t : ℝ, 0 < |t| → |t| < eps →
        Disjoint (Set.range (fun z : X => H (t,z))) (Set.range p) := by
  intro H
  obtain ⟨beta, A, M, hbeta, hA, hM, hbelow, hAlphaBound, hvBound⟩ :=
    sep_compact_bounds alpha v halpha hv hpos
  let C : ℝ := M ^ 2 * (1 + M)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have herror : ∀ (t : ℝ) (z : X), |t| ≤ 1 →
      ‖H (t,z) - p z - t • v z‖ ≤ C * t ^ 2 := by
    intro t z ht
    exact normalized_remainder_bound (p z) (v z) M t (hball z) hM (hvBound z) ht
  have hsecant := compact_transverse_secant p hp hemb hrank alpha halpha hann
  exact sep_avoidance_of_error_and_secant p v alpha H beta A M C
    hbeta hA hM hC hbelow hAlphaBound hvBound herror hsecant

/-- One call retains the entire original-P tuple and its explicit normalized
family, then supplies an actual common interval avoiding the same W0 image. -/
theorem ball_safe_packet_actual_original_w0_separated_ball_family :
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
                        ∀ t : ℝ, 0 < |t| → |t| < eps →
                          Disjoint (Set.range (fun z : W0 => H (t,z)))
                            (Set.range incl0) := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv⟩ :=
      ball_safe_packet_actual_original_w0_ball_preserving_family e c m hm h2 w P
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
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  have hSeparate : ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      ∀ t : ℝ, 0 < |t| → |t| < eps →
        Disjoint (Set.range (fun z : W0 => H (t,z))) (Set.range incl0) :=
    normalized_compact_family_separated incl0 hSmooth hEmbedding hRank
      alpha hAlphaCont hAlphaAnn Wvec hWvec hAlphaW hBall
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  exact ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,hSeparate⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily

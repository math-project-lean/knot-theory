import KnotHolonomy.ProofExecution20261113.SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs
import KnotHolonomy.ProofExecution20261113.SpatialWeakJetsKeepTheirActualCenteredChart
import KnotHolonomy.ProofExecution20261113.SpatialWeakSymmetricJetsHaveTheirActualMollifiedClosedRows
import KnotHolonomy.ProofExecution20261113.SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialRegularWeakJetsHaveTheirActualLocalPrimitive

def ExpectedWholeB2421 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := μ.restrict O
    ∀ (u : Lp E 2 ν) (d : Lp V 2 ν),
      (∀ᵐ x ∂ν, ∀ i j : Fin 3, d x (i,j) = d x (j,i)) →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i j : Fin 3,
          (∫ x, u x j * D i φ x ∂ν) = -(∫ x, d x (i,j) * φ x ∂ν)) →
      ∀ a ∈ O, ∃ (r : ℝ) (f : E → ℝ),
        0 < r ∧ Metric.closedBall a r ⊆ O ∧ ContinuousOn f (Metric.ball a r) ∧
        (∀ x ∉ Metric.ball a r, f x = 0) ∧
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball a r →
          ∀ i : Fin 3,
            Integrable (fun x => f x * D i φ x) ν ∧
            Integrable (fun x => u x i * φ x) ν ∧
            (∫ x, f x * D i φ x ∂ν) = -(∫ x, u x i * φ x ∂ν)

open SpatialWeakChartCentersHaveTheirActualNestedCubeCutoffs (the_spatial_weak_chart_centers_have_their_actual_nested_cube_cutoffs)
open SpatialWeakJetsKeepTheirActualCenteredChart (the_spatial_weak_jets_keep_their_actual_centered_chart)
open SpatialWeakSymmetricJetsHaveTheirActualMollifiedClosedRows (the_spatial_weak_symmetric_jets_have_their_actual_mollified_closed_rows)
open SpatialClosedMollifierLimitsHaveTheirActualContinuousPrimitive (spatial_closed_mollifier_limits_have_their_actual_continuous_primitive)

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Function Filter

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Jet3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev directional (i : Fin 3) (φ : E3 → ℝ) (x : E3) :=
  fderiv ℝ φ x (basis3 i)

private abbrev cube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ Icc (-r) r}
private abbrev openCube (r : ℝ) : Set E3 := {x | ∀ i : Fin 3, x i ∈ Ioo (-r) r}

private theorem cube_closed (r : ℝ) : IsClosed (cube r) := by
  have h : cube r = ⋂ i : Fin 3, (fun x : E3 => x i) ⁻¹' Icc (-r) r := by
    ext x
    simp only [cube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private theorem open_cube_open (r : ℝ) : IsOpen (openCube r) := by
  have h : openCube r = ⋂ i : Fin 3, (fun x : E3 => x i) ⁻¹' Ioo (-r) r := by
    ext x
    simp only [openCube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private theorem half_cube_in_open_cube {r : ℝ} (hr : 0 < r) :
    cube (r / 2) ⊆ openCube r := by
  intro x hx i
  obtain ⟨h₁,h₂⟩ := hx i
  exact ⟨by linarith, by linarith⟩

private theorem open_cube_in_cube (r : ℝ) : openCube r ⊆ cube r :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

private theorem half_cube_of_scaled {r : ℝ} {x : E3} (hx : (2 : ℝ) • x ∈ cube r) :
    x ∈ cube (r / 2) := by
  intro i
  have hi := hx i
  change -r ≤ 2 * x i ∧ 2 * x i ≤ r at hi
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem scaled_ball_mem {r : ℝ} {x : E3} (hx : x ∈ Metric.ball (0 : E3) (r / 4)) :
    (2 : ℝ) • x ∈ Metric.ball (0 : E3) (r / 2) := by
  have hx' : ‖x‖ < r / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith

private theorem scaled_cutoff {r : ℝ} {ξ : E3 → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξK : HasCompactSupport ξ) (hξQ : tsupport ξ ⊆ cube r)
    (hξOne : ∀ x ∈ Metric.ball (0 : E3) (r / 2), ξ x = 1) :
    let ζ := fun x : E3 => ξ ((2 : ℝ) • x)
    ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ cube (r / 2) ∧
      ∀ x ∈ Metric.ball (0 : E3) (r / 4), ζ x = 1 := by
  intro ζ
  let L : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have hScale : ContDiff ℝ ∞ (fun x : E3 => (2 : ℝ) • x) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : E3 => (2 : ℝ))).smul contDiff_id
  have hSmooth : ContDiff ℝ ∞ ζ := hξ.comp hScale
  have hCompact : HasCompactSupport ζ := hξK.comp_homeomorph L
  have hSupp : tsupport ζ ⊆ (fun x : E3 => (2 : ℝ) • x) ⁻¹' tsupport ξ :=
    tsupport_comp_subset_preimage ξ L.continuous
  exact ⟨hSmooth, hCompact, fun _ hx => half_cube_of_scaled (hξQ (hSupp hx)),
    fun x hx => hξOne _ (scaled_ball_mem hx)⟩

private theorem centered_dist (a x : E3) : dist (a + x) a = dist x 0 := by
  simp only [dist_eq_norm, add_sub_cancel_left, sub_zero]

private theorem shift_closedBall_inside {a : E3} {O : Set E3} {R r : ℝ}
    (hR : r ≤ R) (h : Metric.closedBall (0 : E3) R ⊆ (fun x => a + x) ⁻¹' O) :
    Metric.closedBall a r ⊆ O := by
  intro y hy
  have hz : y - a ∈ Metric.closedBall (0 : E3) R := by
    change dist (y - a) 0 ≤ R
    rw [dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_closedBall.mp hy).trans hR
  have hy' := h hz
  change a + (y - a) ∈ O at hy'
  rwa [add_comm a, sub_add_cancel] at hy'

private theorem centered_test_derivative (a : E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (x : E3) :
    directional i (fun z => φ (a + z)) x = directional i φ (a + x) := by
  have hAdd : HasFDerivAt (fun z : E3 => a + z) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).const_add a
  have hD := DFunLike.congr_fun
    ((hφ.differentiable (by simp) (a + x)).hasFDerivAt.comp x hAdd).fderiv (basis3 i)
  change fderiv ℝ (φ ∘ fun z : E3 => a + z) x (basis3 i) =
    fderiv ℝ φ (a + x) (basis3 i)
  simpa only [ContinuousLinearMap.comp_id] using hD

private theorem centered_test_support (a : E3) {r : ℝ} {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (hφA : tsupport φ ⊆ Metric.ball a r) :
    let ψ := fun z : E3 => φ (a + z)
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (0 : E3) r := by
  intro ψ
  let P := Homeomorph.addLeft a
  have hSmooth : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add contDiff_id)
  have hCompact : HasCompactSupport ψ := hφK.comp_homeomorph P
  have hPre : tsupport ψ ⊆ (fun z => a + z) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ P.continuous
  refine ⟨hSmooth, hCompact, fun z hz => ?_⟩
  have hBall : dist (a + z) a < r := hφA (hPre hz)
  rw [centered_dist] at hBall
  exact hBall

private theorem lift_supported_integral {μ : Measure E3} {Q : Set E3} (hQ : MeasurableSet Q)
    {F : E3 → ℝ} (hF : Integrable F (μ.restrict Q)) (hZero : ∀ x ∉ Q, F x = 0) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = ∫ x in Q, F x ∂μ := by
  have hI : Q.indicator F = F := by
    funext x
    by_cases hx : x ∈ Q
    · exact indicator_of_mem hx F
    · rw [indicator_of_notMem hx, hZero x hx]
  have hOn : IntegrableOn F Q μ := hF
  exact ⟨by simpa only [hI] using hOn.integrable_indicator hQ,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).symm⟩

private theorem transport_local_primitive
    {O Q : Set E3} (hQ : MeasurableSet Q) {a : E3} {r : ℝ}
    (hBallQ : Metric.ball (0 : E3) r ⊆ Q) (hQO : Q ⊆ (fun x => a + x) ⁻¹' O)
    {u ua uq : E3 → E3} {f : E3 → ℝ}
    (hP : MeasurePreserving (fun z : E3 => a + z)
      ((volume : Measure E3).restrict ((fun z => a + z) ⁻¹' O)) (volume.restrict O))
    (hUA : ua =ᵐ[(volume : Measure E3).restrict ((fun z => a + z) ⁻¹' O)] fun z => u (a + z))
    (hUQ : uq =ᵐ[(volume : Measure E3).restrict Q] ua)
    (hF : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball 0 r →
      ∀ i : Fin 3,
        Integrable (fun z => f z * directional i ψ z) ((volume : Measure E3).restrict Q) ∧
        Integrable (fun z => uq z i * ψ z) ((volume : Measure E3).restrict Q) ∧
        (∫ z in Q, f z * directional i ψ z ∂volume) = -(∫ z in Q, uq z i * ψ z ∂volume)) :
    ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball a r →
      ∀ i : Fin 3,
        Integrable (fun y => f (y - a) * directional i φ y) ((volume : Measure E3).restrict O) ∧
        Integrable (fun y => u y i * φ y) ((volume : Measure E3).restrict O) ∧
        (∫ y in O, f (y - a) * directional i φ y ∂volume) = -(∫ y in O, u y i * φ y ∂volume) := by
  intro φ hφ hφK hφA i
  let ν := (volume : Measure E3).restrict O
  let νa := (volume : Measure E3).restrict ((fun z => a + z) ⁻¹' O)
  let νQ := (volume : Measure E3).restrict Q
  let ψ (z : E3) := φ (a + z)
  obtain ⟨hψ, hψK, hψA⟩ := centered_test_support a hφ hφK hφA
  let F (z : E3) := f z * directional i ψ z
  let G (z : E3) := ua z i * ψ z
  let F₀ (y : E3) := f (y - a) * directional i φ y
  let G₀ (y : E3) := u y i * φ y
  obtain ⟨hFQ, hGQ, hEq⟩ := hF ψ hψ hψK hψA i
  have hQeq : νa.restrict Q = νQ := Measure.restrict_restrict_of_subset hQO
  have hFZero (z : E3) (hz : z ∉ Q) : F z = 0 := by
    have hSupp : tsupport (directional i ψ) ⊆ Q :=
      (tsupport_fderiv_apply_subset ℝ (basis3 i)).trans (hψA.trans hBallQ)
    change f z * directional i ψ z = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hSupp h)), mul_zero]
  have hGZero (z : E3) (hz : z ∉ Q) : G z = 0 := by
    have hzZero : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hBallQ (hψA h)))
    change ua z i * ψ z = 0
    rw [hzZero, mul_zero]
  have hGQeq : (fun z => uq z i * ψ z) =ᵐ[νQ] G :=
    hUQ.mono (fun z h => congrArg (fun v : E3 => v i * ψ z) h)
  have hFQ' : Integrable F (νa.restrict Q) := by rw [hQeq]; exact hFQ
  have hGQ' : Integrable G (νa.restrict Q) := by rw [hQeq]; exact hGQ.congr hGQeq
  obtain ⟨hFA, hFAInt⟩ := lift_supported_integral hQ hFQ' hFZero
  obtain ⟨hGA, hGAInt⟩ := lift_supported_integral hQ hGQ' hGZero
  have hCentered : (∫ z, F z ∂νa) = -(∫ z, G z ∂νa) := by
    rw [hFAInt, hGAInt]
    change (∫ z, F z ∂(νa.restrict Q)) = -(∫ z, G z ∂(νa.restrict Q))
    rw [hQeq, ← integral_congr_ae hGQeq]
    exact hEq
  have hEmb : MeasurableEmbedding (fun z : E3 => a + z) := (Homeomorph.addLeft a).measurableEmbedding
  have hFBack : F = fun z => F₀ (a + z) := by
    funext z
    change f z * directional i (fun t : E3 => φ (a + t)) z = f (a + z - a) * directional i φ (a + z)
    rw [add_sub_cancel_left, centered_test_derivative a hφ]
  have hGBack : G =ᵐ[νa] fun z => G₀ (a + z) := hUA.mono (fun z hz =>
    congrArg (fun v : E3 => v i * φ (a + z)) hz)
  have hF₀ : Integrable F₀ ν := by
    apply (hP.integrable_comp_emb hEmb).1
    change Integrable (fun z => F₀ (a + z)) νa
    rw [← hFBack]
    exact hFA
  have hG₀ : Integrable G₀ ν :=
    (hP.integrable_comp_emb hEmb).1 (hGA.congr hGBack)
  have hFI : (∫ z, F z ∂νa) = ∫ y, F₀ y ∂ν := by
    rw [hFBack]
    exact hP.integral_comp hEmb F₀
  have hGI : (∫ z, G z ∂νa) = ∫ y, G₀ y ∂ν :=
    (integral_congr_ae hGBack).trans (hP.integral_comp hEmb G₀)
  exact ⟨hF₀, hG₀, hFI.symm.trans (hCentered.trans (congrArg Neg.neg hGI))⟩

set_option maxHeartbeats 13000000 in
theorem spatial_regular_weak_jets_have_their_actual_local_primitive :
    ExpectedWholeB2421 := by
  intro O hO hOC ν u d hSymm hWeak a ha
  let P : E3 → E3 := fun x => a + x
  let Oa := P ⁻¹' O
  let νa := (volume : Measure E3).restrict Oa
  obtain ⟨hPres, hOa, hOCa, hValue⟩ :=
    the_spatial_weak_jets_keep_their_actual_centered_chart O hO a
  obtain ⟨ua, hUA, _, _, hJet⟩ := hValue u
  obtain ⟨da, _, _, hDSymm, hDWeak⟩ := hJet d
  obtain ⟨r, hr, _, hLargeBallQ, hLargeQW, hFour, hBuffer, _, ξ, η, _, _, _, _,
    hξ, hξK, hξQ, hξOne, hη, hηK, hηW, hηOne⟩ :=
    the_spatial_weak_chart_centers_have_their_actual_nested_cube_cutoffs O hO a ha
  let Wide := Metric.ball (0 : E3) (3 * r)
  let Plateau := openCube r
  let Q := cube (r / 2)
  let A := Metric.ball (0 : E3) (r / 4)
  let νQ := (volume : Measure E3).restrict Q
  let ζ : E3 → ℝ := fun x => ξ ((2 : ℝ) • x)
  have hWideOa : Wide ⊆ Oa := by
    intro x hx
    exact hBuffer x hx (Metric.mem_closedBall_self hr.le)
  have hPlateauWide : Plateau ⊆ Wide := (open_cube_in_cube r).trans hLargeQW
  have hQPlateau : Q ⊆ Plateau := half_cube_in_open_cube hr
  have hQWide : Q ⊆ Wide := hQPlateau.trans hPlateauWide
  have hAQ : A ⊆ Q := fun _ hx => half_cube_of_scaled (hLargeBallQ (scaled_ball_mem hx))
  have hQmeas : MeasurableSet Q := (cube_closed (r / 2)).measurableSet
  have hWideZero : (0 : E3) ∈ Wide := Metric.mem_ball_self (by positivity)
  have hηPlateau : ∀ x ∈ Plateau, η x = 1 := fun x hx => hηOne x (open_cube_in_cube r hx)
  obtain ⟨hζ, hζK, hζQ, hζA⟩ := scaled_cutoff hξ hξK hξQ hξOne
  obtain ⟨_, κ, _, _, _, hSmooth, hRows, hRestrict⟩ :=
    the_spatial_weak_symmetric_jets_have_their_actual_mollified_closed_rows
      Oa Wide hOa (hOCa hOC) Metric.isOpen_ball hWideOa r hr hBuffer
      ua da (hDSymm hSymm) (hDWeak hWeak)
  let U (n : ℕ) (x : E3) : E3 :=
    WithLp.toLp 2 (fun i : Fin 3 => ∫ y, ua y i * κ n (x - y) ∂νa)
  let H (n : ℕ) (x : E3) : Jet3 :=
    WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => ∫ y, da y ij * κ n (x - y) ∂νa)
  obtain ⟨uQ, dQ, sU, sH, hUQ, _, hRep, hSU, hSH⟩ := hRestrict Q hQmeas hQWide
  let h (n : ℕ) (i : Fin 3) : Lp ℝ 2 νQ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i,i)).compLpL 2 νQ (sH n)
  have hClosed (n : ℕ) (x : E3) (hx : x ∈ Wide) (i j : Fin 3) :
      directional i (fun z => U n z j) x = directional j (fun z => U n z i) x := by
    obtain ⟨hij, hFlip⟩ := hRows n x hx i j
    exact hij.trans (hFlip.trans (hRows n x hx j i).1.symm)
  have hDiagRep (n : ℕ) (i : Fin 3) : (fun x => h n i x) =ᵐ[νQ]
      directional i (fun z => U n z i) := by
    let L : Jet3 →L[ℝ] ℝ := EuclideanSpace.proj (i,i)
    filter_upwards [L.coeFn_compLpL (sH n), (hRep n).2, ae_restrict_mem hQmeas] with x h₁ h₂ hx
    change (L.compLpL 2 νQ (sH n)) x = directional i (fun z => U n z i) x
    rw [h₁, h₂]
    exact (hRows n x (hQWide hx) i i).1.symm
  have hCauchy (i : Fin 3) : CauchySeq (fun n => h n i) := by
    let L : Jet3 →L[ℝ] ℝ := EuclideanSpace.proj (i,i)
    exact (((L.compLpL 2 νQ).continuous.tendsto dQ).comp hSH).cauchySeq
  obtain ⟨f, hfC, _, hfZero, hfWeak⟩ :=
    spatial_closed_mollifier_limits_have_their_actual_continuous_primitive
      (r / 2) (by positivity) Wide Plateau A Metric.isOpen_ball (convex_ball _ _)
      hWideZero (open_cube_open r) hPlateauWide hQPlateau Metric.isOpen_ball hAQ
      η ζ hη hηK hηW hηPlateau hζ hζK hζQ hζA
      uQ U sU h (fun n => (hSmooth n).1) hClosed (fun n => (hRep n).1)
      hSU hDiagRep hCauchy
  have hShift (y : E3) : y - a ∈ A ↔ y ∈ Metric.ball a (r / 4) := by
    change dist (y - a) 0 < r / 4 ↔ dist y a < r / 4
    rw [dist_zero_right, dist_eq_norm]
  let f₀ (y : E3) := f (y - a)
  refine ⟨r / 4, f₀, by positivity, shift_closedBall_inside (by linarith) hFour, ?_, ?_, ?_⟩
  · have hShiftC : Continuous (fun y : E3 => y - a) := continuous_id.sub continuous_const
    exact hfC.comp hShiftC.continuousOn (fun y hy => (hShift y).2 hy)
  · exact fun y hy => hfZero (y - a) (mt (hShift y).1 hy)
  · exact transport_local_primitive hQmeas hAQ (hQWide.trans hWideOa)
      hPres hUA hUQ hfWeak

end KnotHolonomy.ProofExecution20261113.SpatialRegularWeakJetsHaveTheirActualLocalPrimitive

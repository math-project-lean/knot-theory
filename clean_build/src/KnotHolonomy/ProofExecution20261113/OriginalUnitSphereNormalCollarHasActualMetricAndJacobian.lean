import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B954:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B215_AND_PINNED_HAAR_METRIC"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev N : X := b n
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev B := Metric.ball (0 : X) 1
private abbrev S := Metric.sphere (0 : X) 1
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev V (O : OMap) : Set X := {x | 0 < inner ℝ x (O N)}
private abbrev height (z : X) := Real.sqrt (1 - ‖tang z‖ ^ 2)
private abbrev graph (z : X) := tang z + height z • N
private abbrev θ (O : OMap) (z : X) := O (graph z)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev J (O : OMap) (x : X) :=
  tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • N
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev G (O : OMap) (z : X) : Mat :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))

private def tL : X →L[ℝ] ℝ := innerSL ℝ N
private def tangL : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - tL.smulRight N

private theorem tL_apply (z : X) : tL z = t z :=
  real_inner_comm z N

private theorem tangL_apply (z : X) : tangL z = tang z := by
  change z - tL z • N = _
  rw [tL_apply]

private abbrev onb := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem onb_apply (i : Fin 4) : onb i = b i := by
  rw [onb, EuclideanSpace.basisFun_apply]
  rfl

private theorem inner_b (i j : Fin 4) : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  simpa only [onb_apply] using orthonormal_iff_ite.mp onb.orthonormal i j

private theorem norm_N : ‖N‖ = 1 := by
  change ‖b n‖ = 1
  rw [← onb_apply]
  exact onb.orthonormal.norm_eq_one n

private theorem tN : t N = 1 := by
  change inner ℝ N N = 1
  rw [real_inner_self_eq_norm_sq, norm_N, one_pow]

private theorem t_zero : t 0 = 0 := inner_zero_left _
private theorem tang_zero : tang 0 = 0 := by simp only [tang, t_zero, zero_smul, sub_zero]

private theorem t_smul (a : ℝ) (z : X) : t (a • z) = a * t z := real_inner_smul_left ..
private theorem t_add (z w : X) : t (z + w) = t z + t w := inner_add_left ..
private theorem t_sub (z w : X) : t (z - w) = t z - t w := inner_sub_left ..

private theorem t_tang (z : X) : t (tang z) = 0 := by
  rw [tang, t_sub, t_smul, tN, mul_one, sub_self]

private theorem tang_smul_N (a : ℝ) : tang (a • N) = 0 := by
  rw [tang, t_smul, tN, mul_one, sub_self]

private theorem tang_add (z w : X) : tang (z+w) = tang z + tang w := by
  simp only [← tangL_apply, map_add]

private theorem tang_tang (z : X) : tang (tang z) = tang z := by
  rw [tang, t_tang, zero_smul, sub_zero]

private theorem split (z : X) : tang z + t z • N = z := sub_add_cancel _ _

private theorem norm_split (z : X) : ‖z‖ ^ 2 = ‖tang z‖ ^ 2 + t z ^ 2 := by
  have hperp : inner ℝ (tang z) (t z • N) = 0 := by
    rw [real_inner_smul_right]
    change t z * t (tang z) = _
    rw [t_tang, mul_zero]
  calc
    ‖z‖ ^ 2 = ‖tang z + t z • N‖ ^ 2 := congrArg (fun x : X => ‖x‖ ^ 2) (split z).symm
    _ = ‖tang z‖ ^ 2 + ‖t z • N‖ ^ 2 :=
      by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hperp
    _ = _ := by rw [norm_smul, norm_N, mul_one, Real.norm_eq_abs, sq_abs]

private theorem t_smooth : ContDiff ℝ ∞ t := by
  rw [show t = (tL : X → ℝ) from funext fun z => (tL_apply z).symm]
  exact tL.contDiff

private theorem tang_smooth : ContDiff ℝ ∞ tang := by
  rw [show tang = (tangL : X → X) from funext fun z => (tangL_apply z).symm]
  exact tangL.contDiff

private theorem U_open : IsOpen U := (isOpen_lt tang_smooth.continuous.norm continuous_const).inter
  (isOpen_lt t_smooth.continuous continuous_const)

private theorem zero_U : (0 : X) ∈ U := by simp [U]

private theorem V_open (O : OMap) : IsOpen (V O) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

private theorem V_ne_zero {O : OMap} {x : X} (hx : x ∈ V O) : x ≠ 0 := by
  intro h
  subst x
  simp [V] at hx

private theorem radicand_pos {z : X} (hz : z ∈ U) : 0 < 1 - ‖tang z‖ ^ 2 := by
  have hz' : ‖tang z‖ < 1 := hz.1
  nlinarith [norm_nonneg (tang z)]

private theorem height_pos {z : X} (hz : z ∈ U) : 0 < height z := Real.sqrt_pos.2 (radicand_pos hz)

private theorem graph_t (z : X) : t (graph z) = height z := by
  rw [graph, t_add, t_tang, t_smul, tN, mul_one, zero_add]

private theorem graph_tang (z : X) : tang (graph z) = tang z := by
  rw [graph, tang_add, tang_tang, tang_smul_N, add_zero]

private theorem graph_norm {z : X} (hz : z ∈ U) : ‖graph z‖ = 1 := by
  have h := norm_split (graph z)
  rw [graph_t, graph_tang, height, Real.sq_sqrt (radicand_pos hz).le] at h
  nlinarith [norm_nonneg (graph z)]

private theorem theta_norm (O : OMap) {z : X} (hz : z ∈ U) : ‖θ O z‖ = 1 := by
  rw [θ, O.norm_map, graph_norm hz]

private theorem F_norm (O : OMap) {z : X} (hz : z ∈ U) : ‖F O z‖ = 1 - t z := by
  rw [F, norm_smul, theta_norm O hz, mul_one, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hz.2)]

private theorem F_ball (O : OMap) {z : X} (hz : z ∈ U) : F O z ∈ B ↔ 0 < t z := by
  simp only [B, Metric.mem_ball, dist_zero_right, F_norm O hz]
  constructor <;> intro h <;> linarith

private theorem F_sphere (O : OMap) {z : X} (hz : z ∈ U) : F O z ∈ S ↔ t z = 0 := by
  simp only [S, Metric.mem_sphere, dist_zero_right, F_norm O hz]
  constructor <;> intro h <;> linarith

private theorem F_maps (O : OMap) : MapsTo (F O) U (V O) := by
  intro z hz
  change 0 < inner ℝ ((1 - t z) • O (graph z)) (O N)
  rw [real_inner_smul_left, O.inner_map_map, ← t, graph_t]
  exact mul_pos (sub_pos.mpr hz.2) (height_pos hz)

private theorem height_smooth : ContDiffOn ℝ ∞ height U :=
  (contDiffOn_const.sub (tang_smooth.norm_sq ℝ).contDiffOn).sqrt
    (fun _ hz => (radicand_pos hz).ne')

private theorem theta_smooth (O : OMap) : ContDiffOn ℝ ∞ (θ O) U :=
  O.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
    (tang_smooth.contDiffOn.add (height_smooth.smul contDiffOn_const))

private theorem F_smooth (O : OMap) : ContDiffOn ℝ ∞ (F O) U :=
  (contDiffOn_const.sub t_smooth.contDiffOn).smul (theta_smooth O)

private theorem J_smooth (O : OMap) : ContDiffOn ℝ ∞ (J O) (V O) := by
  have hNorm : ContDiffOn ℝ ∞ (fun x : X => ‖x‖) (V O) :=
    contDiffOn_id.norm ℝ (fun _ hx => V_ne_zero hx)
  have hDir : ContDiffOn ℝ ∞ (fun x : X => ‖x‖⁻¹ • x) (V O) :=
    (hNorm.inv (fun _ hx => norm_ne_zero_iff.mpr (V_ne_zero hx))).smul contDiffOn_id
  exact (tang_smooth.comp_contDiffOn
    (O.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hDir)).add
      ((contDiffOn_const.sub hNorm).smul contDiffOn_const)

private theorem J_F (O : OMap) {z : X} (hz : z ∈ U) : J O (F O z) = z := by
  have hr : 1 - t z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have hDir : ‖F O z‖⁻¹ • F O z = θ O z := by
    rw [F_norm O hz, F, smul_smul, inv_mul_cancel₀ hr, one_smul]
  rw [J, hDir, F_norm O hz, θ, LinearIsometryEquiv.symm_apply_apply, graph_tang]
  rw [show 1 - (1 - t z) = t z by ring]
  exact split z

private theorem J_data (O : OMap) {x : X} (hx : x ∈ V O) :
    J O x ∈ U ∧ F O (J O x) = x := by
  let y : X := O.symm (‖x‖⁻¹ • x)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr (V_ne_zero hx)
  have hyN : ‖y‖ = 1 := by
    simp only [y, O.symm.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hyt : 0 < t y := by
    change 0 < inner ℝ (O.symm (‖x‖⁻¹ • x)) N
    rw [← O.inner_map_map, O.apply_symm_apply, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hr) hx
  have hyy := norm_split y
  rw [hyN] at hyy
  have hTang : ‖tang y‖ < 1 := by
    nlinarith [norm_nonneg (tang y), sq_pos_of_pos hyt]
  have hJt : t (J O x) = 1 - ‖x‖ := by
    change t (tang y + (1 - ‖x‖) • N) = _
    rw [t_add, t_tang, t_smul, tN, mul_one, zero_add]
  have hJτ : tang (J O x) = tang y := by
    change tang (tang y + (1 - ‖x‖) • N) = _
    rw [tang_add, tang_tang, tang_smul_N, add_zero]
  have hJU : J O x ∈ U := by
    show ‖tang (J O x)‖ < 1 ∧ t (J O x) < 1
    rw [hJτ, hJt]
    exact ⟨hTang, by linarith⟩
  have hJh : height (J O x) = t y := by
    rw [height, hJτ, show 1 - ‖tang y‖ ^ 2 = (t y)^2 by linarith, Real.sqrt_sq hyt.le]
  have hGraph : graph (J O x) = y := by
    rw [graph, hJτ, hJh]
    exact split y
  refine ⟨hJU, ?_⟩
  rw [F, θ, hJt, hGraph, show 1 - (1 - ‖x‖) = ‖x‖ by ring,
    show O y = ‖x‖⁻¹ • x from O.apply_symm_apply _, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

run_cmd recordBoundary "SAME_SMOOTH_MAPS_AND_LITERAL_INVERSE"

private def heightL (z : X) : X →L[ℝ] ℝ :=
  (1 / (2 * height z)) • (0 - 2 • (innerSL ℝ (tang z)).comp tangL)

private def thetaL (O : OMap) (z : X) : X →L[ℝ] X :=
  O.toLinearIsometry.toContinuousLinearMap.comp (tangL + (heightL z).smulRight N)

private theorem has_tang (z : X) : HasFDerivAt tang tangL z := by
  rw [show tang = (tangL : X → X) from funext fun z => (tangL_apply z).symm]
  exact tangL.hasFDerivAt

private theorem has_t (z : X) : HasFDerivAt t tL z := by
  rw [show t = (tL : X → ℝ) from funext fun z => (tL_apply z).symm]
  exact tL.hasFDerivAt

private theorem has_height {z : X} (hz : z ∈ U) : HasFDerivAt height (heightL z) z :=
  ((hasFDerivAt_const (1 : ℝ) z).sub (has_tang z).norm_sq).sqrt (radicand_pos hz).ne'

private theorem has_theta (O : OMap) {z : X} (hz : z ∈ U) :
    HasFDerivAt (θ O) (thetaL O z) z :=
  O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
    ((has_tang z).add ((has_height hz).smul_const N))

private theorem has_F (O : OMap) {z : X} (hz : z ∈ U) :
    HasFDerivAt (F O) ((1 - t z) • thetaL O z + (0 - tL).smulRight (θ O z)) z :=
  ((hasFDerivAt_const (1 : ℝ) z).sub (has_t z)).fun_smul (has_theta O hz)

private theorem tang_N : tang N = 0 := by
  rw [tang, tN, one_smul, sub_self]

private theorem thetaL_N (O : OMap) (z : X) : thetaL O z N = 0 := by
  have hL : tangL N = 0 := (tangL_apply N).trans tang_N
  simp [thetaL, heightL, hL]

private theorem D_apply (O : OMap) {z : X} (hz : z ∈ U) (w : X) :
    D O z w = (1 - t z) • thetaL O z w + (-t w) • θ O z := by
  rw [D, (has_F O hz).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_sub,
    neg_apply, tL_apply]

private theorem D_normal (O : OMap) {z : X} (hz : z ∈ U) :
    D O z N = -θ O z := by
  rw [D_apply O hz N, thetaL_N, smul_zero, tN, neg_one_smul, zero_add]

private theorem thetaL_perp (O : OMap) {z : X} (hz : z ∈ U) (w : X) :
    inner ℝ (thetaL O z w) (θ O z) = 0 := by
  have hC : (fun y => (1 : ℝ)) =ᶠ[𝓝 z] (fun y => ‖θ O y‖ ^ 2) := by
    filter_upwards [U_open.mem_nhds hz] with y hy
    rw [theta_norm O hy, one_pow]
  have h := ((has_theta O hz).norm_sq.congr_of_eventuallyEq hC).unique
    (hasFDerivAt_const (1 : ℝ) z)
  have hW := congrArg (fun L : X →L[ℝ] ℝ => L w) h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at hW
  rw [two_smul] at hW
  rw [real_inner_comm]
  linarith only [hW]

private theorem G_normal (O : OMap) {z : X} (hz : z ∈ U) : G O z n n = 1 := by
  show inner ℝ (D O z N) (D O z N) = 1
  rw [D_normal O hz, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq, theta_norm O hz, one_pow]

private theorem t_off (i : Fin 4) (hi : i ≠ n) : t (b i) = 0 := by
  change inner ℝ (b i) (b n) = 0
  simp [inner_b, hi]

private theorem G_mixed (O : OMap) {z : X} (hz : z ∈ U) (i : Fin 4) (hi : i ≠ n) :
    G O z i n = 0 ∧ G O z n i = 0 := by
  have h : inner ℝ (D O z (b i)) (D O z N) = 0 := by
    rw [D_normal O hz, D_apply O hz (b i), t_off i hi, neg_zero, zero_smul, add_zero,
      inner_neg_right, real_inner_smul_left, thetaL_perp O hz, mul_zero, neg_zero]
  exact ⟨h, (real_inner_comm (D O z (b i)) (D O z N)).trans h⟩

private theorem G_zero (O : OMap) : G O 0 = 1 := by
  have ht0 : θ O 0 = O N := by simp [θ, graph, height]
  have hh0 : heightL 0 = 0 := by ext w; simp [heightL]
  have hCol (i : Fin 4) : D O 0 (b i) = (if i = n then (-1 : ℝ) else 1) • O (b i) := by
    by_cases hi : i = n
    · subst i
      rw [D_normal O zero_U, ht0]
      simp
    · have hτ : tangL (b i) = b i := by rw [tangL_apply, tang, t_off i hi, zero_smul, sub_zero]
      rw [D_apply O zero_U]
      simp [thetaL, hh0, hτ, t_off i hi, hi]
  ext i j
  change inner ℝ (D O 0 (b i)) (D O 0 (b j)) = (1 : Mat) i j
  rw [hCol i, hCol j, real_inner_smul_left, real_inner_smul_right, O.inner_map_map, inner_b,
    Matrix.one_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : i = n <;> simp [hi]
  · simp [h]

private abbrev idO : OMap := LinearIsometryEquiv.refl ℝ X

private theorem D_rotate (O : OMap) {z : X} (hz : z ∈ U) :
    D O z = O.toLinearIsometry.toContinuousLinearMap.comp (D idO z) := by
  have hF : F O = (O.toLinearIsometry.toContinuousLinearMap : X → X) ∘ F idO := by
    funext y
    exact (O.map_smul (1 - t y) (graph y)).symm
  change fderiv ℝ (F O) z = _
  rw [hF]
  have hD : HasFDerivAt (F idO) (D idO z) z :=
    (((F_smooth idO z hz).contDiffAt (U_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  exact (O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z hD).fderiv

private theorem G_rotate (O O' : OMap) {z : X} (hz : z ∈ U) : G O z = G O' z := by
  have h (P : OMap) : G P z = G idO z := by
    ext i j
    change inner ℝ (D P z (b i)) (D P z (b j)) = inner ℝ (D idO z (b i)) (D idO z (b j))
    rw [D_rotate P hz]
    exact P.inner_map_map _ _
  exact (h O).trans (h O').symm

private theorem F_inj (O : OMap) : InjOn (F O) U := by
  intro z hz w hw h
  rw [← J_F O hz, ← J_F O hw, h]

private theorem D_det_ne_zero (O : OMap) {z : X} (hz : z ∈ U) :
    (D O z).toLinearMap.det ≠ 0 := by
  have hx := F_maps O hz
  have hJs := (J_smooth O (F O z) hx).contDiffAt ((V_open O).mem_nhds hx)
  have hJ : HasFDerivAt (J O) (fderiv ℝ (J O) (F O z)) (F O z) :=
    (hJs.differentiableAt (by simp)).hasFDerivAt
  have hF : HasFDerivAt (F O) (D O z) z :=
    (((F_smooth O z hz).contDiffAt (U_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he : (id : X → X) =ᶠ[𝓝 z] J O ∘ F O := by
    filter_upwards [U_open.mem_nhds hz] with w hw
    exact (J_F O hw).symm
  have h := ((hJ.comp z hF).congr_of_eventuallyEq he).unique (hasFDerivAt_id z)
  have hdet := congrArg (fun L : X →L[ℝ] X => L.toLinearMap.det) h
  change (((fderiv ℝ (J O) (F O z)).toLinearMap).comp (D O z).toLinearMap).det =
    (LinearMap.id : X →ₗ[ℝ] X).det at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

private theorem G_det (O : OMap) {z : X} (hz : z ∈ U) :
    0 < Matrix.det (G O z) ∧ |(D O z).toLinearMap.det| = Real.sqrt (Matrix.det (G O z)) := by
  have hGram : G O z = Matrix.gram ℝ (fun i => (D O z).toLinearMap (onb i)) := by
    ext i j
    simp only [G, Matrix.gram_apply, onb_apply]
    rfl
  have hDet : Matrix.det (G O z) = |(D O z).toLinearMap.det| ^ 2 := by
    rw [hGram, ← (D O z).toLinearMap.normDet_sq_eq_det_gram onb, RCLike.ofReal_real_eq_id,
      id_eq, LinearMap.normDet_eq_abs_det]
  rw [hDet]
  exact ⟨sq_pos_of_pos (abs_pos.mpr (D_det_ne_zero O hz)), (Real.sqrt_sq (abs_nonneg _)).symm⟩

private theorem G_cont (O : OMap) : ContinuousOn (G O) U := by
  have hD : ContinuousOn (D O) U :=
    (F_smooth O).continuousOn_fderiv_of_isOpen U_open (by simp)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (hD.clm_apply continuousOn_const).inner (hD.clm_apply continuousOn_const)

private theorem G_inv_cont (O : OMap) : ContinuousOn (fun z => (G O z)⁻¹) U := by
  have hId : Continuous (id : Mat → Mat) := continuous_id
  have hDet : Continuous (fun A : Mat => A.det) := hId.matrix_det
  have hAdj : Continuous (fun A : Mat => A.adjugate) := hId.matrix_adjugate
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((hDet.comp_continuousOn (G_cont O)).inv₀ (fun z hz => (G_det O hz).1.ne')).smul
    (hAdj.comp_continuousOn (G_cont O))

private theorem cov (O : OMap) (Q : Set X) (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    (f : X → ℝ) :
    (∫ x in F O '' Q, f x ∂(volume : Measure X)) =
      ∫ z in Q, Real.sqrt (Matrix.det (G O z)) * f (F O z) ∂(volume : Measure X) := by
  have hDer (z : X) (hz : z ∈ Q) : HasFDerivWithinAt (F O) (D O z) Q z :=
    ((F_smooth O z (hQU hz)).contDiffAt (U_open.mem_nhds (hQU hz))).differentiableAt
      (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure X) hQ hDer
    ((F_inj O).mono hQU)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hQ] with z hz
  change |(D O z).toLinearMap.det| * f (F O z) = _
  rw [(G_det O (hQU hz)).2]

private theorem uniform_radius (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ U ∧
      ∀ (O : OMap) (z : X), z ∈ Metric.closedBall (0 : X) r →
        ∀ i j : Fin 4, |G O z i j - (1 : Mat) i j| < ε ∧
          |(G O z)⁻¹ i j - (1 : Mat) i j| < ε := by
  have hNear : ∀ᶠ z in 𝓝 (0 : X), z ∈ U := U_open.mem_nhds zero_U
  have hG := (G_cont idO 0 zero_U).continuousAt hNear
  have hI := (G_inv_cont idO 0 zero_U).continuousAt hNear
  have hN : ∀ᶠ z in 𝓝 (0 : X), ∀ i j : Fin 4,
      |G idO z i j - (1 : Mat) i j| < ε ∧ |(G idO z)⁻¹ i j - (1 : Mat) i j| < ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hg : ContinuousAt (fun z => |G idO z i j - (1 : Mat) i j|) (0 : X) :=
      (((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hG)).sub
        continuousAt_const).abs
    have hi : ContinuousAt (fun z => |(G idO z)⁻¹ i j - (1 : Mat) i j|) (0 : X) :=
      (((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hI)).sub
        continuousAt_const).abs
    have hgi : |G idO 0 i j - (1 : Mat) i j| < ε := by
      rw [G_zero idO, sub_self, abs_zero]
      exact hε
    have hii : |(G idO 0)⁻¹ i j - (1 : Mat) i j| < ε := by
      rw [G_zero idO, inv_one, sub_self, abs_zero]
      exact hε
    have heG : ∀ᶠ z in 𝓝 (0 : X), |G idO z i j - (1 : Mat) i j| < ε :=
      hg (gt_mem_nhds hgi)
    have heI : ∀ᶠ z in 𝓝 (0 : X), |(G idO z)⁻¹ i j - (1 : Mat) i j| < ε :=
      hi (gt_mem_nhds hii)
    exact heG.and heI
  have hBoth := hNear.and hN
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hBoth
  have hsmall : Metric.closedBall (0 : X) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨r / 2, by linarith, fun z hz => (hsub (hsmall hz)).1, ?_⟩
  intro O z hz i j
  have h := hsub (hsmall hz)
  rw [G_rotate O idO h.1]
  exact h.2 i j

theorem the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let J := fun (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) =>
    tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  IsOpen U ∧ (0 : E4) ∈ U ∧
  (∀ O : E4 ≃ₗᵢ[ℝ] E4,
    IsOpen (V O) ∧ ContDiffOn ℝ ∞ (F O) U ∧ ContDiffOn ℝ ∞ (J O) (V O) ∧
    MapsTo (F O) U (V O) ∧ MapsTo (J O) (V O) U ∧
    (∀ z ∈ U, J O (F O z) = z) ∧ (∀ x ∈ V O, F O (J O x) = x) ∧
    (∀ z ∈ U,
      ‖θ O z‖ = 1 ∧ ‖F O z‖ = 1 - t z ∧
      (F O z ∈ B ↔ 0 < t z) ∧ (F O z ∈ S ↔ t z = 0) ∧
      D O z (b n) = -θ O z ∧
      G O z n n = 1 ∧ (∀ i : Fin 4, i ≠ n → G O z i n = 0 ∧ G O z n i = 0) ∧
      0 < (Matrix.det (G O z)) ∧ |(D O z).toLinearMap.det| = Real.sqrt (Matrix.det (G O z))) ∧
    G O 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧ ContinuousOn (G O) U ∧ ContinuousOn (fun z => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z))) U ∧
    (∀ O' : E4 ≃ₗᵢ[ℝ] E4, ∀ z ∈ U, G O z = G O' z) ∧
    ∀ (Q : Set E4), MeasurableSet Q → Q ⊆ U → ∀ f : E4 → ℝ,
      (∫ x in F O '' Q, f x ∂(volume : Measure E4)) =
        ∫ z in Q, Real.sqrt (Matrix.det (G O z)) * f (F O z) ∂(volume : Measure E4)) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E4) r ⊆ U ∧
      ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4), z ∈ Metric.closedBall (0 : E4) r →
        ∀ i j : Fin 4,
          |G O z i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < ε ∧
          |(@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z)) i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < ε := by
  intro E4 b n t tang U B S V θ F J D G
  refine ⟨U_open, zero_U, ?_, uniform_radius⟩
  intro O
  refine ⟨V_open O, F_smooth O, J_smooth O, F_maps O,
    fun x hx => (J_data O hx).1, fun z hz => J_F O hz, fun x hx => (J_data O hx).2,
    ?_, G_zero O, G_cont O, G_inv_cont O, fun O' _ hz => G_rotate O O' hz, cov O⟩
  intro z hz
  exact ⟨theta_norm O hz, F_norm O hz, F_ball O hz, F_sphere O hz, D_normal O hz,
    G_normal O hz, G_mixed O hz, (G_det O hz).1, (G_det O hz).2⟩

run_cmd recordBoundary "SAME_ORTHOGONAL_METRIC_AND_HAAR_CHANGE"

end KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian

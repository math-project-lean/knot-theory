import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1047:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6b7c80870814_B1047_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1047" then
    IO.FS.withFile "B1047_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric

set_option backward.isDefEq.respectTransparency false

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev n : Fin 4 := Fin.last 3
private abbrev b := S4StereographicMetric.basis
private abbrev N := b n
private abbrev B4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev B3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev S : Set X := sphere 0 1
private abbrev Sph := ↥S
private abbrev Disk : Set Y := ball 0 1
private abbrev t (z : X) := inner ℝ z N
private abbrev tang (z : X) := z - t z • N
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev V (O : OMap) : Set X := {x | 0 < inner ℝ x (O N)}
private abbrev H (O : OMap) : Set Sph := {x | (x : X) ∈ V O}
private abbrev height (z : X) := Real.sqrt (1 - ‖tang z‖ ^ 2)
private abbrev θ (O : OMap) (z : X) := O (tang z + height z • N)
private abbrev F (O : OMap) (z : X) := (1 - t z) • θ O z
private abbrev D (O : OMap) (z : X) := fderiv ℝ (F O) z
private abbrev Gram (O : OMap) (z : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => inner ℝ (D O z (b i)) (D O z (b j))
private abbrev rad (y : Y) := Real.sqrt (1 - ‖y‖ ^ 2)

private theorem onb_apply (i : Fin 4) : B4 i = b i := by
  simp only [EuclideanSpace.basisFun_apply]
  rfl

private theorem coord_b (i j : Fin 4) : b i j = if j = i then 1 else 0 := by
  rw [← onb_apply, EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem t_coord (z : X) : t z = z n := by
  change inner ℝ z (b n) = z n
  rw [← onb_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private def join (w : Y × ℝ) : X :=
  WithLp.toLp 2 (Fin.lastCases w.2 (fun i : Fin 3 => w.1 i))

private def horizontal (z : X) : Y := WithLp.toLp 2 (fun i : Fin 3 => z i.castSucc)

private theorem join_tang_coord (w : Y × ℝ) (i : Fin 3) :
    join w i.castSucc = w.1 i := by
  change Fin.lastCases w.2 (fun j : Fin 3 => w.1 j) i.castSucc = w.1 i
  exact Fin.lastCases_castSucc i
private theorem join_normal_coord (w : Y × ℝ) : join w n = w.2 := by
  change Fin.lastCases w.2 (fun j : Fin 3 => w.1 j) (Fin.last 3) = w.2
  exact Fin.lastCases_last

private theorem X_ext {x y : X} (h : ∀ i : Fin 4, x i = y i) : x = y :=
  (WithLp.ext_iff 2).mpr (funext h)

private theorem Y_ext {x y : Y} (h : ∀ i : Fin 3, x i = y i) : x = y :=
  (WithLp.ext_iff 2).mpr (funext h)

private theorem join_eq (z : X) : join (horizontal z,t z) = z := by
  apply X_ext
  intro i
  refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
  · change join (horizontal z,t z) n = z n
    rw [join_normal_coord,t_coord]
  · exact join_tang_coord _ _

private theorem horizontal_join (w : Y × ℝ) : horizontal (join w) = w.1 :=
  Y_ext (join_tang_coord w)

private theorem norm_join (w : Y × ℝ) : ‖join w‖ ^ 2 = ‖w.1‖ ^ 2 + w.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
  simp only [join_tang_coord]
  rw [show join w (Fin.last 3) = w.2 from join_normal_coord w]

private def splitIso : WithLp 2 (Y × ℝ) ≃ₗᵢ[ℝ] X where
  toFun w := join w.ofLp
  invFun z := WithLp.toLp 2 (horizontal z,t z)
  left_inv w := by
    apply (WithLp.ext_iff 2).mpr
    exact Prod.ext (horizontal_join _) ((t_coord _).trans (join_normal_coord _))
  right_inv := join_eq
  map_add' w v := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (w.ofLp+v.ofLp) n = join w.ofLp n + join v.ofLp n
      simp only [join_normal_coord,Prod.snd_add]
    · change join (w.ofLp+v.ofLp) j.castSucc = join w.ofLp j.castSucc + join v.ofLp j.castSucc
      simp only [join_tang_coord,Prod.fst_add,PiLp.add_apply]
  map_smul' c w := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (c • w.ofLp) n = c • join w.ofLp n
      simp only [join_normal_coord]
      rfl
    · change join (c • w.ofLp) j.castSucc = c • join w.ofLp j.castSucc
      simp only [join_tang_coord]
      rfl
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join w.ofLp‖ ^ 2 = ‖w‖ ^ 2
    rw [norm_join,WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]

private def inc : Y →ₗᵢ[ℝ] X where
  toFun y := join (y,0)
  map_add' y z := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (y+z,0) n = join (y,0) n + join (z,0) n
      simp only [join_normal_coord,add_zero]
    · change join (y+z,0) j.castSucc = join (y,0) j.castSucc + join (z,0) j.castSucc
      simp only [join_tang_coord,PiLp.add_apply]
  map_smul' a y := by
    apply X_ext
    intro i
    refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
    · change join (a • y,0) n = a • join (y,0) n
      simp only [join_normal_coord,smul_zero]
    · change join (a • y,0) j.castSucc = a • join (y,0) j.castSucc
      simp only [join_tang_coord,PiLp.smul_apply]
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join (y,0)‖ ^ 2 = ‖y‖ ^ 2
    simp only [norm_join,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

private theorem inc_basis (i : Fin 3) : inc (B3 i) = b i.castSucc := by
  apply X_ext
  intro j
  refine Fin.lastCases ?_ (fun k : Fin 3 => ?_) j
  · change join (B3 i,0) n = b i.castSucc n
    simp only [join_normal_coord,coord_b,ite_eq_right (show n ≠ i.castSucc from (Fin.castSucc_ne_last i).symm)]
  · change join (B3 i,0) k.castSucc = b i.castSucc k.castSucc
    rw [join_tang_coord,EuclideanSpace.basisFun_apply,coord_b]
    simp [EuclideanSpace.single,PiLp.single_apply]

private theorem t_join (y : Y) (a : ℝ) : t (join (y,a)) = a :=
  (t_coord _).trans (join_normal_coord _)

private theorem join_model (y : Y) (a : ℝ) : join (y,a) = inc y + a • N := by
  apply X_ext
  intro i
  refine Fin.lastCases ?_ (fun j : Fin 3 => ?_) i
  · change join (y,a) n = join (y,0) n + a * b n n
    simp [join_normal_coord,coord_b]
  · change join (y,a) j.castSucc = join (y,0) j.castSucc + a * b n j.castSucc
    simp [join_tang_coord,coord_b,show j.castSucc ≠ n from Fin.castSucc_ne_last j]

private theorem tang_join (y : Y) (a : ℝ) : tang (join (y,a)) = inc y := by
  change join (y,a) - t (join (y,a)) • N = _
  rw [t_join,join_model,add_sub_cancel_right]

private theorem join_continuous : Continuous join := by
  have hc : Continuous (fun x : Y × ℝ => WithLp.toLp 2 x) := (WithLp.homeomorphProd 2 Y ℝ).symm.continuous
  exact splitIso.continuous.comp hc

private theorem horizontal_continuous : Continuous horizontal :=
  (WithLp.continuous_fst (p := 2) (α := Y) (β := ℝ)).comp splitIso.symm.continuous

private theorem join_measurePreserving :
    MeasurePreserving join ((volume : Measure Y).prod (volume : Measure ℝ)) (volume : Measure X) := by
  exact splitIso.measurePreserving.comp (WithLp.volume_preserving_toLp Y ℝ)

run_cmd recordBoundary "EXACT_ORTHONORMAL_SPLIT_AND_HAAR_VOLUME"


private theorem unit_norm (x : Sph) : ‖(x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

private theorem disk_norm (x : ↥Disk) : ‖(x : Y)‖ < 1 := mem_ball_zero_iff.mp x.property

private theorem point_in_collar (y : ↥Disk) {a : ℝ} (ha : a < 1) : join ((y : Y),a) ∈ U :=
  ⟨by rw [tang_join, inc.norm_map]; exact disk_norm y,
    by rwa [t_join]⟩

private theorem collarFacts (O : OMap) :
    IsOpen U ∧ ContDiffOn ℝ ∞ (F O) U ∧ InjOn (F O) U ∧
    (∀ z ∈ U, ‖θ O z‖ = 1 ∧ ‖F O z‖ = 1 - t z ∧ D O z N = -θ O z ∧
      0 < (Gram O z).det ∧ |(D O z).toLinearMap.det| = Real.sqrt (Gram O z).det) ∧
    ContinuousOn (Gram O) U := by
  obtain ⟨hU, _, hO, _⟩ :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  obtain ⟨_, hSmooth, _, _, _, hInv, _, hD, _, hG, _⟩ := hO O
  refine ⟨hU,hSmooth,?_,?_,hG⟩
  · intro x hx y hy he
    let J (z : X) := tang (O.symm (‖z‖⁻¹ • z)) + (1-‖z‖) • N
    have h1 : J (F O x) = x := hInv x hx
    have h2 : J (F O y) = y := hInv y hy
    exact h1.symm.trans ((congrArg J he).trans h2)
  · intro z hz
    obtain ⟨hn,hFn,_,_,hN,_,_,hPos,hDet⟩ := hD z hz
    exact ⟨hn,hFn,hN,hPos,hDet⟩

private theorem chart_value (O : OMap) (y : ↥Disk) :
    θ O (inc (y : Y)) = O (join ((y : Y),rad (y : Y))) := by
  change O (tang (join ((y : Y),(0 : ℝ))) + height (join ((y : Y),(0 : ℝ))) • N) = _
  unfold height
  rw [tang_join,inc.norm_map,join_model]

private def chart (O : OMap) (y : ↥Disk) : Sph :=
  ⟨θ O (inc (y : Y)),mem_sphere_zero_iff_norm.mpr
    (((collarFacts O).2.2.2.1 _ (point_in_collar y (by norm_num : (0:ℝ)<1))).1)⟩

private theorem chart_mem (O : OMap) (y : ↥Disk) : chart O y ∈ H O := by
  change 0 < inner ℝ (θ O (inc (y : Y))) (O N)
  rw [chart_value,O.inner_map_map]
  change 0 < t (join ((y : Y),rad (y : Y)))
  rw [t_join]
  exact Real.sqrt_pos.mpr (by nlinarith [disk_norm y,norm_nonneg (y : Y)])

private theorem ambient_chart_continuous (O : OMap) : Continuous (fun y : ↥Disk => (chart O y : X)) := by
  have hr : Continuous rad :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have hj : Continuous (fun y : Y => join (y,rad y)) := join_continuous.comp (continuous_id.prodMk hr)
  have he : (fun y : ↥Disk => (chart O y : X)) = fun y : ↥Disk => O (join ((y : Y),rad (y : Y))) :=
    funext (chart_value O)
  rw [he]
  exact O.continuous.comp (hj.comp continuous_subtype_val)

private theorem chart_continuous (O : OMap) : Continuous (chart O) :=
  (ambient_chart_continuous O).subtype_mk _

private theorem H_open (O : OMap) : IsOpen (H O) := by
  change IsOpen {x : Sph | (0 : ℝ) < inner ℝ (x : X) (O N)}
  exact isOpen_lt continuous_const (continuous_subtype_val.inner (continuous_const (y := O N)))

private theorem inverse_height (O : OMap) (x : Sph) (hx : x ∈ H O) :
    ‖horizontal (O.symm (x : X))‖ < 1 ∧
      rad (horizontal (O.symm (x : X))) = t (O.symm (x : X)) := by
  let z := O.symm (x : X)
  have ht: 0 < t z := by
    change 0 < inner ℝ (O.symm (x : X)) N
    rw [← O.inner_map_map, O.apply_symm_apply]
    exact hx
  have hn : ‖z‖ = 1 := (O.symm.norm_map _).trans (unit_norm x)
  have hs := norm_join (horizontal z,t z)
  rw [join_eq,hn,one_pow] at hs
  refine ⟨?_,?_⟩
  · nlinarith [norm_nonneg (horizontal z),sq_pos_of_pos ht]
  · have he : 1-‖horizontal z‖^2 = t z ^ 2 := by linarith
    change √(1-‖horizontal z‖^2) = t z
    rw [he,Real.sqrt_sq ht.le]

private def chartInv (O : OMap) (x : ↥(H O)) : ↥Disk :=
  ⟨horizontal (O.symm ((x : Sph) : X)),mem_ball_zero_iff.mpr (inverse_height O x.val x.property).1⟩

private theorem chart_left_inverse (O : OMap) (y : ↥Disk) :
    chartInv O ⟨chart O y,chart_mem O y⟩ = y := by
  apply Subtype.ext
  change horizontal (O.symm (θ O (inc (y : Y)))) = y.val
  rw [chart_value,O.symm_apply_apply,horizontal_join]

private theorem chart_right_inverse (O : OMap) (x : ↥(H O)) :
    (⟨chart O (chartInv O x),chart_mem O (chartInv O x)⟩ : ↥(H O)) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change θ O (inc ((chartInv O x : ↥Disk) : Y)) = (x.val : X)
  rw [chart_value]
  change O (join (horizontal (O.symm (x.val : X)),rad (horizontal (O.symm (x.val : X))))) = _
  rw [(inverse_height O x.val x.property).2,join_eq,O.apply_symm_apply]

private def chartHomeo (O : OMap) : ↥Disk ≃ₜ ↥(H O) where
  toFun y := ⟨chart O y,chart_mem O y⟩
  invFun := chartInv O
  left_inv := chart_left_inverse O
  right_inv := chart_right_inverse O
  continuous_toFun := (chart_continuous O).subtype_mk _
  continuous_invFun :=
    (horizontal_continuous.comp (O.symm.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

private theorem chart_embedding (O : OMap) : MeasurableEmbedding (chart O) :=
  (MeasurableEmbedding.subtype_coe (H_open O).measurableSet).comp (chartHomeo O).measurableEmbedding

private theorem chart_range (O : OMap) : range (chart O) = H O := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact chart_mem O y
  · intro hx
    refine ⟨chartInv O ⟨x,hx⟩, ?_⟩
    exact congrArg Subtype.val (chart_right_inverse O ⟨x,hx⟩)

private abbrev ρ (O : OMap) (y : ↥Disk) := Real.sqrt (Gram O (inc (y : Y))).det

private theorem rho_continuous (O : OMap) : Continuous (ρ O) := by
  exact ((Real.continuous_sqrt.comp continuous_id.matrix_det).comp_continuousOn
    (collarFacts O).2.2.2.2).comp_continuous
      (inc.continuous.comp continuous_subtype_val)
      (fun y => point_in_collar y (by norm_num : (0:ℝ)<1))

private theorem rho_positive (O : OMap) (y : ↥Disk) : 0 < ρ O y :=
  Real.sqrt_pos.mpr (((collarFacts O).2.2.2.1 _ (point_in_collar y (by norm_num : (0:ℝ)<1))).2.2.2.1)

run_cmd recordBoundary "SAME_HEMISPHERE_CHART_MEASURABLE_EMBEDDING_AND_POSITIVE_GRAM"


private def tL : X →L[ℝ] ℝ := innerSL ℝ N
private def tangL : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - tL.smulRight N

private theorem tL_apply (z : X) : tL z = t z := real_inner_comm z N

private theorem tangL_apply (z : X) : tangL z = tang z := by
  change z - tL z • N = _
  rw [tL_apply]

private def heightL (z : X) : X →L[ℝ] ℝ :=
  (1 / (2 * height z)) • (0 - 2 • (innerSL ℝ (tang z)).comp tangL)

private def thetaL (O : OMap) (z : X) : X →L[ℝ] X :=
  O.toLinearIsometry.toContinuousLinearMap.comp (tangL + (heightL z).smulRight N)

private theorem has_t (z : X) : HasFDerivAt t tL z := by
  have he : t = (tL : X → ℝ) := funext fun w => (tL_apply w).symm
  rw [he]
  exact tL.hasFDerivAt

private theorem has_tang (z : X) : HasFDerivAt tang tangL z := by
  have he : tang = (tangL : X → X) := funext fun w => (tangL_apply w).symm
  rw [he]
  exact tangL.hasFDerivAt

private theorem has_F (O : OMap) {z : X} (hz : z ∈ U) :
    HasFDerivAt (F O) ((1 - t z) • thetaL O z + (0 - tL).smulRight (θ O z)) z := by
  have hr : 0 < 1 - ‖tang z‖ ^ 2 := by
    have hn : ‖tang z‖ < 1 := hz.1
    nlinarith [norm_nonneg (tang z)]
  have hh : HasFDerivAt height (heightL z) z :=
    ((hasFDerivAt_const (1 : ℝ) z).sub (has_tang z).norm_sq).sqrt hr.ne'
  have hθ : HasFDerivAt (θ O) (thetaL O z) z :=
    O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
      ((has_tang z).add (hh.smul_const N))
  exact ((hasFDerivAt_const (1 : ℝ) z).sub (has_t z)).fun_smul hθ

private theorem D_apply (O : OMap) {z : X} (hz : z ∈ U) (w : X) :
    D O z w = (1 - t z) • thetaL O z w + (-t w) • θ O z := by
  change fderiv ℝ (F O) z w = _
  rw [(has_F O hz).fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,zero_sub,
    neg_apply,tL_apply]

private theorem D_tang_scale (O : OMap) (y : ↥Disk) (a : ℝ) (ha : a < 1) (i : Fin 3) :
    D O (join ((y : Y),a)) (b i.castSucc) = (1-a) • D O (inc (y : Y)) (b i.castSucc) := by
  have hzero : t (b i.castSucc) = 0 := by
    rw [t_coord,coord_b,ite_eq_right (show n ≠ i.castSucc from (Fin.castSucc_ne_last i).symm)]
  have he : thetaL O (join ((y : Y),a)) = thetaL O (inc (y : Y)) := by
    have ht : tang (join ((y : Y),a)) = tang (inc (y : Y)) :=
      (tang_join _ _).trans (tang_join _ _).symm
    unfold thetaL heightL height
    rw [ht]
  have hinc : inc (y : Y) ∈ U := point_in_collar y (by norm_num : (0:ℝ)<1)
  have ht0 : t (inc (y : Y)) = 0 := t_join _ _
  rw [D_apply O (point_in_collar y ha),D_apply O hinc]
  simp only [hzero,neg_zero,zero_smul,add_zero,t_join,ht0,sub_zero,one_smul,he]

private theorem theta_join (O : OMap) (y : Y) (a : ℝ) :
    θ O (join (y,a)) = θ O (inc y) := by
  have ht : tang (join (y,a)) = tang (inc y) := (tang_join _ _).trans (tang_join _ _).symm
  unfold θ height
  rw [ht]

private theorem collar_determinant (O : OMap) (y : ↥Disk) (a : ℝ) (ha : a < 1) :
    Real.sqrt (Gram O (join ((y : Y),a))).det = (1-a)^3 * ρ O y := by
  let B := B4.toBasis
  let q : Fin 4 → ℝ := Fin.lastCases 1 (fun _ : Fin 3 => 1-a)
  let L := (D O (join ((y : Y),a))).toLinearMap
  let L₀ := (D O (inc (y : Y))).toLinearMap
  have hc : ∀ j : Fin 4, L (B j) = q j • L₀ (B j) := by
    intro j
    refine Fin.lastCases ?_ (fun i : Fin 3 => ?_) j
    · change D O (join ((y : Y),a)) (B4 n) = q n • D O (inc (y : Y)) (B4 n)
      rw [onb_apply]
      have hinc : inc (y : Y) ∈ U := point_in_collar y (by norm_num : (0:ℝ)<1)
      have hN := ((collarFacts O).2.2.2.1 _ (point_in_collar y ha)).2.2.1
      have hN₀ := ((collarFacts O).2.2.2.1 _ hinc).2.2.1
      rw [hN,hN₀,theta_join]
      simp [q]
    · change D O (join ((y : Y),a)) (B4 i.castSucc) = q i.castSucc • D O (inc (y : Y)) (B4 i.castSucc)
      rw [onb_apply]
      simpa only [q,Fin.lastCases_castSucc] using D_tang_scale O y a ha i
  have hmat : LinearMap.toMatrix B B L = LinearMap.toMatrix B B L₀ * Matrix.diagonal q := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.mul_diagonal, hc, map_smul]
    exact mul_comm _ _
  have hp : (∏ j, q j) = (1-a)^3 := by
    rw [Fin.prod_univ_castSucc]
    simp only [q,Fin.lastCases_castSucc,Fin.lastCases_last,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,mul_one]
  have hd : L.det = L₀.det * (1-a)^3 := by
    rw [← LinearMap.det_toMatrix B L, hmat, Matrix.det_mul, LinearMap.det_toMatrix,
      Matrix.det_diagonal,hp]
  have hdet := ((collarFacts O).2.2.2.1 _ (point_in_collar y ha)).2.2.2.2
  have hdet₀ := ((collarFacts O).2.2.2.1 _ (point_in_collar y (by norm_num : (0:ℝ)<1))).2.2.2.2
  change |L.det| = _ at hdet
  change |L₀.det| = ρ O y at hdet₀
  rw [← hdet,hd,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha.le) _),hdet₀,mul_comm]

run_cmd recordBoundary "EXACT_CUBIC_NORMAL_COLLAR_JACOBIAN"


private abbrev σ : Measure Sph := (volume : Measure X).toSphere
private abbrev volD : Measure (↥Disk) :=
  Measure.comap (Subtype.val : ↥Disk → Y) (volume : Measure Y)
private abbrev Ti : Set ℝ := Ioo 0 (1/2)
private abbrev Ri : Set ℝ := Ioo (1/2) 1
private abbrev Pos := ↥(Ioi (0 : ℝ))
private abbrev Radial : Set Pos := (Subtype.val : Pos → ℝ) ⁻¹' Ri
private abbrev τ : Measure Pos := Measure.volumeIoiPow 3
private abbrev rpow3 (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r^3)
private abbrev radialMass : ℝ≥0∞ := τ Radial
private abbrev punctured : Set X := ({(0 : X)} : Set X)ᶜ

private theorem radial_lintegral : radialMass = ∫⁻ r in Ri, rpow3 r ∂(volume : Measure ℝ) := by
  have hRadial : MeasurableSet Radial := measurable_subtype_coe measurableSet_Ioo
  have hi : (Subtype.val : Pos → ℝ) '' Radial = Ri := by
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro h
      exact ⟨⟨r, (show 0 < (1/2:ℝ) by norm_num).trans h.1⟩,h,rfl⟩
  change Measure.volumeIoiPow 3 Radial = _
  rw [Measure.volumeIoiPow,withDensity_apply _ hRadial,
    setLIntegral_subtype measurableSet_Ioi Radial rpow3,hi]

private theorem radial_mass_bounds : radialMass ≠ 0 ∧ radialMass ≠ ⊤ := by
  rw [radial_lintegral]
  have hlo : (volume : Measure ℝ) Ri * ENNReal.ofReal ((1/2:ℝ)^3) ≤
      (∫⁻ r in Ri, rpow3 r ∂(volume : Measure ℝ)) := by
    have he : (volume : Measure ℝ) Ri * ENNReal.ofReal ((1/2:ℝ)^3) =
        ∫⁻ _ : ℝ in Ri, ENNReal.ofReal ((1/2:ℝ)^3) ∂(volume : Measure ℝ) := by
      simp [mul_comm]
    rw [he]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le 3)
  have hup : (∫⁻ r in Ri, rpow3 r ∂(volume : Measure ℝ)) ≤ (volume : Measure ℝ) Ri := by
    have he : (volume : Measure ℝ) Ri = ∫⁻ _ : ℝ in Ri, (1 : ℝ≥0∞) ∂(volume : Measure ℝ) := by
      simp
    rw [he]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀
      ((show 0 ≤ (1/2:ℝ) by norm_num).trans hr.1.le) hr.2.le)
  have hp : 0 < (volume : Measure ℝ) Ri := by
    rw [Real.volume_Ioo]
    positivity
  have hf : (volume : Measure ℝ) Ri < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  exact ⟨(lt_of_lt_of_le (by positivity) hlo).ne', (hup.trans_lt hf).ne⟩

private theorem normal_time_mass :
    (∫⁻ a in Ti, rpow3 (1-a) ∂(volume : Measure ℝ)) = radialMass := by
  have hPres : MeasurePreserving (fun a : ℝ => 1-a) (volume : Measure ℝ) volume :=
    (volume : Measure ℝ).measurePreserving_sub_left 1
  have hf : Measurable rpow3 := ENNReal.measurable_ofReal.comp (continuous_id.pow 3).measurable
  rw [radial_lintegral,← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  calc
    _ = ∫⁻ a : ℝ, Ri.indicator rpow3 (1-a) ∂(volume : Measure ℝ) := by
      apply lintegral_congr
      intro a
      have he : a ∈ Ti ↔ 1-a ∈ Ri := by
        change (0<a ∧ a<1/2) ↔ (1/2<1-a ∧ 1-a<1)
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      by_cases ha : a ∈ Ti
      · rw [indicator_of_mem ha,indicator_of_mem (he.mp ha)]
      · rw [indicator_of_notMem ha,indicator_of_notMem (mt he.mpr ha)]
    _ = _ := hPres.lintegral_comp (hf.indicator measurableSet_Ioo)

private def annular (A : Set Sph) : Set X :=
  (Subtype.val : ↥punctured → X) '' (homeomorphUnitSphereProd X ⁻¹' (A ×ˢ Radial))

private theorem annular_volume (A : Set Sph) (hA : MeasurableSet A) :
    (volume : Measure X) (annular A) = σ A * radialMass := by
  have hpunc : MeasurableSet punctured := (measurableSet_singleton _).compl
  let e := homeomorphUnitSphereProd X
  have hMP : MeasurePreserving e
      (Measure.comap (Subtype.val : ↥punctured → X) (volume : Measure X)) (σ.prod τ) := by
    simpa [X,S4StereographicMetric.E4,e] using
      (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  have hm : MeasurableSet (A ×ˢ Radial) :=
    hA.prod (measurable_subtype_coe measurableSet_Ioo)
  change (volume : Measure X) ((Subtype.val : ↥punctured → X) '' (e ⁻¹' (A ×ˢ Radial))) = _
  rw [← (MeasurableEmbedding.subtype_coe hpunc).comap_apply,hMP.measure_preimage hm.nullMeasurableSet,Measure.prod_prod]

private def strip (O : OMap) (A : Set Sph) : Set (Y × ℝ) :=
  ((Subtype.val : ↥Disk → Y) '' (chart O ⁻¹' A)) ×ˢ Ti

private theorem chart_annular_image (O : OMap) (A : Set Sph) :
    F O '' (join '' strip O A) = annular (A ∩ H O) := by
  let e := homeomorphUnitSphereProd X
  apply subset_antisymm
  · rintro _ ⟨_, ⟨⟨w,a⟩,⟨⟨y,hy,rfl⟩,ha⟩,rfl⟩,rfl⟩
    have hA : chart O y ∈ A := hy
    have hr : 0 < 1-a := by have := ha.2; linarith
    let r : Pos := ⟨1-a,hr⟩
    have hrI : r ∈ Radial := by
      change 1/2 < 1-a ∧ 1-a < 1
      exact ⟨by linarith [ha.2],by linarith [ha.1]⟩
    refine ⟨e.symm (chart O y,r),?_,?_⟩
    · change e (e.symm (chart O y,r)) ∈ (A ∩ H O) ×ˢ Radial
      rw [e.apply_symm_apply]
      exact ⟨⟨hA,chart_mem O y⟩,hrI⟩
    · change (e.symm (chart O y,r) : X) = F O (join ((y : Y),a))
      rw [homeomorphUnitSphereProd_symm_apply_coe]
      change (1-a) • θ O (inc (y : Y)) = (1-t (join ((y : Y),a))) • θ O (join ((y : Y),a))
      rw [t_join,theta_join]
  · rintro _ ⟨x,hx,rfl⟩
    let z := e x
    change z ∈ (A ∩ H O) ×ˢ Radial at hx
    obtain ⟨y,hy⟩ : z.1 ∈ range (chart O) := by rw [chart_range]; exact hx.1.2
    let a := 1-(z.2 : ℝ)
    have ha : a ∈ Ti := by
      have hr : (1/2 : ℝ) < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := hx.2
      exact ⟨by dsimp [a]; linarith [hr.2],by dsimp [a]; linarith [hr.1]⟩
    have hyA : y ∈ chart O ⁻¹' A := by
      change chart O y ∈ A
      rw [hy]
      exact hx.1.1
    refine ⟨join ((y : Y),a),⟨((y : Y),a),⟨⟨y,hyA,rfl⟩,ha⟩,rfl⟩,?_⟩
    have hPolar : (x : X) = (z.2 : ℝ) • (z.1 : X) := by
      calc
        (x : X) = (e.symm z : X) := (congrArg Subtype.val (e.symm_apply_apply x)).symm
        _ = _ := homeomorphUnitSphereProd_symm_apply_coe _ _
    rw [hPolar,← hy]
    change (1-t (join ((y : Y),a))) • θ O (join ((y : Y),a)) = (z.2 : ℝ) • θ O (inc (y : Y))
    rw [t_join,theta_join,show 1-a = (z.2 : ℝ) by dsimp [a]; ring]

private theorem join_embedding : MeasurableEmbedding join :=
  splitIso.toHomeomorph.measurableEmbedding.comp ((WithLp.homeomorphProd 2 Y ℝ).symm.measurableEmbedding)

private theorem join_integral_image (W : Set (Y × ℝ)) (hW : MeasurableSet W) (f : X → ℝ≥0∞) :
    (∫⁻ z in join '' W, f z ∂(volume : Measure X)) =
      ∫⁻ w in W, f (join w) ∂((volume : Measure Y).prod (volume : Measure ℝ)) := by
  rw [← lintegral_indicator (join_embedding.measurableSet_image.mpr hW),← lintegral_indicator hW,
    ← join_measurePreserving.lintegral_comp_emb join_embedding]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ W
  · rw [indicator_of_mem (mem_image_of_mem join hw),indicator_of_mem hw]
  · rw [indicator_of_notMem hw,indicator_of_notMem (fun he => hw (join_embedding.injective.mem_set_image.mp he))]

private theorem collar_strip_volume (O : OMap) {A : Set Sph} (hA : MeasurableSet A) :
    (volume : Measure X) (F O '' (join '' strip O A)) =
      ((volD.withDensity (fun y => ENNReal.ofReal (ρ O y))) (chart O ⁻¹' A)) * radialMass := by
  let Q := join '' strip O A
  let P := chart O ⁻¹' A
  let W := (Subtype.val : ↥Disk → Y) '' P
  have hP : MeasurableSet P := (chart_embedding O).measurable hA
  have hW : MeasurableSet W := (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).measurableSet_image.mpr hP
  have hStrip : MeasurableSet (strip O A) := hW.prod measurableSet_Ioo
  have hQ : MeasurableSet Q := join_embedding.measurableSet_image.mpr hStrip
  have hQU : Q ⊆ U := by
    rintro _ ⟨⟨_,a⟩,⟨⟨y,_,rfl⟩,ha⟩,rfl⟩
    exact point_in_collar y (ha.2.trans (by norm_num))
  obtain ⟨hU,hF,hInj,hData,_⟩ := collarFacts O
  have hDer (z : X) (hz : z ∈ Q) : HasFDerivWithinAt (F O) (D O z) Q z :=
    (((hF z (hQU hz)).contDiffAt (hU.mem_nhds (hQU hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  let R : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (Gram O (inc y)).det)
  have hRC : ContinuousOn R W := by
    apply (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_id.matrix_det)).comp_continuousOn
      ((collarFacts O).2.2.2.2.comp inc.continuous.continuousOn ?_)
    rintro _ ⟨y,_,rfl⟩
    exact point_in_collar y (by norm_num : (0:ℝ) < 1)
  calc
    _ = ∫⁻ z in Q, ENNReal.ofReal (Real.sqrt (Gram O z).det) ∂(volume : Measure X) := by
      have he : (volume : Measure X) (F O '' Q) =
          ∫⁻ _ : X in F O '' Q, (1 : ℝ≥0∞) ∂(volume : Measure X) := by simp
      change (volume : Measure X) (F O '' Q) = _
      rw [he,lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure X) hQ hDer (hInj.mono hQU)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) hQ] with z hz
      rw [mul_one,(hData z (hQU hz)).2.2.2.2]
    _ = ∫⁻ w in strip O A, ENNReal.ofReal (Real.sqrt (Gram O (join w)).det)
          ∂((volume : Measure Y).prod (volume : Measure ℝ)) :=
      join_integral_image _ hStrip _
    _ = ∫⁻ w in W ×ˢ Ti, R w.1 * rpow3 (1-w.2) ∂((volume : Measure Y).prod (volume : Measure ℝ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Y).prod (volume : Measure ℝ)) hStrip] with w hw
      obtain ⟨y,_,hy⟩ := hw.1
      have ha : w.2 < 1 := hw.2.2.trans (by norm_num)
      have hp : 0 ≤ (1-w.2)^3 := pow_nonneg (sub_nonneg.mpr ha.le) _
      have hPair : w = ((y : Y),w.2) := Prod.ext hy.symm rfl
      rw [hPair,collar_determinant O y w.2 ha,ENNReal.ofReal_mul hp,mul_comm]
    _ = (∫⁻ y in W, R y ∂(volume : Measure Y)) * radialMass := by
      let C : ℝ → ℝ≥0∞ := fun a => rpow3 (1-a)
      have hC : Measurable C := by fun_prop
      have hR : AEMeasurable R ((volume : Measure Y).restrict W) := hRC.aemeasurable hW
      change (∫⁻ w in W ×ˢ Ti, R w.1 * C w.2 ∂((volume : Measure Y).prod (volume : Measure ℝ))) = _
      rw [← Measure.prod_restrict]
      exact (lintegral_prod_mul hR hC.aemeasurable).trans
        (congrArg (fun a : ℝ≥0∞ => (∫⁻ y in W, R y ∂(volume : Measure Y)) * a) normal_time_mass)
    _ = _ := by
      rw [withDensity_apply _ hP]
      exact congrArg (fun k : ℝ≥0∞ => k * radialMass)
        (setLIntegral_subtype (μ := (volume : Measure Y)) isOpen_ball.measurableSet P R).symm

private theorem chart_exact_measure (O : OMap) :
    Measure.map (chart O) (volD.withDensity (fun y => ENNReal.ofReal (ρ O y))) = σ.restrict (H O) := by
  ext Xset hXset
  rw [(chart_embedding O).map_apply,Measure.restrict_apply hXset]
  apply (ENNReal.mul_left_inj radial_mass_bounds.1 radial_mass_bounds.2).mp
  rw [← collar_strip_volume O hXset,chart_annular_image,annular_volume _ (hXset.inter (H_open O).measurableSet)]

run_cmd recordBoundary "ORIGINAL_SPHERE_MEASURE_FROM_THE_SAME_POSITIVE_RADIAL_FACTOR"


private abbrev dS (x y : Sph) := Real.arccos (inner ℝ (x : X) (y : X))

private theorem chart_chord_sq (O : OMap) (x y : ↥Disk) :
    ‖(chart O x : X) - (chart O y : X)‖^2 =
      ‖(x : Y)-(y : Y)‖^2 + (rad (x : Y)-rad (y : Y))^2 := by
  change ‖θ O (inc (x : Y)) - θ O (inc (y : Y))‖^2 = _
  rw [chart_value,chart_value,← O.map_sub,O.norm_map]
  let x₁ : WithLp 2 (Y × ℝ) := WithLp.toLp 2 ((x : Y),rad (x : Y))
  let y₁ : WithLp 2 (Y × ℝ) := WithLp.toLp 2 ((y : Y),rad (y : Y))
  change ‖splitIso x₁ - splitIso y₁‖^2 = _
  rw [← splitIso.map_sub]
  exact norm_join (((x : Y)-(y : Y)),rad (x : Y)-rad (y : Y))

private theorem height_difference {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : ↥Disk) (hx : ‖(x : Y)‖ ≤ r) (hy : ‖(y : Y)‖ ≤ r) :
    |rad (x : Y)-rad (y : Y)| ≤ (r/Real.sqrt (1-r^2)) * ‖(x : Y)-(y : Y)‖ := by
  let a := rad (x : Y)
  let b := rad (y : Y)
  let q := Real.sqrt (1-r^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by nlinarith)
  have hax : q ≤ a := Real.sqrt_le_sqrt (by
    have h := (sq_le_sq₀ (norm_nonneg (x : Y)) hr.le).mpr hx
    linarith)
  have hby : q ≤ b := Real.sqrt_le_sqrt (by
    have h := (sq_le_sq₀ (norm_nonneg (y : Y)) hr.le).mpr hy
    linarith)
  have ha : 0 ≤ a := (hq.trans_le hax).le
  have hb : 0 ≤ b := (hq.trans_le hby).le
  have ha₂ : a^2 = 1-‖(x : Y)‖^2 := Real.sq_sqrt (by nlinarith [disk_norm x,norm_nonneg (x : Y)])
  have hb₂ : b^2 = 1-‖(y : Y)‖^2 := Real.sq_sqrt (by nlinarith [disk_norm y,norm_nonneg (y : Y)])
  have hFactor : (a-b)*(a+b) = (‖(y : Y)‖-‖(x : Y)‖)*(‖(y : Y)‖+‖(x : Y)‖) := by
    nlinarith
  have hAbs := congrArg abs hFactor
  simp only [abs_mul,abs_of_nonneg (add_nonneg ha hb),
    abs_of_nonneg (add_nonneg (norm_nonneg (y : Y)) (norm_nonneg (x : Y)))] at hAbs
  have hd := abs_norm_sub_norm_le (y : Y) (x : Y)
  rw [norm_sub_rev] at hd
  have hBound : |a-b| * (2*q) ≤ ‖(x : Y)-(y : Y)‖*(2*r) := calc
    _ ≤ |a-b| * (a+b) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := hAbs
    _ ≤ _ := mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
  change |a-b| ≤ (r/q)*‖(x : Y)-(y : Y)‖
  rw [div_mul_eq_mul_div,le_div_iff₀ hq]
  nlinarith only [hBound]

private theorem angular_chord (x y : Sph) :
    ‖(x : X)-(y : X)‖ ≤ dS x y ∧ dS x y ≤ (Real.pi/2)*‖(x : X)-(y : X)‖ := by
  let h := inner ℝ (x : X) (y : X)
  let d := dS x y
  have hh : |h| ≤ 1 := by
    simpa only [unit_norm,one_mul] using abs_real_inner_le_norm (x : X) (y : X)
  have hd0 : 0 ≤ d := Real.arccos_nonneg _
  have hdπ : d ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos d = h := Real.cos_arccos (abs_le.mp hh).1 (abs_le.mp hh).2
  have hs0 : 0 ≤ Real.sin (d/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have heq : ‖(x : X)-(y : X)‖ = 2*Real.sin (d/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2*Real.sin (d/2))).mp
    have hc := Real.cos_two_mul (d/2)
    rw [show 2*(d/2)=d by ring,hcos] at hc
    have hp := Real.sin_sq_add_cos_sq (d/2)
    rw [norm_sub_sq_real,unit_norm x,unit_norm y]
    change 1^2 - 2*h + 1^2 = _
    nlinarith only [hc,hp]
  change ‖(x : X)-(y : X)‖ ≤ d ∧ d ≤ (Real.pi/2)*‖(x : X)-(y : X)‖
  rw [heq]
  refine ⟨by linarith [Real.sin_le (show 0 ≤ d/2 by linarith)],?_⟩
  have hs := Real.mul_le_sin (show 0 ≤ d/2 by linarith) (show d/2 ≤ Real.pi/2 by linarith)
  have h := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  have hprod : Real.pi*(2/Real.pi*(d/2)) = d := by field_simp
  rw [hprod] at h
  nlinarith only [h]

private theorem chart_angular (O : OMap) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : ↥Disk) (hx : ‖(x : Y)‖ ≤ r) (hy : ‖(y : Y)‖ ≤ r) :
    ‖(x : Y)-(y : Y)‖ ≤ dS (chart O x) (chart O y) ∧
    dS (chart O x) (chart O y) ≤
      ((Real.pi/2)*(1+r/Real.sqrt (1-r^2)))*‖(x : Y)-(y : Y)‖ := by
  let a := ‖(x : Y)-(y : Y)‖
  let b := |rad (x : Y)-rad (y : Y)|
  let c := ‖(chart O x : X)-(chart O y : X)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have he : c^2 = a^2 + b^2 := by
    dsimp only [a,b,c]
    rw [sq_abs]
    exact chart_chord_sq O x y
  have hLow : a ≤ c := (sq_le_sq₀ ha hc).mp (by nlinarith only [he,sq_nonneg b])
  have hUp : c ≤ a+b := (sq_le_sq₀ hc (add_nonneg ha hb)).mp (by nlinarith only [he,mul_nonneg ha hb])
  have hRad := height_difference hr hr' x y hx hy
  have hAngle := angular_chord (chart O x) (chart O y)
  refine ⟨hLow.trans hAngle.1,?_⟩
  calc
    _ ≤ (Real.pi/2)*c := hAngle.2
    _ ≤ (Real.pi/2)*(a+b) := mul_le_mul_of_nonneg_left hUp (by positivity)
    _ ≤ (Real.pi/2)*(a+(r/Real.sqrt (1-r^2))*a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hRad a) (by positivity)
    _ = _ := by change _ = ((Real.pi/2)*(1+r/Real.sqrt (1-r^2)))*a; ring

private theorem compact_chart_bounds (O : OMap) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ y : ↥Disk, ‖(y : Y)‖ ≤ r → C⁻¹ ≤ ρ O y ∧ ρ O y ≤ C) ∧
      (∀ x y : ↥Disk, ‖(x : Y)‖ ≤ r → ‖(y : Y)‖ ≤ r →
        ‖(x : Y)-(y : Y)‖ ≤ dS (chart O x) (chart O y) ∧
        dS (chart O x) (chart O y) ≤ C * ‖(x : Y)-(y : Y)‖) := by
  let K : Set (↥Disk) := {y | ‖(y : Y)‖ ≤ r}
  have hImage : (Subtype.val : ↥Disk → Y) '' K = closedBall (0 : Y) r := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_closedBall_zero_iff.mpr hx
    · intro hy
      have hn := mem_closedBall_zero_iff.mp hy
      exact ⟨⟨y,mem_ball_zero_iff.mpr (hn.trans_lt hr')⟩,hn,rfl⟩
  have hK : IsCompact K :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hImage ▸ isCompact_closedBall _ _)
  have hne : K.Nonempty := by
    refine ⟨⟨0,by simp [Disk]⟩,?_⟩
    change ‖(0 : Y)‖ ≤ r
    rw [norm_zero]
    exact hr.le
  obtain ⟨xmin,hmin,hρmin⟩ := hK.exists_isMinOn hne (rho_continuous O).continuousOn
  obtain ⟨xmax,hmax,hρmax⟩ := hK.exists_isMaxOn hne (rho_continuous O).continuousOn
  let M := (Real.pi/2)*(1+r/Real.sqrt (1-r^2))
  let C := max (max 1 M) (max (ρ O xmin)⁻¹ (ρ O xmax))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C,hC,?_,?_⟩
  · intro y hy
    have hminBound : (ρ O xmin)⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hinv := inv_anti₀ (inv_pos.mpr (rho_positive O xmin)) hminBound
    have hInv : C⁻¹ ≤ ρ O xmin := by simpa only [inv_inv] using hinv
    exact ⟨hInv.trans (hρmin hy),
      (hρmax hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · intro x y hx hy
    obtain ⟨hlo,hup⟩ := chart_angular O hr hr' x y hx hy
    have hCM : M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨hlo,hup.trans (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))⟩

run_cmd recordBoundary "ACTUAL_ANGULAR_DISTANCE_AND_DENSITY_ON_CLOSED_SUBCHARTS"


set_option linter.unusedTactic false in
theorem the_literal_spherical_collar_has_original_surface_measure_and_angular_distance :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let E3 := EuclideanSpace ℝ (Fin 3);
  let D₃ := Metric.ball (0 : E3) 1;
  let Sphere4 := ↥S;
  let σ : Measure Sphere4 := (volume : Measure E4).toSphere;
  let volD : Measure (↥D₃) := Measure.comap (Subtype.val : ↥D₃ → E3) (volume : Measure E3);
  let dS := fun (x y : Sphere4) => Real.arccos (inner ℝ (x : E4) (y : E4));
  ∃ inc : E3 →ₗᵢ[ℝ] E4,
    (∀ i : Fin 3, inc (EuclideanSpace.basisFun (Fin 3) ℝ i) = b i.castSucc) ∧
    ∀ O : E4 ≃ₗᵢ[ℝ] E4,
      let H := {x : Sphere4 | (x : E4) ∈ V O};
      let ρ := fun y : ↥D₃ => Real.sqrt (G O (inc (y : E3))).det;
      ∃ s : ↥D₃ → Sphere4,
        (∀ y, (s y : E4) = θ O (inc (y : E3))) ∧
        MeasurableEmbedding s ∧ Set.range s = H ∧ Continuous ρ ∧
        Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict H ∧
        (∀ (y : ↥D₃) (t₀ : ℝ), t₀ < 1 →
          Real.sqrt (G O (inc (y : E3) + t₀ • b n)).det = (1 - t₀)^3 * ρ y) ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          ∃ C : ℝ, 1 ≤ C ∧
            (∀ y : ↥D₃, ‖(y : E3)‖ ≤ r → C⁻¹ ≤ ρ y ∧ ρ y ≤ C) ∧
            (∀ x y : ↥D₃, ‖(x : E3)‖ ≤ r → ‖(y : E3)‖ ≤ r →
              ‖(x : E3) - (y : E3)‖ ≤ dS (s x) (s y) ∧
              dS (s x) (s y) ≤ C * ‖(x : E3) - (y : E3)‖) := by
  intro e4 basis normal time tangent sphere positive theta collar derivative gram
    e3 disk sphereType surface diskVolume distSphere
  refine ⟨inc,inc_basis,?_⟩
  intro O hemisphere density
  refine ⟨chart O,fun _ => rfl,chart_embedding O,chart_range O,rho_continuous O,
    chart_exact_measure O,?_,compact_chart_bounds O⟩
  intro y a ha
  change Real.sqrt (Gram O (inc (y : Y)+a•N)).det = (1-a)^3 * ρ O y
  rw [← join_model]
  exact collar_determinant O y a ha


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance

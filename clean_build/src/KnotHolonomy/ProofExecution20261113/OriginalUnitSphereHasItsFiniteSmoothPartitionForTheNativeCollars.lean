import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars

#eval IO.eprintln "B1052:BEGIN:NOT_PASS"


open Metric

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev b := S4StereographicMetric.basis
private abbrev B4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev B3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev n : Fin 4 := 3
private abbrev I := Bool × Fin 4
private abbrev S : Set X := sphere 0 1
private abbrev disk : Set Y := ball 0 1
private abbrev r₀ : ℝ := 31/32
private abbrev K₀ : Set Y := closedBall 0 r₀
private abbrev OMap := X ≃ₗᵢ[ℝ] X

private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev θ (O : OMap) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)
private abbrev pole (j : I) : X := if j.1 then b j.2 else -(b j.2)
private abbrev bump (j : I) (x : X) : ℝ :=
  Real.smoothTransition (4 * (inner ℝ x (pole j) - 1/4))
private abbrev total (x : X) : ℝ := ∑ j : I, bump j x
private abbrev denom (x : X) : ℝ := total x + (1 - Real.smoothTransition (total x))
private abbrev weight (j : I) (x : X) : ℝ := bump j x / denom x

private theorem onb_apply (i : Fin 4) : B4 i = b i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem coord_b (i j : Fin 4) : b i j = if j = i then 1 else 0 := by
  rw [← onb_apply, EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem t_coord (z : X) : t z = z n := by
  change inner ℝ z (b n) = z n
  rw [← onb_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

private theorem bump_nonneg (j : I) (x : X) : 0 ≤ bump j x :=
  Real.smoothTransition.nonneg _

private theorem bump_le_total (j : I) (x : X) : bump j x ≤ total x :=
  Finset.single_le_sum (fun k _ => bump_nonneg k x) (Finset.mem_univ j)

private theorem total_le_denom (x : X) : total x ≤ denom x :=
  le_add_of_nonneg_right (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private theorem denom_pos (x : X) : 0 < denom x := by
  have h : 0 ≤ total x := Finset.sum_nonneg fun j _ => bump_nonneg j x
  rcases h.eq_or_lt with h | h
  · change 0 < total x + (1 - Real.smoothTransition (total x))
    rw [← h, Real.smoothTransition.zero, sub_zero, zero_add]
    exact zero_lt_one
  · exact h.trans_le (total_le_denom x)

private theorem bump_smooth (j : I) : ContDiff ℝ ∞ (bump j) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const))

private theorem weight_smooth (j : I) : ContDiff ℝ ∞ (weight j) := by
  have h : ContDiff ℝ ∞ total := ContDiff.sum fun i _ => bump_smooth i
  have hD : ContDiff ℝ ∞ denom :=
    h.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp h))
  exact (bump_smooth j).div hD fun x => (denom_pos x).ne'

private theorem weight_range (j : I) (x : X) : weight j x ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (bump_nonneg j x) (denom_pos x).le,
    (div_le_one (denom_pos x)).2 ((bump_le_total j x).trans (total_le_denom x))⟩

private theorem weight_zero (j : I) (x : X) (h : inner ℝ x (pole j) ≤ 1/4) :
    weight j x = 0 := by
  have h' : 4 * (inner ℝ x (pole j) - 1/4) ≤ 0 := by linarith
  change Real.smoothTransition _ / denom x = 0
  rw [Real.smoothTransition.zero_of_nonpos h',zero_div]

private theorem weight_support (j : I) :
    tsupport (weight j) ⊆ {x : X | 1/4 ≤ inner ℝ x (pole j)} := by
  have hClosed : IsClosed {x : X | 1/4 ≤ inner ℝ x (pole j)} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  apply closure_minimal _ hClosed
  intro x hx
  by_contra hn
  exact hx (weight_zero j x (lt_of_not_ge hn).le)

private theorem sphere_has_pole (x : X) (hx : x ∈ S) :
    ∃ j : I, 1/2 ≤ inner ℝ x (pole j) := by
  classical
  by_contra! h
  have habs (i : Fin 4) : |inner ℝ x (b i)| < 1/2 := by
    have hp := h (true,i)
    have hm := h (false,i)
    change inner ℝ x (b i) < 1/2 at hp
    change inner ℝ x (-(b i)) < 1/2 at hm
    rw [inner_neg_right] at hm
    exact abs_lt.mpr ⟨by linarith,hp⟩
  have hsq (i : Fin 4) : inner ℝ x (b i) ^ 2 < (1/2 : ℝ)^2 := by
    exact sq_lt_sq.mpr (by simpa using habs i)
  have hs : (∑ i : Fin 4, inner ℝ x (b i) ^ 2) < ∑ _i : Fin 4, (1/2 : ℝ)^2 :=
    Finset.sum_lt_sum (fun i _ => (hsq i).le) ⟨0,Finset.mem_univ _,hsq 0⟩
  have hNorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  simp only [← onb_apply, B4.sum_sq_inner_left, hNorm, one_pow] at hs
  norm_num at hs

private theorem weight_sum (x : X) (hx : x ∈ S) : ∑ j : I, weight j x = 1 := by
  obtain ⟨j,hj⟩ := sphere_has_pole x hx
  have hStep : 1 ≤ 4 * (inner ℝ x (pole j) - 1/4) := by linarith
  have hB : bump j x = 1 := Real.smoothTransition.one_of_one_le hStep
  have hT : 1 ≤ total x := hB ▸ bump_le_total j x
  have hD : denom x = total x := by
    change total x + (1 - Real.smoothTransition (total x)) = _
    rw [Real.smoothTransition.one_of_one_le hT, sub_self, add_zero]
  change (∑ j : I, bump j x / denom x) = _
  rw [← Finset.sum_div, show (∑ j : I, bump j x) = total x from rfl, hD]
  exact div_self (zero_lt_one.trans_le hT).ne'

#eval IO.eprintln "B1052:SIGNED_POLES_AND_LITERAL_PARTITION:NOT_PASS"

private def signedRotation (j : I) : OMap :=
  let shift := B4.equiv B4 (Equiv.swap n j.2)
  if j.1 then shift else shift.trans (LinearIsometryEquiv.neg ℝ)

private theorem signedRotation_apply (j : I) : signedRotation j (b n) = pole j := by
  have hSw : B4.equiv B4 (Equiv.swap n j.2) (b n) = b j.2 := by
    rw [← onb_apply n, OrthonormalBasis.equiv_apply_basis, Equiv.swap_apply_left, onb_apply]
  cases j with
  | mk s i =>
    cases s <;> simp [signedRotation,pole,hSw]

private theorem inc_perpendicular (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (y : Y) : t (inc y) = 0 := by
  let L : Y →ₗ[ℝ] ℝ := (EuclideanSpace.proj n).toLinearMap.comp inc.toLinearMap
  have hZ : L = 0 := by
    apply B3.toBasis.ext
    intro i
    change (inc (B3 i)) n = 0
    rw [hInc i, coord_b]
    have hne : n ≠ i.castSucc := by
      have hh : i.castSucc ≠ (Fin.last 3) := Fin.castSucc_ne_last i
      exact hh.symm
    simp only [hne, ite_false]
  rw [t_coord]
  exact DFunLike.congr_fun hZ y

private theorem same_chart_formula (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (O : OMap) (y : Y) :
    θ O (inc y) = O (inc y + Real.sqrt (1 - ‖y‖^2) • b n) := by
  have hT : tang (inc y) = inc y := by
    change inc y - t (inc y) • b n = inc y
    rw [inc_perpendicular inc hInc y,zero_smul,sub_zero]
  change O (tang (inc y) + Real.sqrt (1 - ‖tang (inc y)‖^2) • b n) = _
  rw [hT,inc.norm_map]

private theorem same_chart_height (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (j : I) (y : Y) :
    inner ℝ (θ (signedRotation j) (inc y)) (pole j) = Real.sqrt (1 - ‖y‖^2) := by
  have h := signedRotation_apply j
  have hbb : inner ℝ (b n) (b n) = 1 := by
    rw [real_inner_self_eq_norm_sq, ← onb_apply n, B4.norm_eq_one, one_pow]
  rw [same_chart_formula inc hInc, ← h, (signedRotation j).inner_map_map,
    inner_add_left,real_inner_smul_left]
  rw [show inner ℝ (inc y) (b n) = 0 from inc_perpendicular inc hInc y, hbb, mul_one,zero_add]

private theorem same_chart_smooth (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (O : OMap) :
    ContDiffOn ℝ ∞ (fun y : Y => θ O (inc y)) disk := by
  have hradicand : ContDiff ℝ ∞ (fun y : Y => 1 - ‖y‖^2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hsqrt := hradicand.contDiffOn.sqrt (s := disk) fun y hy => by
    have hnorm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    nlinarith [norm_nonneg y]
  have hArg : ContDiffOn ℝ ∞ (fun y : Y => inc y + Real.sqrt (1 - ‖y‖^2) • b n) disk :=
    inc.toContinuousLinearMap.contDiff.contDiffOn.add (hsqrt.smul contDiffOn_const)
  have hComp := O.toContinuousLinearEquiv.contDiff.comp_contDiffOn hArg
  exact hComp.congr fun y _ => same_chart_formula inc hInc O y

#eval IO.eprintln "B1052:SAME_ORTHOGONAL_CHARTS:NOT_PASS"



private def chartCutoff (inc : Y →ₗᵢ[ℝ] X) (j : I) : Y → ℝ :=
  disk.indicator (fun y => weight j (θ (signedRotation j) (inc y)))

private theorem chartCutoff_zero (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (j : I) (y : Y) (hy : y ∉ K₀) :
    chartCutoff inc j y = 0 := by
  by_cases hd : y ∈ disk
  · have h₁ : ‖y‖ < 1 := mem_ball_zero_iff.mp hd
    have h₂ : r₀ < ‖y‖ := lt_of_not_ge fun h => hy (mem_closedBall_zero_iff.mpr h)
    have h₃ : 0 ≤ 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
    have hFour : Real.sqrt (1 - ‖y‖^2) ≤ (1/4 : ℝ) := by
      have hp : 0 < ‖y‖ + (31/32 : ℝ) := by positivity
      have hh : (31/32 : ℝ)^2 < ‖y‖^2 := by nlinarith [mul_pos (sub_pos.mpr h₂) hp]
      have hh' : (Real.sqrt (1 - ‖y‖^2))^2 = 1 - ‖y‖^2 := Real.sq_sqrt h₃
      by_contra! hc
      have hsq := mul_pos (sub_pos.mpr hc)
        (show 0 < Real.sqrt (1 - ‖y‖^2) + (1/4 : ℝ) from by positivity)
      nlinarith
    rw [chartCutoff, Set.indicator_of_mem hd]
    exact weight_zero j _ ((same_chart_height inc hInc j y).trans_le hFour)
  · exact Set.indicator_of_notMem hd _

private theorem chartCutoff_contDiff (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (j : I) :
    ContDiff ℝ ∞ (chartCutoff inc j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hd : y ∈ disk
  · let raw := fun z : Y => weight j (θ (signedRotation j) (inc z))
    have hs : ContDiffOn ℝ ∞ raw disk :=
      (weight_smooth j).comp_contDiffOn (same_chart_smooth inc hInc (signedRotation j))
    apply ((hs y hd).contDiffAt (isOpen_ball.mem_nhds hd)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hd] with z hz
    exact Set.indicator_of_mem hz raw
  · have hn : y ∉ K₀ := fun h => hd (closedBall_subset_ball (by norm_num : r₀ < 1) h)
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Y => (0 : ℝ)) y).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with z hz
    exact chartCutoff_zero inc hInc j z hz

private theorem chartCutoff_lipschitz (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (j : I) :
    ∃ k : NNReal, LipschitzWith k (chartCutoff inc j) := by
  let χ := chartCutoff inc j
  have hs : ContDiff ℝ ∞ χ := chartCutoff_contDiff inc hInc j
  have hC : Continuous (fun y => ‖fderiv ℝ χ y‖) :=
    (hs.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuous.norm
  have hc : IsCompact K₀ := isCompact_closedBall _ _
  obtain ⟨K,hK⟩ := hc.bddAbove_image hC.continuousOn
  let k : NNReal := ⟨max K 0, le_max_right _ _⟩
  refine ⟨k, lipschitzWith_of_nnnorm_fderiv_le (hs.differentiable (by simp)) ?_⟩
  intro y
  change ‖fderiv ℝ χ y‖ ≤ max K 0
  by_cases hy : y ∈ K₀
  · exact (hK ⟨y,hy,rfl⟩).trans (le_max_left _ _)
  · have hZero : χ =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact chartCutoff_zero inc hInc j z hz
    rw [hZero.fderiv_eq]
    simp

private theorem chartCutoff_support (inc : Y →ₗᵢ[ℝ] X)
    (hInc : ∀ i : Fin 3, inc (B3 i) = b i.castSucc) (j : I) :
    tsupport (chartCutoff inc j) ⊆ K₀ := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra h; exact hy (chartCutoff_zero inc hInc j y h)

#eval IO.eprintln "B1052:SAME_COMPACT_EUCLIDEAN_CHART_CUTOFFS:NOT_PASS"



set_option linter.unusedVariables false in
theorem the_same_original_sphere_has_eight_actual_smooth_cutoffs_with_the_literal_chart_read :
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
  let I := Bool × Fin 4;
  let E3 := EuclideanSpace ℝ (Fin 3);
  let D₃ := Metric.ball (0 : E3) 1;
  let r₀ : ℝ := 31 / 32;
  let r₁ : ℝ := 63 / 64;
  let pole : I → E4 := fun j => if j.1 then b j.2 else -(b j.2);
  let bump : I → E4 → ℝ := fun j x => Real.smoothTransition (4 * (inner ℝ x (pole j) - 1/4));
  let total : E4 → ℝ := fun x => ∑ j : I, bump j x;
  let denominator : E4 → ℝ := fun x => total x + (1 - Real.smoothTransition (total x));
  let partition : I → E4 → ℝ := fun j x => bump j x / denominator x;
  0 < r₀ ∧ r₀ < r₁ ∧ r₁ < 1 ∧
  (∀ x, 0 < denominator x) ∧
  (∀ j : I, ContDiff ℝ ∞ (partition j) ∧ (∀ x, partition j x ∈ Icc (0 : ℝ) 1) ∧
    tsupport (partition j) ⊆ {x : E4 | 1/4 ≤ inner ℝ x (pole j)}) ∧
  (∀ x ∈ S, ∃ j : I, 1/2 ≤ inner ℝ x (pole j)) ∧
  (∀ x ∈ S, ∑ j : I, partition j x = 1) ∧
  ∃ inc : E3 →ₗᵢ[ℝ] E4,
    (∀ i : Fin 3, inc (EuclideanSpace.basisFun (Fin 3) ℝ i) = b i.castSucc) ∧
  ∃ (O : I → E4 ≃ₗᵢ[ℝ] E4) (χ : I → E3 → ℝ) (k : I → NNReal),
    (∀ j : I, O j (b n) = pole j) ∧
    (∀ j : I,
      (∀ y : ↥D₃, χ j y = partition j (θ (O j) (inc (y : E3)))) ∧
      (∀ y ∉ D₃, χ j y = 0) ∧
      ContDiff ℝ ∞ (χ j) ∧ LipschitzWith (k j) (χ j) ∧
      (∀ y, χ j y ∈ Icc (0 : ℝ) 1) ∧ tsupport (χ j) ⊆ Metric.closedBall 0 r₀)
:= by
  dsimp only
  classical
  have parent :=
    OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance.the_literal_spherical_collar_has_original_surface_measure_and_angular_distance
  dsimp only at parent
  obtain ⟨inc,hInc,_⟩ := parent
  choose k hk using fun j : I => chartCutoff_lipschitz inc hInc j
  refine ⟨by norm_num, by norm_num, by norm_num, denom_pos, ?_,
    sphere_has_pole,weight_sum,inc,hInc,signedRotation,chartCutoff inc,k,signedRotation_apply,?_⟩
  · exact fun j => ⟨weight_smooth j,weight_range j,weight_support j⟩
  · intro j
    refine ⟨fun y => Set.indicator_of_mem y.property _,fun y hy => Set.indicator_of_notMem hy _,
      chartCutoff_contDiff inc hInc j, hk j, ?_, chartCutoff_support inc hInc j⟩
    intro y
    by_cases h : y ∈ disk
    · rw [chartCutoff,Set.indicator_of_mem h]
      exact weight_range j _
    · rw [chartCutoff,Set.indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩


#eval IO.eprintln "B1052:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars

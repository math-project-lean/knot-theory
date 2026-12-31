import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition

noncomputable section
open Set Function Metric Filter
open scoped InnerProductSpace BigOperators ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsLocalizeTheirActualTraceFunctions

universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Index := Fin 4 × Bool

private def sgn (s : Bool) : ℝ := if s then 1 else -1

private def signed (j : Index) (x : E4) : ℝ := sgn j.2 * x j.1

private def bump (j : Index) (x : E4) : ℝ := expNegInvGlue (signed j x - 1 / 3)

private def denominator (x : E4) : ℝ := (∑ j : Index, bump j x) + (‖x‖ ^ 2 - 1) ^ 2

private def weight (j : Index) (x : E4) : ℝ := bump j x / denominator x

private def project (i : Fin 4) (x : E4) : E3 :=
  WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j))

private def lift (j : Index) (z : E3) : E4 :=
  WithLp.toLp 2 (j.1.insertNth (sgn j.2 * Real.sqrt (1 - ‖z‖ ^ 2)) (fun k : Fin 3 => z k))

private def innerCollar (j : Index) : Set E4 :=
  {x : E4 | ‖project j.1 x‖ ^ 2 < 15 / 16 ∧ x j.1 ∈ Ioo (0 : ℝ) (1 / 2)}

private def forward (j : Index) (x : E4) : E4 :=
  (1 - x j.1) • lift j (project j.1 x)

private def cutoff (t : ℝ) : ℝ :=
  expNegInvGlue (1 / 16 - t ^ 2) / expNegInvGlue (1 / 16)

private def coefficient (j : Index) (x : E4) : ℝ :=
  cutoff (x j.1) * weight j (lift j (project j.1 x))

private def localized {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E4 → V) (j : Index) (x : E4) : V :=
  coefficient j x • F (forward j x)

private def tube (i : Fin 4) : Set E4 :=
  {x : E4 | ‖project i x‖ ^ 2 < 15 / 16}

private def core (i : Fin 4) : Set E4 :=
  {x : E4 | ‖project i x‖ ^ 2 ≤ 8 / 9 ∧ |x i| ≤ 1 / 4}

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 1 / 16 - t ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  exact (expNegInvGlue.contDiff.comp h).div_const _

private theorem cutoff_at_zero : cutoff 0 = 1 := by
  simp [cutoff]

private theorem cutoff_zero (t : ℝ) (ht : (1 / 4 : ℝ) ≤ |t|) : cutoff t = 0 := by
  have hs : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) ht 2
  have h := expNegInvGlue.zero_of_nonpos (show (1 / 16 : ℝ) - t ^ 2 ≤ 0 by linarith only [hs])
  simp only [cutoff, h, zero_div]

private theorem cutoff_compact : HasCompactSupport cutoff := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)) ?_
  intro t ht
  apply cutoff_zero
  exact le_of_not_gt fun h => ht ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

private theorem coordinate_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
  contDiff_piLp_apply 2

private theorem project_smooth (i : Fin 4) : ContDiff ℝ ∞ (project i) :=
  contDiff_piLp' 2 fun k => coordinate_smooth (i.succAbove k)

private theorem tube_open (i : Fin 4) : IsOpen (tube i) :=
  isOpen_lt ((project_smooth i).continuous.norm.pow 2) continuous_const

private theorem lift_coordinate (j : Index) (z : E3) :
    lift j z j.1 = sgn j.2 * Real.sqrt (1 - ‖z‖ ^ 2) := by
  simp only [lift, PiLp.toLp_apply, Fin.insertNth_apply_same]

private theorem lift_smooth (j : Index) :
    ContDiffOn ℝ ∞ (lift j) {z : E3 | ‖z‖ ^ 2 < 15 / 16} := by
  have hRad : ContDiff ℝ ∞ (fun z : E3 => 1 - ‖z‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hSqrt : ContDiffOn ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2))
      {z : E3 | ‖z‖ ^ 2 < 15 / 16} := by
    apply hRad.contDiffOn.sqrt
    intro z hz
    change ‖z‖ ^ 2 < (15 : ℝ) / 16 at hz
    exact ne_of_gt (by linarith only [hz])
  apply contDiffOn_piLp'
  intro k
  rcases eq_or_ne k j.1 with hk | hk
  · subst k
    have h : ContDiffOn ℝ ∞ (fun z : E3 => sgn j.2 * Real.sqrt (1 - ‖z‖ ^ 2))
        {z : E3 | ‖z‖ ^ 2 < 15 / 16} := contDiffOn_const.mul hSqrt
    simpa only [lift_coordinate] using h
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    have hl : ContDiffOn ℝ ∞ (fun z : E3 => z l) {z : E3 | ‖z‖ ^ 2 < 15 / 16} :=
      contDiffOn_piLp_apply 2
    simpa only [lift, PiLp.toLp_apply, Fin.insertNth_apply_succAbove] using hl

private theorem lift_project_smooth (j : Index) :
    ContDiffOn ℝ ∞ (fun x : E4 => lift j (project j.1 x)) (tube j.1) :=
  (lift_smooth j).comp (project_smooth j.1).contDiffOn (fun _ hx => hx)

private theorem forward_smooth_tube (j : Index) : ContDiffOn ℝ ∞ (forward j) (tube j.1) :=
  (contDiff_const.sub (coordinate_smooth j.1)).contDiffOn.smul (lift_project_smooth j)

private theorem coefficient_smooth
    (hWeight : ∀ j : Index, ContDiff ℝ ∞ (weight j)) (j : Index) :
    ContDiffOn ℝ ∞ (coefficient j) (tube j.1) :=
  (cutoff_smooth.comp (coordinate_smooth j.1)).contDiffOn.mul
    ((hWeight j).comp_contDiffOn (lift_project_smooth j))

private theorem norm_split (i : Fin 4) (x : E4) :
    ‖x‖ ^ 2 = (x i) ^ 2 + ‖project i x‖ ^ 2 := by
  calc
    _ = ∑ k : Fin 4, (x k) ^ 2 := EuclideanSpace.real_norm_sq_eq x
    _ = (x i) ^ 2 + ∑ k : Fin 3, (x (i.succAbove k)) ^ 2 :=
      Fin.sum_univ_succAbove (fun k => (x k) ^ 2) i
    _ = _ := congrArg (fun a : ℝ => (x i) ^ 2 + a) (EuclideanSpace.real_norm_sq_eq (project i x)).symm

private theorem core_closed (i : Fin 4) : IsClosed (core i) := by
  exact (isClosed_le ((project_smooth i).continuous.norm.pow 2) continuous_const).inter
    (isClosed_le (coordinate_smooth i).continuous.abs continuous_const)

private theorem core_compact (i : Fin 4) : IsCompact (core i) := by
  refine (isCompact_closedBall (0 : E4) 1).of_isClosed_subset (core_closed i) ?_
  intro x hx
  have hP : ‖project i x‖ ^ 2 ≤ (8 : ℝ) / 9 := hx.1
  have hxA : |x i| ≤ (1 : ℝ) / 4 := hx.2
  have hC : (x i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxA 2
  rw [mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
  rw [norm_split i x]
  linarith only [hP, hC]

private theorem core_subset_tube (i : Fin 4) : core i ⊆ tube i := by
  intro x hx
  change ‖project i x‖ ^ 2 < (15 : ℝ) / 16
  exact hx.1.trans_lt (by norm_num)

private theorem core_of_positive_collar (j : Index) (x : E4) (hx : x ∈ core j.1)
    (ht : x j.1 ∈ Ioo (0 : ℝ) 1) : x ∈ innerCollar j := by
  have hA : |x j.1| ≤ (1 : ℝ) / 4 := hx.2
  exact ⟨core_subset_tube j.1 hx, ht.1, (le_abs_self _).trans_lt (hA.trans_lt (by norm_num))⟩

private theorem weight_lift_zero
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (j : Index) (z : E3) (hz : 8 / 9 < ‖z‖ ^ 2) : weight j (lift j z) = 0 := by
  have hS : sgn j.2 * sgn j.2 = 1 := by cases j.2 <;> norm_num [sgn]
  have hs : signed j (lift j z) = Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [signed, lift_coordinate, ← mul_assoc, hS, one_mul]
  have hSmall : Real.sqrt (1 - ‖z‖ ^ 2) < (1 : ℝ) / 3 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith only [hz])
  by_contra hn
  have hm : lift j z ∈ support (weight j) := hn
  have hG : (1 : ℝ) / 3 ≤ signed j (lift j z) := hSupport j (subset_closure hm)
  rw [hs] at hG
  exact not_le_of_gt hSmall hG

private theorem coefficient_zero
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (j : Index) (x : E4) (hx : x ∉ core j.1) : coefficient j x = 0 := by
  by_cases hP : ‖project j.1 x‖ ^ 2 ≤ (8 : ℝ) / 9
  · have hT : (1 : ℝ) / 4 < |x j.1| := lt_of_not_ge (fun h => hx ⟨hP, h⟩)
    simp only [coefficient, cutoff_zero _ hT.le, zero_mul]
  · simp only [coefficient, weight_lift_zero hSupport _ _ (lt_of_not_ge hP), mul_zero]

private theorem localized_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (F : E4 → V) (j : Index) (x : E4) (hx : x ∉ core j.1) : localized F j x = 0 := by
  rw [localized, coefficient_zero hSupport j x hx, zero_smul]

private theorem locally_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (F : E4 → V) (j : Index) (x : E4) (hx : x ∉ core j.1) :
    localized F j =ᶠ[𝓝 x] (fun _ : E4 => (0 : V)) := by
  filter_upwards [(core_closed j.1).isOpen_compl.mem_nhds hx] with y hy
  exact localized_zero hSupport F j y hy

private theorem derivative_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (F : E4 → V) (j : Index) (x : E4) (hx : x ∉ core j.1) :
    fderiv ℝ (localized F j) x = 0 :=
  (locally_zero hSupport F j x hx).fderiv_eq.trans (fderiv_const_apply _)

private theorem localized_smooth {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hWeight : ∀ j : Index, ContDiff ℝ ∞ (weight j))
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (F : E4 → V) (hF : ContDiff ℝ 1 F) (j : Index) : ContDiff ℝ 1 (localized F j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ core j.1
  · have ht := core_subset_tube j.1 hx
    have hcoef := (coefficient_smooth hWeight j).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hcomp := hF.comp_contDiffOn ((forward_smooth_tube j).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    exact ((hcoef.smul hcomp) x ht).contDiffAt ((tube_open j.1).mem_nhds ht)
  · exact contDiffAt_const.congr_of_eventuallyEq (locally_zero hSupport F j x hx)

private theorem localized_boundary {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E4 → V) (j : Index) (x : E4) (hx : x j.1 = 0) :
    localized F j x = weight j (lift j (project j.1 x)) • F (lift j (project j.1 x)) := by
  simp only [localized, coefficient, forward, hx, cutoff_at_zero, one_mul, sub_zero, one_smul]

private def control (j : Index) (x : E4) : ℝ :=
  ‖coefficient j x‖ + ‖fderiv ℝ (coefficient j) x‖ + ‖fderiv ℝ (forward j) x‖

private theorem uniform_control (hWeight : ∀ j : Index, ContDiff ℝ ∞ (weight j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Index) (x : E4), x ∈ core j.1 → control j x ≤ M := by
  have hLocal (j : Index) : ∃ M : ℝ, ∀ x ∈ core j.1, control j x ≤ M := by
    have hcoef := coefficient_smooth hWeight j
    have hDc := hcoef.continuousOn_fderiv_of_isOpen (tube_open j.1) (by simp)
    have hDf := (forward_smooth_tube j).continuousOn_fderiv_of_isOpen (tube_open j.1) (by simp)
    have hCont : ContinuousOn (control j) (tube j.1) :=
      (hcoef.continuousOn.norm.add hDc.norm).add hDf.norm
    obtain ⟨M, hM⟩ := (core_compact j.1).exists_bound_of_continuousOn
      (hCont.mono (core_subset_tube j.1))
    exact ⟨M, fun x hx => (le_abs_self (control j x)).trans (by
      simpa only [Real.norm_eq_abs] using hM x hx)⟩
  choose bounds hb using hLocal
  let M : ℝ := ∑ j : Index, max 0 (bounds j)
  refine ⟨M, Finset.sum_nonneg (fun j _ => le_max_left 0 (bounds j)), ?_⟩
  intro j x hx
  exact (hb j x hx).trans <| (le_max_right 0 (bounds j)).trans <|
    Finset.single_le_sum (fun k _ => le_max_left 0 (bounds k)) (Finset.mem_univ j)

private theorem localized_derivative_bound {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hWeight : ∀ j : Index, ContDiff ℝ ∞ (weight j))
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (hForward : ∀ j : Index, IsOpen (innerCollar j) ∧ ContDiffOn ℝ ∞ (forward j) (innerCollar j))
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ (j : Index) (x : E4), x ∈ core j.1 → control j x ≤ M)
    (F : E4 → V) (hF : ContDiff ℝ 1 F) (j : Index) (x : E4) (hx : x ∈ innerCollar j) :
    ‖fderiv ℝ (localized F j) x‖ ≤ (M + M ^ 2) *
      (‖F (forward j x)‖ + ‖fderiv ℝ F (forward j x)‖) := by
  by_cases hCore : x ∈ core j.1
  · let y := forward j x
    let dF := fderiv ℝ F y
    let dForward := fderiv ℝ (forward j) x
    let dCoef := fderiv ℝ (coefficient j) x
    have ht : x ∈ tube j.1 := core_subset_tube j.1 hCore
    have hCoefDiff : DifferentiableAt ℝ (coefficient j) x :=
      (((coefficient_smooth hWeight j) x ht).contDiffAt
        ((tube_open j.1).mem_nhds ht)).differentiableAt (by simp)
    have hForwardDiff : DifferentiableAt ℝ (forward j) x :=
      (((hForward j).2 x hx).contDiffAt ((hForward j).1.mem_nhds hx)).differentiableAt (by simp)
    have hFDiff : DifferentiableAt ℝ F y := hF.differentiable (by simp) y
    have hD : HasFDerivAt (localized F j)
        (coefficient j x • (dF.comp dForward) + dCoef.smulRight (F y)) x :=
      hCoefDiff.hasFDerivAt.smul (hFDiff.hasFDerivAt.comp x hForwardDiff.hasFDerivAt)
    have hCtrl : ‖coefficient j x‖ + ‖dCoef‖ + ‖dForward‖ ≤ M := hBound j x hCore
    have hc : ‖coefficient j x‖ ≤ M := by
      linarith only [hCtrl, norm_nonneg dCoef, norm_nonneg dForward]
    have hd : ‖dCoef‖ ≤ M := by
      linarith only [hCtrl, norm_nonneg (coefficient j x), norm_nonneg dForward]
    have hg : ‖dForward‖ ≤ M := by
      linarith only [hCtrl, norm_nonneg (coefficient j x), norm_nonneg dCoef]
    rw [hD.fderiv]
    calc
      _ ≤ ‖coefficient j x • (dF.comp dForward)‖ + ‖dCoef.smulRight (F y)‖ :=
        norm_add_le _ _
      _ ≤ ‖coefficient j x‖ * (‖dF‖ * ‖dForward‖) + ‖dCoef‖ * ‖F y‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        apply add_le_add
        · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le dF dForward) (norm_nonneg _))
        · rfl
      _ ≤ M * (‖dF‖ * M) + M * ‖F y‖ := by
        apply add_le_add
        · exact mul_le_mul hc (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) (by positivity) hM
        · exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ ≤ (M + M ^ 2) * (‖F y‖ + ‖dF‖) := by
        nlinarith only [mul_nonneg hM (norm_nonneg dF), mul_nonneg (sq_nonneg M) (norm_nonneg (F y))]
  · rw [derivative_zero hSupport F j x hCore, norm_zero]
    positivity

private theorem localize
    (hWeight : ∀ j : Index, ContDiff ℝ ∞ (weight j))
    (hSupport : ∀ j : Index, tsupport (weight j) ⊆ {x : E4 | 1 / 3 ≤ signed j x})
    (hForward : ∀ j : Index, IsOpen (innerCollar j) ∧ ContDiffOn ℝ ∞ (forward j) (innerCollar j))
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : E4 → V), ContDiff ℝ 1 F →
        (∀ j : Index, ContDiff ℝ 1 (localized F j) ∧ HasCompactSupport (localized F j)) ∧
        (∀ (j : Index) (x : E4), x j.1 = 0 →
          localized F j x = weight j (lift j (project j.1 x)) • F (lift j (project j.1 x))) ∧
        (∀ (j : Index) (x : E4), x j.1 ∈ Ioo (0 : ℝ) 1 →
          x ∉ innerCollar j → fderiv ℝ (localized F j) x = 0) ∧
        ∀ (j : Index) (x : E4), x ∈ innerCollar j →
          ‖fderiv ℝ (localized F j) x‖ ≤ C * (‖F (forward j x)‖ + ‖fderiv ℝ F (forward j x)‖) := by
  obtain ⟨M, hM, hBound⟩ := uniform_control hWeight
  refine ⟨M + M ^ 2, by positivity, ?_⟩
  intro F hF
  refine ⟨fun j => ⟨localized_smooth hWeight hSupport F hF j,
    HasCompactSupport.intro (core_compact j.1) (localized_zero hSupport F j)⟩,
    localized_boundary F, ?_, localized_derivative_bound hWeight hSupport hForward M hM hBound F hF⟩
  intro j x ht hx
  exact derivative_zero hSupport F j x (fun hc => hx (core_of_positive_collar j x hc ht))


theorem the_same_unit_ball_p3_sphere_caps_localize_their_actual_trace_functions :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
    let E4 := S4StereographicMetric.E4
    let E3 := EuclideanSpace ℝ (Fin 3)
    let I := Fin 4 × Bool
    let signed := fun (j : I) (x : E4) => (if j.2 then (1 : ℝ) else -1) * x j.1
    let b := fun (j : I) (x : E4) => expNegInvGlue (signed j x - 1 / 3)
    let den := fun (x : E4) => (∑ j : I, b j x) + (‖x‖ ^ 2 - 1) ^ 2
    let w := fun (j : I) (x : E4) => b j x / den x
    let P := fun (i : Fin 4) (x : E4) => (WithLp.toLp 2 (fun j : Fin 3 => x (i.succAbove j)) : E3)
    let Φ := fun (j : I) (z : E3) =>
      (WithLp.toLp 2 (j.1.insertNth ((if j.2 then (1 : ℝ) else -1) * Real.sqrt (1 - ‖z‖ ^ 2))
        (fun k : Fin 3 => z k)) : E4)
    let innerCollar := fun (j : I) =>
      {x : E4 | ‖P j.1 x‖ ^ 2 < 15 / 16 ∧ x j.1 ∈ Set.Ioo (0 : ℝ) (1 / 2)}
    let forward := fun (j : I) (x : E4) => (1 - x j.1) • Φ j (P j.1 x)
    ∃ (T : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ ∞ T ∧ T 0 = 1 ∧ HasCompactSupport T ∧ 0 ≤ C ∧
      (∀ t : ℝ, (1 / 4 : ℝ) ≤ |t| → T t = 0) ∧
      ∀ (F : E4 → V), ContDiff ℝ 1 F →
        let localized := fun (j : I) (x : E4) =>
          (T (x j.1) * w j (Φ j (P j.1 x))) • F (forward j x)
        (∀ j : I, ContDiff ℝ 1 (localized j) ∧ HasCompactSupport (localized j)) ∧
        (∀ (j : I) (x : E4), x j.1 = 0 →
          localized j x = w j (Φ j (P j.1 x)) • F (Φ j (P j.1 x))) ∧
        (∀ (j : I) (x : E4), x j.1 ∈ Set.Ioo (0 : ℝ) 1 →
          x ∉ innerCollar j → fderiv ℝ (localized j) x = 0) ∧
        ∀ (j : I) (x : E4), x ∈ innerCollar j →
          ‖fderiv ℝ (localized j) x‖ ≤ C * (‖F (forward j x)‖ + ‖fderiv ℝ F (forward j x)‖) := by
  intro V _ _ _
  dsimp only
  have hPartition :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition.the_same_unit_ball_p3_sphere_has_its_actual_smooth_cap_partition
  have hCollar :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsHaveTheirActualCollarJacobian.the_same_unit_ball_p3_sphere_caps_have_their_actual_collar_jacobian
  have hForward : ∀ j : Index, IsOpen (innerCollar j) ∧ ContDiffOn ℝ ∞ (forward j) (innerCollar j) :=
    fun j => ⟨(hCollar j.1 j.2).1, (hCollar j.1 j.2).2.2.1⟩
  obtain ⟨C, hC, hLocal⟩ := localize hPartition.2.1 hPartition.2.2.2.2.1 hForward V
  exact ⟨cutoff, C, cutoff_smooth, cutoff_at_zero, cutoff_compact, hC, cutoff_zero, hLocal⟩

#print axioms the_same_unit_ball_p3_sphere_caps_localize_their_actual_trace_functions

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereCapsLocalizeTheirActualTraceFunctions

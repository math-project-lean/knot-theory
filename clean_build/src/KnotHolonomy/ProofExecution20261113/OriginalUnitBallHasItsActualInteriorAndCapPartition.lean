import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualSmoothCapPartition

noncomputable section

open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualInteriorAndCapPartition

abbrev E4 := S4StereographicMetric.E4
abbrev Cap := Fin 4 × Bool

def signed (j : Cap) (x : E4) : ℝ := (if j.2 then 1 else -1) * x j.1
def radial (x : E4) : E4 := ‖x‖⁻¹ • x
def baseWeight (j : Cap) (x : E4) : ℝ :=
  let b := fun (i : Cap) => expNegInvGlue (signed i x - 1 / 3)
  b j / ((∑ i : Cap, b i) + (‖x‖ ^ 2 - 1) ^ 2)

def collarCut (x : E4) : ℝ :=
  Real.smoothTransition ((64 / 13 : ℝ) * (‖x‖ ^ 2 - 9 / 16))

def compactCut (x : E4) : ℝ :=
  Real.smoothTransition ((256 / 35 : ℝ) * (81 / 64 - ‖x‖ ^ 2))

def interior (x : E4) : ℝ := 1 - collarCut x
def collar (j : Cap) (x : E4) : ℝ := collarCut x * compactCut x * baseWeight j (radial x)
def piece : Option Cap → E4 → ℝ
  | none => interior
  | some j => collar j

def ExpectedActualClosedBallCutoffPartition : Prop :=
  let B := Metric.ball (0 : E4) (17 / 16)
  let K := Metric.closedBall (0 : E4) (5 / 4)
  (∀ a : Option Cap, ContDiff ℝ ∞ (piece a) ∧ HasCompactSupport (piece a) ∧
    ∀ x : E4, piece a x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x ∈ B, ∑ a : Option Cap, piece a x = 1) ∧
  (∀ x ∈ B, ∀ i : Fin 4, (∑ a : Option Cap,
    fderiv ℝ (piece a) x (S4StereographicMetric.basis i)) = 0) ∧
  tsupport interior ⊆ Metric.closedBall (0 : E4) (7 / 8) ∧
  (∀ j : Cap, tsupport (collar j) ⊆ {x : E4 |
    ‖x‖ ∈ Set.Icc (3 / 4 : ℝ) (9 / 8) ∧ (1 / 3 : ℝ) ≤ signed j (radial x)}) ∧
  (∀ j : Cap, ∀ x ∈ tsupport (collar j),
    |1 - ‖x‖| < (1 / 2 : ℝ) ∧
    (1 / 4 : ℝ) < signed j (radial x)) ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ K, ∀ a : Option Cap, ‖fderiv ℝ (piece a) x‖ ≤ C

private theorem squared_norm_smooth : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2) :=
  contDiff_norm_sq ℝ

private theorem collar_cut_smooth : ContDiff ℝ ∞ collarCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (squared_norm_smooth.sub contDiff_const))

private theorem compact_cut_smooth : ContDiff ℝ ∞ compactCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub squared_norm_smooth))

private theorem collar_cut_zero (x : E4) (hx : ‖x‖ ≤ 3 / 4) : collarCut x = 0 := by
  have hs := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 3 / 4)).2 hx
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith only [hs]

private theorem collar_cut_one (x : E4) (hx : (7 / 8 : ℝ) ≤ ‖x‖) : collarCut x = 1 := by
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 8) (norm_nonneg x)).2 hx
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [hs]

private theorem compact_cut_one (x : E4) (hx : ‖x‖ ≤ 17 / 16) : compactCut x = 1 := by
  have hs := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 17 / 16)).2 hx
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [hs]

private theorem compact_cut_zero (x : E4) (hx : (9 / 8 : ℝ) ≤ ‖x‖) : compactCut x = 0 := by
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) (norm_nonneg x)).2 hx
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith only [hs]

private theorem radial_smooth_at {x : E4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ radial x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private theorem radial_norm_one {x : E4} (hx : x ≠ 0) : ‖radial x‖ = 1 := by
  rw [radial, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem interior_support : tsupport interior ⊆ Metric.closedBall (0 : E4) (7 / 8) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change interior x ≠ 0 at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (by rw [interior, collar_cut_one x h.le, sub_self])

private theorem signed_coordinate_continuous (j : Cap) : Continuous (signed j) :=
  continuous_const.mul (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j.1).continuous

private theorem collar_support (j : Cap)
    (hBase : tsupport (baseWeight j) ⊆ {x : E4 | (1 / 3 : ℝ) ≤ signed j x}) :
    tsupport (collar j) ⊆ {x : E4 |
      ‖x‖ ∈ Set.Icc (3 / 4 : ℝ) (9 / 8) ∧ (1 / 3 : ℝ) ≤ signed j (radial x)} := by
  let R := {x : E4 | ‖x‖ ∈ Set.Icc (3 / 4 : ℝ) (9 / 8)}
  have hClosedR : IsClosed R := isClosed_Icc.preimage continuous_norm
  have hNonzero (x : E4) (hx : x ∈ R) : x ≠ 0 := by
    intro h
    have hLower : (3 / 4 : ℝ) ≤ ‖x‖ := hx.1
    subst x
    norm_num at hLower
  have hRadial : Continuous (fun x : R => radial (x : E4)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (radial_smooth_at (hNonzero x x.property)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hClosedCap :
      IsClosed ((fun x : R => (x : E4)) ⁻¹' {x : E4 | (1 / 3 : ℝ) ≤ signed j (radial x)}) :=
    isClosed_le continuous_const ((signed_coordinate_continuous j).comp hRadial)
  apply closure_minimal _ (hClosedR.inter_preimage_val_iff.mp hClosedCap)
  intro x hx
  change collar j x ≠ 0 at hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra! h
    exact hx (by simp only [collar, collar_cut_zero x h.le, zero_mul])
  · by_contra! h
    exact hx (by simp only [collar, compact_cut_zero x h.le, mul_zero, zero_mul])
  · apply hBase
    apply subset_closure
    change baseWeight j (radial x) ≠ 0
    intro h
    exact hx (by simp only [collar, h, mul_zero])

private theorem collar_smooth (j : Cap) (hBase : ContDiff ℝ ∞ (baseWeight j)) :
    ContDiff ℝ ∞ (collar j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hBall : Metric.ball (0 : E4) (3 / 4) ∈ 𝓝 (0 : E4) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    filter_upwards [hBall] with z hz
    have hn : ‖z‖ < (3 / 4 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    simp only [collar, collar_cut_zero z hn.le, zero_mul]
  · exact (collar_cut_smooth.contDiffAt.mul compact_cut_smooth.contDiffAt).mul
      (hBase.contDiffAt.comp x (radial_smooth_at hx))

theorem the_original_unit_ball_has_its_actual_interior_and_cap_partition :
    ExpectedActualClosedBallCutoffPartition := by
  unfold ExpectedActualClosedBallCutoffPartition
  intro B K
  have hBase :=
    OriginalUnitBallP3SphereHasItsActualSmoothCapPartition.the_same_unit_ball_p3_sphere_has_its_actual_smooth_cap_partition
  have hBaseSmooth (j : Cap) : ContDiff ℝ ∞ (baseWeight j) := hBase.2.1 j
  have hBaseBounds (x : E4) (j : Cap) : baseWeight j x ∈ Set.Icc (0 : ℝ) 1 :=
    hBase.2.2.1 x j
  have hSphere (x : ↥(Metric.sphere (0 : E4) 1)) : ∑ j : Cap, baseWeight j x.val = 1 :=
    hBase.2.2.2.1 x
  have hSupport (j : Cap) :
      tsupport (collar j) ⊆ {x : E4 |
        ‖x‖ ∈ Set.Icc (3 / 4 : ℝ) (9 / 8) ∧ (1 / 3 : ℝ) ≤ signed j (radial x)} :=
    collar_support j (hBase.2.2.2.2.1 j)
  have hSmooth (a : Option Cap) : ContDiff ℝ ∞ (piece a) := by
    cases a with
    | none => exact contDiff_const.sub collar_cut_smooth
    | some j => exact collar_smooth j (hBaseSmooth j)
  have hCompact (a : Option Cap) : HasCompactSupport (piece a) := by
    cases a with
    | none =>
      exact (isCompact_closedBall (0 : E4) (7 / 8)).of_isClosed_subset
        isClosed_closure interior_support
    | some j =>
      refine (isCompact_closedBall (0 : E4) (9 / 8)).of_isClosed_subset isClosed_closure ?_
      intro x hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hSupport j hx).1.2
  have hBounds (a : Option Cap) (x : E4) : piece a x ∈ Set.Icc (0 : ℝ) 1 := by
    have hc₀ : 0 ≤ collarCut x := Real.smoothTransition.nonneg _
    have hc₁ : collarCut x ≤ 1 := Real.smoothTransition.le_one _
    cases a with
    | none =>
      change 0 ≤ 1 - collarCut x ∧ 1 - collarCut x ≤ 1
      exact ⟨sub_nonneg.mpr hc₁, sub_le_self _ hc₀⟩
    | some j =>
      have hk₀ : 0 ≤ compactCut x := Real.smoothTransition.nonneg _
      have hk₁ : compactCut x ≤ 1 := Real.smoothTransition.le_one _
      obtain ⟨hw₀, hw₁⟩ := hBaseBounds (radial x) j
      change 0 ≤ collarCut x * compactCut x * baseWeight j (radial x) ∧
        collarCut x * compactCut x * baseWeight j (radial x) ≤ 1
      refine ⟨mul_nonneg (mul_nonneg hc₀ hk₀) hw₀, ?_⟩
      calc
        _ ≤ (collarCut x * compactCut x) * 1 :=
          mul_le_mul_of_nonneg_left hw₁ (mul_nonneg hc₀ hk₀)
        _ = collarCut x * compactCut x := mul_one _
        _ ≤ 1 * 1 := mul_le_mul hc₁ hk₁ hk₀ zero_le_one
        _ = 1 := one_mul _
  have hSum (x : E4) (hx : x ∈ B) : ∑ a : Option Cap, piece a x = 1 := by
    have hBallNorm : ‖x‖ < (17 / 16 : ℝ) := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hx
    have hSplit :
        (∑ a : Option Cap, piece a x) =
          interior x + (collarCut x * compactCut x) * (∑ j : Cap, baseWeight j (radial x)) := by
      simp only [Fintype.sum_option, piece, collar, Finset.mul_sum]
    rw [hSplit, compact_cut_one x hBallNorm.le, mul_one, interior]
    by_cases h : x = 0
    · have hZero := collar_cut_zero x (by rw [h, norm_zero]; norm_num)
      simp only [hZero, sub_zero, zero_mul, add_zero]
    · let q : ↥(Metric.sphere (0 : E4) 1) := ⟨radial x, by
        simpa only [Metric.mem_sphere, dist_zero_right] using radial_norm_one h⟩
      have hOne : ∑ j : Cap, baseWeight j (radial x) = 1 := hSphere q
      rw [hOne, mul_one, sub_add_cancel]
  have hDerivative (x : E4) (hx : x ∈ B) (i : Fin 4) :
      (∑ a : Option Cap, fderiv ℝ (piece a) x (S4StereographicMetric.basis i)) = 0 := by
    have hLocal : (fun z : E4 => ∑ a : Option Cap, piece a z) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      exact hSum z hz
    have hAt := hLocal.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply, fderiv_fun_sum (fun a _ => (hSmooth a).differentiable (by simp) x)] at hAt
    have hEval := congrArg (fun T : E4 →L[ℝ] ℝ => T (S4StereographicMetric.basis i)) hAt
    simpa only [sum_apply, zero_apply] using hEval
  refine ⟨fun a => ⟨hSmooth a, hCompact a, hBounds a⟩, hSum, hDerivative, interior_support,
    hSupport, ?_, ?_⟩
  · intro j x hx
    obtain ⟨⟨hLower, hUpper⟩, hSign⟩ := hSupport j hx
    exact ⟨abs_lt.mpr ⟨by linarith only [hUpper], by linarith only [hLower]⟩,
      (by norm_num : (1 / 4 : ℝ) < 1 / 3).trans_le hSign⟩
  · let T := fun (x : E4) (a : Option Cap) => fderiv ℝ (piece a) x
    have hT : Continuous T :=
      continuous_pi fun a => (hSmooth a).continuous_fderiv (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) (5 / 4)).exists_bound_of_continuousOn
      hT.continuousOn
    refine ⟨max M 0 + 1, by positivity, ?_⟩
    intro x hx a
    exact (norm_le_pi_norm (T x) a).trans
      ((hM x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))

#print axioms the_original_unit_ball_has_its_actual_interior_and_cap_partition

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualInteriorAndCapPartition

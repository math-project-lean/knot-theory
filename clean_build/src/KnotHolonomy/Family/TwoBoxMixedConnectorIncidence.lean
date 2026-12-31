import KnotHolonomy.Family.TwoBoxConnectorJetData

/-!
# Actual mixed connector incidence for the fixed two-box geometry

Coordinate/ODE lemmas concern the actual frozen motions. No desired movie,
embedding, isotopy, named Conway equality or scalar monotonicity certificate
is an input. The later secant movie/source charts are outside this module.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Family.TwoBoxMixedConnectorIncidence
open DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals DoubleTwistPieceData
open DoubleTwistPieceEvaluations TwoBoxConnectorArcData
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev R3 := SphereChart.R3

theorem width_ge_six (m : ℕ) (hm : 2 ≤ m) : (6 : ℝ) ≤ width m := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp [width]
  linarith

theorem leftRate_neg (m : ℕ) (hm : 2 ≤ m) : TwoBoxLeftBoxMotion.leftRate m < 0 := by
  have hw := width_ge_six m hm
  have hp := TwoBoxFamilyCoordinates.width_positive m
  have h : 2 / width m < (1 : ℝ) := (div_lt_one hp).mpr (by linarith)
  dsimp [TwoBoxLeftBoxMotion.leftRate]
  linarith

theorem neg_one_lt_leftRate (m : ℕ) : (-1 : ℝ) < TwoBoxLeftBoxMotion.leftRate m := by
  have h : 0 < 2 / width m := div_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m)
  dsimp [TwoBoxLeftBoxMotion.leftRate]
  linarith

/-- A sign cannot change along a continuous actual trajectory without a zero. -/
private theorem positive_of_continuous_ne_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∀ t, f t ≠ 0) (h0 : 0 < f 0) (t : ℝ) : 0 < f t := by
  by_contra h
  have ht : f t ≤ 0 := le_of_not_gt h
  rcases le_total 0 t with htime | htime
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc' htime hf.continuousOn ⟨ht,h0.le⟩
    exact hne s hs
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc htime hf.continuousOn ⟨ht,h0.le⟩
    exact hne s hs

theorem leftMotion_hasDerivAt (m : ℕ) (p : R3) (t : ℝ) :
    HasDerivAt (fun s => TwoBoxLeftBoxMotion.leftMotion m s p)
      (TwoBoxLeftBoxMotion.leftField m (t,TwoBoxLeftBoxMotion.leftMotion m t p)) t := by
  simpa only [TwoBoxLeftBoxMotion.leftMotion, ParametricLocalMotion.flowDiffeomorph_apply] using
    normedTimeDependentFlow_hasDerivAt (TwoBoxLeftBoxMotion.leftField m)
      (TwoBoxLeftBoxMotion.leftField_smooth m) (TwoBoxLeftBoxMotion.leftField_compact m) p t

/-- Literal transverse velocity zero for the actual shrink field. -/
theorem shrinkMotion_y (m : ℕ) (t : ℝ) (p : R3) :
    TwoBoxRightBoxMotion.shrinkMotion m t p 1 = p 1 := by
  have hd : ∀ s, HasDerivAt (fun u => TwoBoxRightBoxMotion.shrinkMotion m u p 1) 0 s := by
    intro s
    have h := hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt
      (TwoBoxRightBoxMotion.shrinkField m) (TwoBoxRightBoxMotion.shrinkField_smooth m)
      (TwoBoxRightBoxMotion.shrinkField_compact m) p s) (1 : Fin 3)
    convert! h using 1
    change (0 : ℝ) = (_ : ℝ) * 0
    simp
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [TwoBoxRightBoxMotion.shrinkMotion_zero] using h

/-- Actual left axial order follows from native injectivity and fixed y,z. -/
theorem leftMotion_axial_strictMono (m : ℕ) (t y z : ℝ) :
    StrictMono (fun x : ℝ => TwoBoxLeftBoxMotion.leftMotion m t ![x,y,z] 0) := by
  intro x₁ x₂ hx
  let f : ℝ → ℝ := fun s => TwoBoxLeftBoxMotion.leftMotion m s ![x₂,y,z] 0 -
    TwoBoxLeftBoxMotion.leftMotion m s ![x₁,y,z] 0
  have hc (p : R3) : Continuous (fun s => TwoBoxLeftBoxMotion.leftMotion m s p 0) :=
    (continuous_apply (0 : Fin 3)).comp
      ((TwoBoxLeftBoxMotion.leftMotion_smooth m).continuous.comp (continuous_id.prodMk continuous_const))
  have hne : ∀ s, f s ≠ 0 := by
    intro s he
    have hmap : TwoBoxLeftBoxMotion.leftMotion m s ![x₂,y,z] =
        TwoBoxLeftBoxMotion.leftMotion m s ![x₁,y,z] := by
      ext j
      fin_cases j
      · change TwoBoxLeftBoxMotion.leftMotion m s ![x₂,y,z] 0 =
          TwoBoxLeftBoxMotion.leftMotion m s ![x₁,y,z] 0
        dsimp [f] at he
        exact sub_eq_zero.mp he
      · change TwoBoxLeftBoxMotion.leftMotion m s ![x₂,y,z] 1 =
          TwoBoxLeftBoxMotion.leftMotion m s ![x₁,y,z] 1
        simp only [TwoBoxLeftBoxMotion.leftMotion_y, Matrix.cons_val_one]
      · change TwoBoxLeftBoxMotion.leftMotion m s ![x₂,y,z] 2 =
          TwoBoxLeftBoxMotion.leftMotion m s ![x₁,y,z] 2
        simp only [TwoBoxLeftBoxMotion.leftMotion_z, Matrix.cons_val_two]
    have hin := (TwoBoxLeftBoxMotion.leftMotion m s).injective hmap
    have heq := congrFun hin 0
    change x₂ = x₁ at heq
    linarith
  have hpos := positive_of_continuous_ne_zero ((hc _).sub (hc _)) hne
    (by dsimp [f]; simp only [TwoBoxLeftBoxMotion.leftMotion_zero,Matrix.cons_val_zero]; linarith) t
  dsimp [f] at hpos
  change TwoBoxLeftBoxMotion.leftMotion m t ![x₁,y,z] 0 <
    TwoBoxLeftBoxMotion.leftMotion m t ![x₂,y,z] 0
  linarith

/-- Actual shrink axial order, without an arbitrary planar-order assumption. -/
theorem shrinkMotion_axial_strictMono (m : ℕ) (t y z : ℝ) :
    StrictMono (fun x : ℝ => TwoBoxRightBoxMotion.shrinkMotion m t ![x,y,z] 0) := by
  intro x₁ x₂ hx
  let f : ℝ → ℝ := fun s => TwoBoxRightBoxMotion.shrinkMotion m s ![x₂,y,z] 0 -
    TwoBoxRightBoxMotion.shrinkMotion m s ![x₁,y,z] 0
  have hc (p : R3) : Continuous (fun s => TwoBoxRightBoxMotion.shrinkMotion m s p 0) :=
    (continuous_apply (0 : Fin 3)).comp
      ((TwoBoxRightBoxMotion.shrinkMotion_smooth m).continuous.comp (continuous_id.prodMk continuous_const))
  have hne : ∀ s, f s ≠ 0 := by
    intro s he
    have hmap : TwoBoxRightBoxMotion.shrinkMotion m s ![x₂,y,z] =
        TwoBoxRightBoxMotion.shrinkMotion m s ![x₁,y,z] := by
      ext j
      fin_cases j
      · change TwoBoxRightBoxMotion.shrinkMotion m s ![x₂,y,z] 0 =
          TwoBoxRightBoxMotion.shrinkMotion m s ![x₁,y,z] 0
        dsimp [f] at he
        exact sub_eq_zero.mp he
      · change TwoBoxRightBoxMotion.shrinkMotion m s ![x₂,y,z] 1 =
          TwoBoxRightBoxMotion.shrinkMotion m s ![x₁,y,z] 1
        simp only [shrinkMotion_y, Matrix.cons_val_one]
      · change TwoBoxRightBoxMotion.shrinkMotion m s ![x₂,y,z] 2 =
          TwoBoxRightBoxMotion.shrinkMotion m s ![x₁,y,z] 2
        simp only [TwoBoxRightBoxMotion.shrinkMotion_z, Matrix.cons_val_two]
    have hin := (TwoBoxRightBoxMotion.shrinkMotion m s).injective hmap
    have heq := congrFun hin 0
    change x₂ = x₁ at heq
    linarith
  have hpos := positive_of_continuous_ne_zero ((hc _).sub (hc _)) hne
    (by dsimp [f]; simp only [TwoBoxRightBoxMotion.shrinkMotion_zero,Matrix.cons_val_zero]; linarith) t
  dsimp [f] at hpos
  change TwoBoxRightBoxMotion.shrinkMotion m t ![x₁,y,z] 0 <
    TwoBoxRightBoxMotion.shrinkMotion m t ![x₂,y,z] 0
  linarith

def stationaryRoot (m : ℕ) : ℝ := 4 / TwoBoxLeftBoxMotion.leftRate m

theorem leftRate_mul_stationaryRoot (m : ℕ) (hm : 2 ≤ m) :
    TwoBoxLeftBoxMotion.leftRate m * stationaryRoot m = 4 := by
  dsimp [stationaryRoot]
  field_simp [(leftRate_neg m hm).ne]

theorem stationaryRoot_lt_neg_four (m : ℕ) (hm : 2 ≤ m) : stationaryRoot m < -4 := by
  apply (div_lt_iff_of_neg (leftRate_neg m hm)).mpr
  nlinarith [neg_one_lt_leftRate m]

theorem leftSpatialCutoff_nonneg (m : ℕ) (p : R3) :
    0 ≤ TwoBoxLeftBoxMotion.leftSpatialCutoff m p := by
  exact mul_nonneg (mul_nonneg (TwoBoxLeftBoxMotion.intervalCutoff_bounds _ _ _).1
    (TwoBoxLeftBoxMotion.intervalCutoff_bounds _ _ _).1) (TwoBoxLeftBoxMotion.heightCutoff_bounds _).1

/-- Exact Eulerian root factor; no support-plateau premise is used. -/
theorem leftField_x_eq (m : ℕ) (t : ℝ) (p : R3) :
    TwoBoxLeftBoxMotion.leftField m (t,p) 0 =
      (TwoBoxLeftBoxMotion.leftSpatialCutoff m p * deriv Real.smoothTransition t /
        TwoBoxLeftBoxMotion.leftScale m t) * (-4 + TwoBoxLeftBoxMotion.leftRate m * p 0) := by
  change TwoBoxLeftBoxMotion.leftSpatialCutoff m p * deriv Real.smoothTransition t *
    (-4 + TwoBoxLeftBoxMotion.leftRate m / TwoBoxLeftBoxMotion.leftScale m t *
      (p 0 - TwoBoxLeftBoxMotion.leftShift t)) = _
  rw [TwoBoxLeftBoxMotion.leftShift]
  field_simp [(TwoBoxLeftBoxMotion.leftScale_pos m t).ne']
  rw [TwoBoxLeftBoxMotion.leftScale]
  ring

theorem leftMotion_stationaryRoot (m : ℕ) (hm : 2 ≤ m) (t y z : ℝ) :
    TwoBoxLeftBoxMotion.leftMotion m t ![stationaryRoot m,y,z] = ![stationaryRoot m,y,z] := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxLeftBoxMotion.leftField m)
    (TwoBoxLeftBoxMotion.leftField_smooth m) (TwoBoxLeftBoxMotion.leftField_compact m)
    (γ := fun _ => ![stationaryRoot m,y,z])
  · intro s
    have he : TwoBoxLeftBoxMotion.leftField m (s,![stationaryRoot m,y,z]) = 0 := by
      ext i
      fin_cases i
      · change TwoBoxLeftBoxMotion.leftField m (s,![stationaryRoot m,y,z]) 0 = 0
        rw [leftField_x_eq]
        simp only [Matrix.cons_val_zero,leftRate_mul_stationaryRoot m hm]
        ring
      · simp [TwoBoxLeftBoxMotion.leftField]
      · simp [TwoBoxLeftBoxMotion.leftField]
    rw [he]
    exact hasDerivAt_const s _
  · rfl

private theorem leftBoundary_antitone (m : ℕ) (hm : 2 ≤ m) (b y z : ℝ)
    (hb : stationaryRoot m < b) :
    Antitone (fun t => TwoBoxLeftBoxMotion.leftMotion m t ![b,y,z] 0) := by
  have hd (t : ℝ) := hasDerivAt_pi.mp (leftMotion_hasDerivAt m ![b,y,z] t) (0 : Fin 3)
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv,leftField_x_eq]
  have hroot := leftMotion_axial_strictMono m t y z hb
  dsimp only at hroot
  rw [leftMotion_stationaryRoot m hm] at hroot
  change stationaryRoot m < TwoBoxLeftBoxMotion.leftMotion m t ![b,y,z] 0 at hroot
  have hnum : -4 + TwoBoxLeftBoxMotion.leftRate m *
      TwoBoxLeftBoxMotion.leftMotion m t ![b,y,z] 0 < 0 := by
    have h := mul_lt_mul_of_neg_left hroot (leftRate_neg m hm)
    rw [leftRate_mul_stationaryRoot m hm] at h
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg (leftSpatialCutoff_nonneg m _)
      Real.smoothTransition.monotone.deriv_nonneg) (TwoBoxLeftBoxMotion.leftScale_pos m t).le) hnum.le

private theorem leftMotion_x_le_boundary (m : ℕ) (hm : 2 ≤ m) (b : ℝ)
    (hb : stationaryRoot m < b) {p : R3} (hp : p 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    TwoBoxLeftBoxMotion.leftMotion m t p 0 ≤ b := by
  have haxis := (leftMotion_axial_strictMono m t (p 1) (p 2)).monotone hp
  have hvec : ![p 0,p 1,p 2] = p := by ext i; fin_cases i <;> rfl
  rw [hvec] at haxis
  have htime := leftBoundary_antitone m hm b (p 1) (p 2) hb ht
  simp only [TwoBoxLeftBoxMotion.leftMotion_zero,Matrix.cons_val_zero] at htime
  exact haxis.trans htime

theorem leftMotion_preserves_nonpositive (m : ℕ) (hm : 2 ≤ m) {p : R3}
    (hp : p 0 ≤ 0) {t : ℝ} (ht : 0 ≤ t) : TwoBoxLeftBoxMotion.leftMotion m t p 0 ≤ 0 :=
  leftMotion_x_le_boundary m hm 0 (by linarith [stationaryRoot_lt_neg_four m hm]) hp ht

theorem leftMotion_preserves_le_neg_eleven_quarters (m : ℕ) (hm : 2 ≤ m) {p : R3}
    (hp : p 0 ≤ -11/4) {t : ℝ} (ht : 0 ≤ t) : TwoBoxLeftBoxMotion.leftMotion m t p 0 ≤ -11/4 :=
  leftMotion_x_le_boundary m hm (-11/4) (by linarith [stationaryRoot_lt_neg_four m hm]) hp ht

theorem translationCutoff_le_one (m : ℕ) (p : R3) : translationCutoff m p ≤ 1 := by
  have hx := (TwoBoxLeftBoxMotion.intervalCutoff_bounds (7/4)
    (TwoBoxRightBoxMotion.oldCenterX m+5/4) (p 0))
  have hy := (TwoBoxLeftBoxMotion.intervalCutoff_bounds (-13/4) (5/4) (p 1))
  have hz := (TwoBoxLeftBoxMotion.intervalCutoff_bounds (-5/4) (5/4) (p 2))
  have hxy : TwoBoxLeftBoxMotion.intervalCutoff (7/4)
      (TwoBoxRightBoxMotion.oldCenterX m+5/4) (p 0) *
      TwoBoxLeftBoxMotion.intervalCutoff (-13/4) (5/4) (p 1) ≤ 1 := by
    simpa using mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [translationCutoff,mul_one] using mul_le_mul hxy hz.2 hz.1 (by norm_num : (0 : ℝ) ≤ 1)

theorem translationMotion_hasDerivAt (m : ℕ) (p : R3) (t : ℝ) :
    HasDerivAt (fun s => TwoBoxRightBoxMotion.translationMotion m s p)
      (TwoBoxRightBoxMotion.translationField m (t,TwoBoxRightBoxMotion.translationMotion m t p)) t := by
  simpa only [TwoBoxRightBoxMotion.translationMotion, ParametricLocalMotion.flowDiffeomorph_apply] using
    normedTimeDependentFlow_hasDerivAt (TwoBoxRightBoxMotion.translationField m)
      (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) p t

theorem translationMotion_y_monotone (m : ℕ) (p : R3) :
    Monotone (fun t => TwoBoxRightBoxMotion.translationMotion m t p 1) := by
  have hd (t : ℝ) := hasDerivAt_pi.mp (translationMotion_hasDerivAt m p t) (1 : Fin 3)
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv,translationField_eq_cutoff]
  change (translationCutoff m _ * deriv Real.smoothTransition t) * 2 ≥ 0
  have hχ := translationCutoff_nonneg m (TwoBoxRightBoxMotion.translationMotion m t p)
  have hτ : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  positivity

theorem translationMotion_y_sub_transition_antitone (m : ℕ) (p : R3) :
    Antitone (fun t => TwoBoxRightBoxMotion.translationMotion m t p 1 - 2*Real.smoothTransition t) := by
  have hd (t : ℝ) := (hasDerivAt_pi.mp (translationMotion_hasDerivAt m p t) (1 : Fin 3)).sub
    ((((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
      (by simp) t).hasDerivAt).const_mul 2)
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv,translationField_eq_cutoff]
  change (translationCutoff m _ * deriv Real.smoothTransition t) * 2 - 2*deriv Real.smoothTransition t ≤ 0
  have hτ : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  nlinarith [mul_le_mul_of_nonneg_right (translationCutoff_le_one m
    (TwoBoxRightBoxMotion.translationMotion m t p)) hτ]

theorem translationMotion_y_bounds (m : ℕ) (p : R3) {t : ℝ} (ht : 0 ≤ t) :
    p 1 ≤ TwoBoxRightBoxMotion.translationMotion m t p 1 ∧
      TwoBoxRightBoxMotion.translationMotion m t p 1 ≤ p 1 + 2*Real.smoothTransition t := by
  have hlo := translationMotion_y_monotone m p ht
  have hhi := translationMotion_y_sub_transition_antitone m p ht
  simp only [TwoBoxRightBoxMotion.translationMotion_zero,Real.smoothTransition.zero,mul_zero,sub_zero] at hlo hhi
  exact ⟨hlo,by linarith⟩

/-- Actual all-time plateau implies the final coordinate by its true ODE.
This private helper is used only after the concrete trajectory bounds are proved. -/
private theorem translation_final_x_from_track (m : ℕ) (p : R3)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1,
      TwoBoxRightBoxMotion.translationMotion m t p ∈ TwoBoxRightBoxMotion.translationTrack m) :
    TwoBoxRightBoxMotion.translationMotion m 1 p 0 = p 0 + TwoBoxRightBoxMotion.translationShift m 0 := by
  have hd (t : ℝ) : HasDerivAt
      (fun s => TwoBoxRightBoxMotion.translationMotion m s p 0 -
        (p 0 + Real.smoothTransition s*TwoBoxRightBoxMotion.translationShift m 0)) 0 t := by
    have hf := hasDerivAt_pi.mp (translationMotion_hasDerivAt m p t) (0 : Fin 3)
    have hτ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) t).hasDerivAt
    have hg := (hτ.mul_const (TwoBoxRightBoxMotion.translationShift m 0)).const_add (p 0)
    have he : TwoBoxRightBoxMotion.translationField m (t,TwoBoxRightBoxMotion.translationMotion m t p) 0 =
        deriv Real.smoothTransition t * TwoBoxRightBoxMotion.translationShift m 0 := by
      rw [translationField_eq_cutoff]
      by_cases h0 : t ≤ 0
      · rw [TwoBoxNumeratorCaps.transition_deriv_zero_of_nonpos h0]
        simp
      · by_cases h1 : 1 ≤ t
        · rw [TwoBoxNumeratorCaps.transition_deriv_zero_of_one_le h1]
          simp
        · rw [translationCutoff_one_of_track m (htrack t ⟨(not_le.mp h0).le,(not_le.mp h1).le⟩)]
          simp
    convert! hf.sub hg using 1
    rw [he]
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [TwoBoxRightBoxMotion.translationMotion_zero,Real.smoothTransition.one,
    Real.smoothTransition.zero,one_mul,zero_mul,add_zero,sub_self] at he
  linarith

theorem translationMotion_final_x_le_two (m : ℕ) {p : R3}
    (hx : p 0 ≤ TwoBoxRightBoxMotion.oldCenterX m-1)
    (hy : p 1 ∈ Icc (-3 : ℝ) (-1)) (hz : p 2=0) :
    TwoBoxRightBoxMotion.translationMotion m 1 p 0 ≤ 2 := by
  by_contra h
  have hfinal : 2 < TwoBoxRightBoxMotion.translationMotion m 1 p 0 := not_le.mp h
  have htrack : ∀ t ∈ Icc (0 : ℝ) 1,
      TwoBoxRightBoxMotion.translationMotion m t p ∈ TwoBoxRightBoxMotion.translationTrack m := by
    intro t ht
    have hlo := translationMotion_x_antitone m p ht.2
    have hhi := translationMotion_x_antitone m p ht.1
    dsimp only at hlo hhi
    simp only [TwoBoxRightBoxMotion.translationMotion_zero] at hhi
    have hY := translationMotion_y_bounds m p ht.1
    have hZ : TwoBoxRightBoxMotion.translationMotion m t p 2=0 :=
      (TwoBoxRightBoxMotion.translationMotion_z m t p).trans hz
    constructor
    · intro i
      fin_cases i
      · change 7/4 ≤ TwoBoxRightBoxMotion.translationMotion m t p 0
        linarith
      · change -13/4 ≤ TwoBoxRightBoxMotion.translationMotion m t p 1
        linarith [hy.1]
      · change -5/4 ≤ TwoBoxRightBoxMotion.translationMotion m t p 2
        linarith
    · intro i
      fin_cases i
      · change TwoBoxRightBoxMotion.translationMotion m t p 0 ≤ TwoBoxRightBoxMotion.oldCenterX m+5/4
        linarith
      · change TwoBoxRightBoxMotion.translationMotion m t p 1 ≤ 5/4
        linarith [hy.2,Real.smoothTransition.le_one t]
      · change TwoBoxRightBoxMotion.translationMotion m t p 2 ≤ 5/4
        linarith
  have he := translation_final_x_from_track m p htrack
  change TwoBoxRightBoxMotion.translationMotion m 1 p 0=p 0+(3-TwoBoxRightBoxMotion.oldCenterX m) at he
  linarith

/-- Uniform actual lower-run input bounds for the mixed V/bottom IVT. -/
theorem translation_lower_run_x_bounds (m : ℕ) (hm : 2 ≤ m) {x : ℝ}
    (hx : x ∈ Icc (2 : ℝ) (width m+2)) :
    3/2 < TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 0 ∧
      TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 0 < 7/4 := by
  refine ⟨translationMotion_x_gt_barrier m (by change 3/2<x;linarith [hx.1]) 1,?_⟩
  by_contra h
  have hfinal : 7/4 ≤ TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 0 := not_lt.mp h
  have htrack : ∀ t ∈ Icc (0 : ℝ) 1,
      TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] ∈ TwoBoxRightBoxMotion.translationTrack m := by
    intro t ht
    have hlo := translationMotion_x_antitone m (![x,-3,0] : R3) ht.2
    have hhi := translationMotion_x_antitone m (![x,-3,0] : R3) ht.1
    dsimp only at hlo hhi
    simp only [TwoBoxRightBoxMotion.translationMotion_zero,Matrix.cons_val_zero] at hhi
    have hY := translationMotion_y_bounds m (![x,-3,0] : R3) ht.1
    change -3 ≤ TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 1 ∧
      TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 1 ≤ -3+2*Real.smoothTransition t at hY
    have hZ : TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 2=0 :=
      TwoBoxRightBoxMotion.translationMotion_z m t ![x,-3,0]
    have hw := width_ge_six m hm
    constructor
    · intro i
      fin_cases i
      · change 7/4 ≤ TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 0
        linarith
      · change -13/4 ≤ TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 1
        linarith
      · change -5/4 ≤ TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 2
        linarith
    · intro i
      fin_cases i
      · change TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 0 ≤ TwoBoxRightBoxMotion.oldCenterX m+5/4
        dsimp [TwoBoxRightBoxMotion.oldCenterX]
        linarith [hx.2]
      · change TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 1 ≤ 5/4
        linarith [Real.smoothTransition.le_one t]
      · change TwoBoxRightBoxMotion.translationMotion m t ![x,-3,0] 2 ≤ 5/4
        linarith
  have he := translation_final_x_from_track m (![x,-3,0] : R3) htrack
  change TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 0=x+(3-TwoBoxRightBoxMotion.oldCenterX m) at he
  dsimp [TwoBoxRightBoxMotion.oldCenterX] at he
  linarith [hx.2,width_ge_six m hm]

theorem translation_lower_run_y_lt (m : ℕ) (hm : 2 ≤ m) {x : ℝ}
    (hx : x ∈ Icc (2 : ℝ) (width m+2)) :
    TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 1 < -5/3 := by
  have hX := (translation_lower_run_x_bounds m hm hx).1
  have hc := translationMotion_character m 1 (![x,-3,0] : R3)
  dsimp [translationCharacter,TwoBoxRightBoxMotion.translationShift,TwoBoxRightBoxMotion.oldCenterX] at hc
  by_contra h
  have hY := not_lt.mp h
  have hD : 0 ≤ 3*width m/2+1 := by linarith [width_ge_six m hm]
  have hp := mul_le_mul_of_nonneg_left hY hD
  nlinarith [hx.2]

theorem coordinates_eq (p : R3) : ![p 0,p 1,p 2]=p := by
  ext i
  fin_cases i <;> rfl

theorem twoBoxMotion_one_apply (m : ℕ) (p : R3) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p = TwoBoxRightBoxMotion.rotationMotion 1
      (TwoBoxRightBoxMotion.translationMotion m 1 (TwoBoxRightBoxMotion.shrinkMotion m 1
        (TwoBoxLeftBoxMotion.leftMotion m 1 p))) := by
  simp only [TwoBoxRightBoxMotion.twoBoxMotion_apply,TwoBoxRightBoxMotion.stageClock_one]

theorem rotationAngle_one_bounds {p : R3} (hz : p 2=0) :
    TwoBoxRightBoxMotion.rotationAngle 1 p ∈ Icc (0 : ℝ) (Real.pi/2) := by
  have hψ : 0 ≤ TwoBoxRightBoxMotion.radialCutoff (TwoBoxRightBoxMotion.rotationRadiusSq p) ∧
      TwoBoxRightBoxMotion.radialCutoff (TwoBoxRightBoxMotion.rotationRadiusSq p) ≤ 1 := by
    dsimp [TwoBoxRightBoxMotion.radialCutoff]
    constructor <;> linarith [Real.smoothTransition.le_one
      ((TwoBoxRightBoxMotion.rotationRadiusSq p-13/4)/(3/4)),
      Real.smoothTransition.nonneg ((TwoBoxRightBoxMotion.rotationRadiusSq p-13/4)/(3/4))]
  rw [TwoBoxRightBoxMotion.rotationAngle,Real.smoothTransition.one,hz,
    TwoBoxLeftBoxMotion.heightCutoff_eq_one (by norm_num : (0 : ℝ) ∈ Icc (-5/4) (5/4))]
  simp only [mul_one]
  exact ⟨mul_nonneg (by positivity) hψ.1,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hψ.2 (by positivity : (0 : ℝ) ≤ Real.pi/2)⟩

private theorem sine_cosine_sum_ge_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2)) :
    1 ≤ Real.sin θ+Real.cos θ := by
  have hs := Real.sin_nonneg_of_mem_Icc (show θ ∈ Icc (0 : ℝ) Real.pi from
    ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  by_contra h
  have hsum := not_le.mp h
  have hp : 0 < (1-(Real.sin θ+Real.cos θ))*(1+(Real.sin θ+Real.cos θ)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [Real.sin_sq_add_cos_sq θ,mul_nonneg hs hc]

theorem rotationMotion_fixed_radius (t : ℝ) {p : R3}
    (hp : 4 ≤ TwoBoxRightBoxMotion.rotationRadiusSq p) :
    TwoBoxRightBoxMotion.rotationMotion t p=p := by
  have ha : TwoBoxRightBoxMotion.rotationAngle t p=0 := by
    rw [TwoBoxRightBoxMotion.rotationAngle,TwoBoxRightBoxMotion.radialCutoff_zero hp]
    ring
  rw [TwoBoxRightBoxMotion.rotationMotion_coordinates,ha]
  ext i
  fin_cases i <;> simp

theorem rotation_radius_ge_four_of_nonpositive {p : R3} (hp : p 0 ≤ 0) :
    4 ≤ TwoBoxRightBoxMotion.rotationRadiusSq p := by
  dsimp [TwoBoxRightBoxMotion.rotationRadiusSq]
  nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]

theorem rotation_ground_y_le_neg_one {p : R3} (hx : p 0 ≤ 2) (hy : p 1 ≤ -1) (hz : p 2=0) :
    TwoBoxRightBoxMotion.rotationMotion 1 p 1 ≤ -1 := by
  let θ := TwoBoxRightBoxMotion.rotationAngle 1 p
  have hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2) := rotationAngle_one_bounds hz
  have hs := Real.sin_nonneg_of_mem_Icc (show θ ∈ Icc (0 : ℝ) Real.pi from
    ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  have hX := mul_le_mul_of_nonneg_left (show p 0-3 ≤ -1 by linarith) hs
  have hY := mul_le_mul_of_nonneg_left hy hc
  rw [TwoBoxRightBoxMotion.rotationMotion_coordinates]
  change Real.sin θ*(p 0-3)+Real.cos θ*p 1 ≤ -1
  nlinarith [sine_cosine_sum_ge_one hθ]

theorem rotation_ground_x_ge_four {p : R3} (hx : 4 ≤ p 0) (hy : p 1 ≤ -1) (hz : p 2=0) :
    4 ≤ TwoBoxRightBoxMotion.rotationMotion 1 p 0 := by
  let θ := TwoBoxRightBoxMotion.rotationAngle 1 p
  have hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2) := rotationAngle_one_bounds hz
  have hs := Real.sin_nonneg_of_mem_Icc (show θ ∈ Icc (0 : ℝ) Real.pi from
    ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  have hX := mul_le_mul_of_nonneg_left (show 1 ≤ p 0-3 by linarith) hc
  have hY := mul_le_mul_of_nonneg_left (show 1 ≤ -p 1 by linarith) hs
  rw [TwoBoxRightBoxMotion.rotationMotion_coordinates]
  change 4 ≤ 3+Real.cos θ*(p 0-3)-Real.sin θ*p 1
  nlinarith [sine_cosine_sum_ge_one hθ]

theorem rotation_ground_x_le_four {p : R3} (hx : p 0 ≤ 2) (hy : -1 ≤ p 1) (hz : p 2=0) :
    TwoBoxRightBoxMotion.rotationMotion 1 p 0 ≤ 4 := by
  let θ := TwoBoxRightBoxMotion.rotationAngle 1 p
  have hθ : θ ∈ Icc (0 : ℝ) (Real.pi/2) := rotationAngle_one_bounds hz
  have hs := Real.sin_nonneg_of_mem_Icc (show θ ∈ Icc (0 : ℝ) Real.pi from
    ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  have hX := mul_le_mul_of_nonneg_left (show p 0-3 ≤ -1 by linarith) hc
  have hY := mul_le_mul_of_nonneg_left hy hs
  rw [TwoBoxRightBoxMotion.rotationMotion_coordinates]
  change 3+Real.cos θ*(p 0-3)-Real.sin θ*p 1 ≤ 4
  nlinarith [Real.sin_le_one θ]

/-- Raw coordinate quadratic radius, not the Pi norm on R3. -/
theorem rotation_ground_lower_bounds {p : R3} (hx : -2 ≤ p 0) (hy : -1 ≤ p 1) :
    -2 ≤ TwoBoxRightBoxMotion.rotationMotion 1 p 0 ∧
      -2 ≤ TwoBoxRightBoxMotion.rotationMotion 1 p 1 := by
  by_cases hr : 4 ≤ TwoBoxRightBoxMotion.rotationRadiusSq p
  · rw [rotationMotion_fixed_radius 1 hr]
    exact ⟨hx,by linarith⟩
  · have hrad := TwoBoxRightBoxMotion.rotationMotion_radius 1 p
    have hsmall : (TwoBoxRightBoxMotion.rotationMotion 1 p 0-3)^2+
        (TwoBoxRightBoxMotion.rotationMotion 1 p 1)^2 < 4 := by
      change TwoBoxRightBoxMotion.rotationRadiusSq (TwoBoxRightBoxMotion.rotationMotion 1 p) < 4
      rw [hrad]
      exact not_le.mp hr
    constructor
    · by_contra h
      have hX := not_le.mp h
      nlinarith [sq_nonneg (TwoBoxRightBoxMotion.rotationMotion 1 p 0),
        sq_nonneg (TwoBoxRightBoxMotion.rotationMotion 1 p 1)]
    · by_contra h
      have hY := not_le.mp h
      nlinarith [sq_nonneg (TwoBoxRightBoxMotion.rotationMotion 1 p 1+2),
        sq_nonneg (TwoBoxRightBoxMotion.rotationMotion 1 p 0-3)]

theorem twoBoxMotion_one_eq_left_of_nonpositive (m : ℕ) (hm : 2 ≤ m) {p : R3} (hp : p 0 ≤ 0) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p=TwoBoxLeftBoxMotion.leftMotion m 1 p := by
  have hx := leftMotion_preserves_nonpositive m hm hp (by norm_num : (0 : ℝ) ≤ 1)
  rw [twoBoxMotion_one_apply,TwoBoxRightBoxMotion.shrinkMotion_protectedK m hx,
    TwoBoxRightBoxMotion.translationMotion_protectedK m hx,
    rotationMotion_fixed_radius 1 (rotation_radius_ge_four_of_nonpositive hx)]

theorem twoBoxMotion_one_preserves_le_neg_eleven_quarters (m : ℕ) (hm : 2 ≤ m) {p : R3}
    (hp : p 0 ≤ -11/4) : TwoBoxRightBoxMotion.twoBoxMotion m 1 p 0 ≤ -11/4 := by
  rw [twoBoxMotion_one_eq_left_of_nonpositive m hm (by linarith : p 0 ≤ 0)]
  exact leftMotion_preserves_le_neg_eleven_quarters m hm hp (by norm_num)

private theorem point_eq_of_y_z (p : R3) (y z : ℝ) (hy : p 1=y) (hz : p 2=z) :
    p=![p 0,y,z] := by
  calc p=![p 0,p 1,p 2] := (coordinates_eq p).symm
       _=![p 0,y,z] := by rw [hy,hz]

private theorem left_width_endpoint (m : ℕ) (y : ℝ) (hy : y∈Icc (-5/4 : ℝ) (5/4)) :
    TwoBoxLeftBoxMotion.leftMotion m 1 ![width m,y,0]=![-2,y,0] := by
  have hp : (![width m,y,0] : R3)∈TwoBoxLeftBoxMotion.leftFatBox m := by
    change width m∈Icc (-1/4 : ℝ) (width m+1/4) ∧ y∈Icc (-5/4 : ℝ) (5/4) ∧
      (0 : ℝ)∈Icc (-5/4 : ℝ) (5/4)
    exact ⟨⟨by linarith [width_ge_two m],by linarith⟩,hy,by norm_num⟩
  rw [TwoBoxLeftBoxMotion.leftMotion_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
  ext i
  fin_cases i
  · change -4+2*width m/width m = -2
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · rfl
  · rfl

private theorem left_zero_endpoint (m : ℕ) (y : ℝ) (hy : y∈Icc (-5/4 : ℝ) (5/4)) :
    TwoBoxLeftBoxMotion.leftMotion m 1 ![0,y,0]=![-4,y,0] := by
  have hp : (![0,y,0] : R3)∈TwoBoxLeftBoxMotion.leftFatBox m := by
    change (0 : ℝ)∈Icc (-1/4 : ℝ) (width m+1/4) ∧ y∈Icc (-5/4 : ℝ) (5/4) ∧
      (0 : ℝ)∈Icc (-5/4 : ℝ) (5/4)
    exact ⟨⟨by norm_num,by linarith [width_ge_two m]⟩,hy,by norm_num⟩
  rw [TwoBoxLeftBoxMotion.leftMotion_fatBox_final m hp,TwoBoxFamilyCoordinates.leftAffine_apply]
  simp

private theorem shrink_left_endpoint (m : ℕ) (y : ℝ) (hy : y∈Icc (-13/4 : ℝ) (-3/4)) :
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![width m+4,y,0]=
      ![TwoBoxRightBoxMotion.oldCenterX m-1,y,0] := by
  have hp : (![width m+4,y,0] : R3)∈TwoBoxRightBoxMotion.shrinkBox m := by
    rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
    change width m+4∈Icc (width m+15/4) (2*width m+17/4) ∧ y∈Icc (-13/4 : ℝ) (-3/4) ∧
      (0 : ℝ)∈Icc (-5/4 : ℝ) (5/4)
    exact ⟨⟨by linarith,by linarith [width_ge_two m]⟩,hy,by norm_num⟩
  rw [TwoBoxRightBoxMotion.shrinkMotion_fatBox m hp,TwoBoxRightBoxMotion.shrinkTrajectory]
  ext i
  fin_cases i
  · change TwoBoxRightBoxMotion.oldCenterX m+TwoBoxLeftBoxMotion.leftScale m 1*
      (width m+4-TwoBoxRightBoxMotion.oldCenterX m)=TwoBoxRightBoxMotion.oldCenterX m-1
    rw [TwoBoxLeftBoxMotion.leftScale_one]
    dsimp [TwoBoxRightBoxMotion.oldCenterX]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · rfl
  · rfl

private theorem shrink_right_endpoint (m : ℕ) (y : ℝ) (hy : y∈Icc (-13/4 : ℝ) (-3/4)) :
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![2*width m+4,y,0]=
      ![TwoBoxRightBoxMotion.oldCenterX m+1,y,0] := by
  have hp : (![2*width m+4,y,0] : R3)∈TwoBoxRightBoxMotion.shrinkBox m := by
    rw [TwoBoxRightBoxMotion.shrinkBox_eq_rightFatBox]
    change 2*width m+4∈Icc (width m+15/4) (2*width m+17/4) ∧ y∈Icc (-13/4 : ℝ) (-3/4) ∧
      (0 : ℝ)∈Icc (-5/4 : ℝ) (5/4)
    exact ⟨⟨by linarith [width_ge_two m],by linarith⟩,hy,by norm_num⟩
  rw [TwoBoxRightBoxMotion.shrinkMotion_fatBox m hp,TwoBoxRightBoxMotion.shrinkTrajectory]
  ext i
  fin_cases i
  · change TwoBoxRightBoxMotion.oldCenterX m+TwoBoxLeftBoxMotion.leftScale m 1*
      (2*width m+4-TwoBoxRightBoxMotion.oldCenterX m)=TwoBoxRightBoxMotion.oldCenterX m+1
    rw [TwoBoxLeftBoxMotion.leftScale_one]
    dsimp [TwoBoxRightBoxMotion.oldCenterX]
    field_simp [TwoBoxFamilyCoordinates.width_nonzero m]
    ring
  · rfl
  · rfl

theorem motion_V_run_rectangle (m : ℕ) {x : ℝ} (hx : x∈Icc (width m) (width m+4)) :
    -2 ≤ TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-1,0] 0 ∧
      TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-1,0] 0 ≤ 4 ∧
    -2 ≤ TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-1,0] 1 ∧
      TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-1,0] 1 ≤ -1 := by
  let l := TwoBoxLeftBoxMotion.leftMotion m 1 ![x,-1,0]
  let a := TwoBoxRightBoxMotion.shrinkMotion m 1 l
  let q := TwoBoxRightBoxMotion.translationMotion m 1 a
  have hlY : l 1 = -1 := TwoBoxLeftBoxMotion.leftMotion_y m 1 ![x,-1,0]
  have hlZ : l 2 = 0 := TwoBoxLeftBoxMotion.leftMotion_z m 1 ![x,-1,0]
  have hlEq := point_eq_of_y_z l (-1) 0 hlY hlZ
  have hlLo := (leftMotion_axial_strictMono m 1 (-1) 0).monotone hx.1
  change TwoBoxLeftBoxMotion.leftMotion m 1 ![width m,-1,0] 0 ≤
    TwoBoxLeftBoxMotion.leftMotion m 1 ![x,-1,0] 0 at hlLo
  rw [left_width_endpoint m (-1) (by norm_num)] at hlLo
  change -2 ≤ l 0 at hlLo
  have hlHi := (leftMotion_axial_strictMono m 1 (-1) 0).monotone hx.2
  change TwoBoxLeftBoxMotion.leftMotion m 1 ![x,-1,0] 0 ≤
    TwoBoxLeftBoxMotion.leftMotion m 1 ![width m+4,-1,0] 0 at hlHi
  rw [TwoBoxLeftBoxMotion.leftMotion_fixed_right m (p := ![width m+4,-1,0])
    (by change width m+1/2≤width m+4;linarith) 1] at hlHi
  change l 0 ≤ width m+4 at hlHi
  have haLo := (shrinkMotion_axial_strictMono m 1 (-1) 0).monotone hlLo
  have haHi := (shrinkMotion_axial_strictMono m 1 (-1) 0).monotone hlHi
  change TwoBoxRightBoxMotion.shrinkMotion m 1 ![-2,-1,0] 0 ≤
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![l 0,-1,0] 0 at haLo
  change TwoBoxRightBoxMotion.shrinkMotion m 1 ![l 0,-1,0] 0 ≤
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![width m+4,-1,0] 0 at haHi
  rw [← hlEq,TwoBoxRightBoxMotion.shrinkMotion_protectedK m (p := ![-2,-1,0]) (by norm_num) 1] at haLo
  change -2 ≤ a 0 at haLo
  rw [← hlEq,shrink_left_endpoint m (-1) (by norm_num)] at haHi
  change a 0 ≤ TwoBoxRightBoxMotion.oldCenterX m-1 at haHi
  have haY : a 1 = -1 := (shrinkMotion_y m 1 l).trans hlY
  have haZ : a 2 = 0 := (TwoBoxRightBoxMotion.shrinkMotion_z m 1 l).trans hlZ
  have hqY := translationMotion_y_bounds m a (by norm_num : (0 : ℝ) ≤ 1)
  rw [haY,Real.smoothTransition.one] at hqY
  norm_num at hqY
  change -1 ≤ q 1 ∧ q 1 ≤ 1 at hqY
  have hqZ : q 2=0 := (TwoBoxRightBoxMotion.translationMotion_z m 1 a).trans haZ
  have hqHi : q 0 ≤ 2 := translationMotion_final_x_le_two m haHi (by rw [haY];norm_num) haZ
  have hqLo : -2 ≤ q 0 := by
    by_cases ha : a 0 ≤ 3/2
    · dsimp [q]
      rw [translationMotion_fixed_left m ha]
      exact haLo
    · have h := translationMotion_x_gt_barrier m (not_le.mp ha) 1
      change 3/2<q 0 at h
      linarith
  have hR := rotation_ground_lower_bounds hqLo hqY.1
  have hRX := rotation_ground_x_le_four hqHi hqY.1 hqZ
  have hRY : TwoBoxRightBoxMotion.rotationMotion 1 q 1 ≤ -1 := by
    by_cases hhalf : 3/2 ≤ q 0
    · have hr : TwoBoxRightBoxMotion.rotationRadiusSq q ≤ 13/4 := by
        dsimp [TwoBoxRightBoxMotion.rotationRadiusSq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr hqHi),
          mul_nonneg (sub_nonneg.mpr hqY.2) (show 0≤q 1+1 by linarith [hqY.1])]
      rw [rotationMotion_final_of_plateau hqZ hr]
      change q 0-3 ≤ -1
      linarith
    · have ha : a 0 ≤ 3/2 := by
        by_contra h
        have hbar := translationMotion_x_gt_barrier m (not_le.mp h) 1
        change 3/2<q 0 at hbar
        linarith
      have hqEq : q=a := translationMotion_fixed_left m ha 1
      have hY : q 1≤-1 := by rw [hqEq,haY]
      exact rotation_ground_y_le_neg_one hqHi hY hqZ
  rw [twoBoxMotion_one_apply]
  change -2 ≤ TwoBoxRightBoxMotion.rotationMotion 1 q 0 ∧
      TwoBoxRightBoxMotion.rotationMotion 1 q 0 ≤ 4 ∧
    -2 ≤ TwoBoxRightBoxMotion.rotationMotion 1 q 1 ∧ TwoBoxRightBoxMotion.rotationMotion 1 q 1 ≤ -1
  exact ⟨hR.1,hRX,hR.2,hRY⟩

theorem gamma0_V_rectangle (m : ℕ) {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) :
    -2 ≤ gamma0 m 1 s 0 ∧ gamma0 m 1 s 0 ≤ 4 ∧
    -2 ≤ gamma0 m 1 s 1 ∧ gamma0 m 1 s 1 ≤ -1 := by
  rw [gamma0_eq_motion_baseline m 1 hs,old_V_baseline m hs]
  exact motion_V_run_rectangle m ⟨by linarith [hs.2],by linarith [hs.1]⟩

private theorem leftMotion_fixed_y_outside (m : ℕ) {p : R3}
    (hy : p 1 ≤ -3/2 ∨ 3/2 ≤ p 1) (t : ℝ) : TwoBoxLeftBoxMotion.leftMotion m t p=p := by
  have hc : TwoBoxLeftBoxMotion.leftSpatialCutoff m p=0 := by
    have hY : TwoBoxLeftBoxMotion.intervalCutoff (-5/4) (5/4) (p 1)=0 := by
      rcases hy with hy | hy
      · exact TwoBoxLeftBoxMotion.intervalCutoff_zero_left (by linarith)
      · exact TwoBoxLeftBoxMotion.intervalCutoff_zero_right (by linarith)
    simp only [TwoBoxLeftBoxMotion.leftSpatialCutoff,hY,mul_zero,zero_mul]
  apply normedTimeDependentFlow_eq_solution (TwoBoxLeftBoxMotion.leftField m)
    (TwoBoxLeftBoxMotion.leftField_smooth m) (TwoBoxLeftBoxMotion.leftField_compact m) (γ:=fun _=>p)
  · intro s
    rw [TwoBoxLeftBoxMotion.leftField_zero_of_cutoff m hc]
    exact hasDerivAt_const s p
  · rfl

private theorem shrinkMotion_fixed_right (m : ℕ) {p : R3}
    (hx : 2*width m+9/2 < p 0) (t : ℝ) : TwoBoxRightBoxMotion.shrinkMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.shrinkField m)
    (TwoBoxRightBoxMotion.shrinkField_smooth m) (TwoBoxRightBoxMotion.shrinkField_compact m) (γ:=fun _=>p)
  · intro s
    have hz : TwoBoxRightBoxMotion.shrinkField m (s,p)=0 := by
      by_contra h
      exact (not_le.mpr hx) (TwoBoxRightBoxMotion.shrinkField_support_bounds m h).2.1.2
    rw [hz]
    exact hasDerivAt_const s p
  · rfl

private theorem shrinkMotion_fixed_above (m : ℕ) {p : R3}
    (hy : -1/2 < p 1) (t : ℝ) : TwoBoxRightBoxMotion.shrinkMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.shrinkField m)
    (TwoBoxRightBoxMotion.shrinkField_smooth m) (TwoBoxRightBoxMotion.shrinkField_compact m) (γ:=fun _=>p)
  · intro s
    have hz : TwoBoxRightBoxMotion.shrinkField m (s,p)=0 := by
      by_contra h
      exact (not_le.mpr hy) (TwoBoxRightBoxMotion.shrinkField_support_bounds m h).2.2.1.2
    rw [hz]
    exact hasDerivAt_const s p
  · rfl

private theorem translationMotion_fixed_right (m : ℕ) {p : R3}
    (hx : TwoBoxRightBoxMotion.oldCenterX m+3/2 < p 0) (t : ℝ) :
    TwoBoxRightBoxMotion.translationMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.translationField m)
    (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) (γ:=fun _=>p)
  · intro s
    have hz : TwoBoxRightBoxMotion.translationField m (s,p)=0 := by
      by_contra h
      exact (not_le.mpr hx) (TwoBoxRightBoxMotion.translationField_support_bounds m h).2.1.2
    rw [hz]
    exact hasDerivAt_const s p
  · rfl

private theorem translationMotion_fixed_above (m : ℕ) {p : R3}
    (hy : 3/2 < p 1) (t : ℝ) : TwoBoxRightBoxMotion.translationMotion m t p=p := by
  apply normedTimeDependentFlow_eq_solution (TwoBoxRightBoxMotion.translationField m)
    (TwoBoxRightBoxMotion.translationField_smooth m) (TwoBoxRightBoxMotion.translationField_compact m) (γ:=fun _=>p)
  · intro s
    have hz : TwoBoxRightBoxMotion.translationField m (s,p)=0 := by
      by_contra h
      exact (not_le.mpr hy) (TwoBoxRightBoxMotion.translationField_support_bounds m h).2.2.1.2
    rw [hz]
    exact hasDerivAt_const s p
  · rfl

theorem twoBoxMotion_one_fixed_far_right (m : ℕ) {p : R3} (hx : 2*width m+27/4 ≤ p 0) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p=p := by
  have hw := width_ge_two m
  have hL : width m+1/2 ≤ p 0 := by linarith
  have hS : 2*width m+9/2 < p 0 := by linarith
  have hT : TwoBoxRightBoxMotion.oldCenterX m+3/2 < p 0 := by
    dsimp [TwoBoxRightBoxMotion.oldCenterX]
    linarith
  have hR : 4 ≤ TwoBoxRightBoxMotion.rotationRadiusSq p := by
    dsimp [TwoBoxRightBoxMotion.rotationRadiusSq]
    have hpX : 5 ≤ p 0 := by linarith
    nlinarith [sq_nonneg (p 0-5),sq_nonneg (p 1)]
  rw [twoBoxMotion_one_apply,TwoBoxLeftBoxMotion.leftMotion_fixed_right m hL,
    shrinkMotion_fixed_right m hS,translationMotion_fixed_right m hT,rotationMotion_fixed_radius 1 hR]

theorem twoBoxMotion_one_fixed_high_y (m : ℕ) {p : R3} (hy : 15/4 ≤ p 1) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 p=p := by
  have hR : 4 ≤ TwoBoxRightBoxMotion.rotationRadiusSq p := by
    dsimp [TwoBoxRightBoxMotion.rotationRadiusSq]
    nlinarith [sq_nonneg (p 1-15/4),sq_nonneg (p 0-3)]
  rw [twoBoxMotion_one_apply,leftMotion_fixed_y_outside m (Or.inr (by linarith)),
    shrinkMotion_fixed_above m (by linarith),translationMotion_fixed_above m (by linarith),
    rotationMotion_fixed_radius 1 hR]

theorem translationMotion_final_x_lower (m : ℕ) (p : R3) :
    p 0+TwoBoxRightBoxMotion.translationShift m 0 ≤ TwoBoxRightBoxMotion.translationMotion m 1 p 0 := by
  have hY := (translationMotion_y_bounds m p (by norm_num : (0 : ℝ) ≤ 1)).2
  rw [Real.smoothTransition.one] at hY
  have hB := (TwoBoxRightBoxMotion.translationShift_x_neg m).le
  have hprod := mul_le_mul_of_nonneg_left hY (neg_nonneg.mpr hB)
  have hc := translationMotion_character m 1 p
  dsimp [translationCharacter] at hc
  nlinarith

theorem motion_lower_run_y_le_neg_one (m : ℕ) {x : ℝ} (hx : x ≤ width m+4) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-3,0] 1 ≤ -1 := by
  let a := TwoBoxRightBoxMotion.shrinkMotion m 1 ![x,-3,0]
  let q := TwoBoxRightBoxMotion.translationMotion m 1 a
  have haX := (shrinkMotion_axial_strictMono m 1 (-3) 0).monotone hx
  change TwoBoxRightBoxMotion.shrinkMotion m 1 ![x,-3,0] 0 ≤
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![width m+4,-3,0] 0 at haX
  rw [shrink_left_endpoint m (-3) (by norm_num)] at haX
  change a 0 ≤ TwoBoxRightBoxMotion.oldCenterX m-1 at haX
  have haY : a 1=-3 := shrinkMotion_y m 1 ![x,-3,0]
  have haZ : a 2=0 := TwoBoxRightBoxMotion.shrinkMotion_z m 1 ![x,-3,0]
  have hqX := translationMotion_final_x_le_two m haX (by rw [haY];norm_num) haZ
  have hqY := (translationMotion_y_bounds m a (by norm_num : (0 : ℝ) ≤ 1)).2
  rw [haY,Real.smoothTransition.one] at hqY
  have hqY' : q 1 ≤ -1 := by change TwoBoxRightBoxMotion.translationMotion m 1 a 1≤-1; linarith
  have hqZ : q 2=0 := (TwoBoxRightBoxMotion.translationMotion_z m 1 a).trans haZ
  rw [twoBoxMotion_one_apply,leftMotion_fixed_y_outside m (p:=![x,-3,0]) (Or.inl (by norm_num))]
  exact rotation_ground_y_le_neg_one hqX hqY' hqZ

theorem motion_outer_lower_run_x_ge_four (m : ℕ) {x : ℝ} (hx : 2*width m+4 ≤ x) :
    4 ≤ TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-3,0] 0 := by
  let a := TwoBoxRightBoxMotion.shrinkMotion m 1 ![x,-3,0]
  let q := TwoBoxRightBoxMotion.translationMotion m 1 a
  have haX := (shrinkMotion_axial_strictMono m 1 (-3) 0).monotone hx
  change TwoBoxRightBoxMotion.shrinkMotion m 1 ![2*width m+4,-3,0] 0 ≤
    TwoBoxRightBoxMotion.shrinkMotion m 1 ![x,-3,0] 0 at haX
  rw [shrink_right_endpoint m (-3) (by norm_num)] at haX
  change TwoBoxRightBoxMotion.oldCenterX m+1 ≤ a 0 at haX
  have hqX := translationMotion_final_x_lower m a
  have hqX' : 4 ≤ q 0 := by
    change 4≤TwoBoxRightBoxMotion.translationMotion m 1 a 0
    change a 0+(3-TwoBoxRightBoxMotion.oldCenterX m)≤TwoBoxRightBoxMotion.translationMotion m 1 a 0 at hqX
    linarith
  have haY : a 1=-3 := shrinkMotion_y m 1 ![x,-3,0]
  have haZ : a 2=0 := TwoBoxRightBoxMotion.shrinkMotion_z m 1 ![x,-3,0]
  have hqY := (translationMotion_y_bounds m a (by norm_num : (0 : ℝ) ≤ 1)).2
  rw [haY,Real.smoothTransition.one] at hqY
  have hqY' : q 1 ≤ -1 := by change TwoBoxRightBoxMotion.translationMotion m 1 a 1≤-1; linarith
  have hqZ : q 2=0 := (TwoBoxRightBoxMotion.translationMotion_z m 1 a).trans haZ
  rw [twoBoxMotion_one_apply,TwoBoxLeftBoxMotion.leftMotion_fixed_right m (p:=![x,-3,0])
    (by change width m+1/2≤x;linarith [width_ge_two m])]
  exact rotation_ground_x_ge_four hqX' hqY' hqZ

theorem motion_final_left_run_x_le_neg_four (m : ℕ) {x : ℝ} (hx : x ≤ 0) :
    TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,1,0] 0 ≤ -4 := by
  have hL := (leftMotion_axial_strictMono m 1 1 0).monotone hx
  change TwoBoxLeftBoxMotion.leftMotion m 1 ![x,1,0] 0 ≤
    TwoBoxLeftBoxMotion.leftMotion m 1 ![0,1,0] 0 at hL
  rw [left_zero_endpoint m 1 (by norm_num)] at hL
  change TwoBoxLeftBoxMotion.leftMotion m 1 ![x,1,0] 0 ≤ -4 at hL
  have hX : TwoBoxLeftBoxMotion.leftMotion m 1 ![x,1,0] 0≤0 := by linarith
  rw [twoBoxMotion_one_apply,TwoBoxRightBoxMotion.shrinkMotion_protectedK m hX,
    TwoBoxRightBoxMotion.translationMotion_protectedK m hX,
    rotationMotion_fixed_radius 1 (rotation_radius_ge_four_of_nonpositive hX)]
  exact hL

private theorem bottom_clock_piece_cover (m : ℕ) {t : ℝ}
    (ht : t∈Icc (4*width m+14) (5*width m+24)) :
    t∈runInterval m 2 ∨ t∈cornerInterval m 2 ∨ t∈runInterval m 3 ∨
      t∈cornerInterval m 3 ∨ t∈runInterval m 4 := by
  have hw := width_ge_two m
  by_cases h2 : t≤cornerStart m 2
  · left
    change cornerEnd m 1≤t ∧ t≤cornerStart m 2
    exact ⟨by dsimp [cornerEnd,cornerTime,radius];linarith [ht.1],h2⟩
  · right
    by_cases e2 : t≤cornerEnd m 2
    · left
      exact ⟨(not_le.mp h2).le,e2⟩
    · right
      by_cases h3 : t≤cornerStart m 3
      · left
        change cornerEnd m 2≤t ∧ t≤cornerStart m 3
        exact ⟨(not_le.mp e2).le,h3⟩
      · right
        by_cases e3 : t≤cornerEnd m 3
        · left
          exact ⟨(not_le.mp h3).le,e3⟩
        · right
          change cornerEnd m 3≤t ∧ t≤cornerStart m 4
          exact ⟨(not_le.mp e3).le,by dsimp [cornerStart,cornerTime,radius];linarith [ht.2]⟩

/-- Exact five-piece CLOSED source cover, including both trim/corner boundaries. -/
theorem baseline_bottom_cases (m : ℕ) {t : ℝ}
    (ht : t∈Icc (4*width m+14) (5*width m+24)) :
    (baseline m t 0≤0 ∧ baseline m t 1≤-3/4) ∨
      (baseline m t 1=-3 ∧ baseline m t 0≤width m+4) := by
  rcases bottom_clock_piece_cover m ht with hr | hc | hr | hc | hr
  · rw [baseline_eq_runAffine m 2 t hr]
    left
    change 4*width m+14-t≤0 ∧ (-1 : ℝ)≤-3/4
    constructor <;> linarith [ht.1]
  · have hmem := DoubleTwistRegions.mem_cornerCube_iff m 2 (cornerCurve m 2 t) |>.mp
      (cornerCurve_mem_cornerCube m 2 t hc)
    have hX := hmem 0
    have hY := hmem 1
    norm_num [cornerPoint,radius] at hX hY
    have he := baseline_eq_corner m 2 t hc
    change baseline m t=cornerCurve m 2 t at he
    rw [he]
    exact Or.inl ⟨by linarith [hX.2],by linarith [hY.2]⟩
  · rw [baseline_eq_runAffine m 3 t hr]
    left
    have hstart := hr.1
    change cornerEnd m 2≤t at hstart
    dsimp [cornerEnd,cornerTime,radius] at hstart
    change (-2 : ℝ)≤0 ∧ 4*width m+15-t≤-3/4
    constructor <;> linarith
  · have hmem := DoubleTwistRegions.mem_cornerCube_iff m 3 (cornerCurve m 3 t) |>.mp
      (cornerCurve_mem_cornerCube m 3 t hc)
    have hX := hmem 0
    have hY := hmem 1
    norm_num [cornerPoint,radius] at hX hY
    have he := baseline_eq_corner m 3 t hc
    change baseline m t=cornerCurve m 3 t at he
    rw [he]
    exact Or.inl ⟨by linarith [hX.2],by linarith [hY.2]⟩
  · rw [baseline_eq_runAffine m 4 t hr]
    right
    change (-3 : ℝ)=-3 ∧ t-4*width m-20≤width m+4
    exact ⟨rfl,by linarith [ht.2]⟩

theorem gamma0_bottom_below (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) :
    gamma0 m 2 s 1≤-3/4 := by
  let t := oldClock m 2 s
  have hc := oldClock_mem_connector m 2 hs
  change 4*width m+14≤t ∧ t≤(4*width m+14)+(width m+10) at hc
  have ht : t∈Icc (4*width m+14) (5*width m+24) := ⟨hc.1,by linarith [hc.2]⟩
  rw [gamma0_eq_motion_baseline m 2 hs]
  change TwoBoxRightBoxMotion.twoBoxMotion m 1 (baseline m t) 1≤-3/4
  rcases baseline_bottom_cases m ht with hleft | hlower
  · rw [twoBoxMotion_one_eq_left_of_nonpositive m hm hleft.1,TwoBoxLeftBoxMotion.leftMotion_y]
    exact hleft.2
  · have hpEq := point_eq_of_y_z (baseline m t) (-3) 0 hlower.1 (baseline_height_zero m t)
    rw [hpEq]
    exact (motion_lower_run_y_le_neg_one m hlower.2).trans (by norm_num)

private theorem top_clock_piece_cover (m : ℕ) {t : ℝ}
    (ht : t∈Icc (6*width m+24) (period m)) :
    t∈runInterval m 4 ∨ t∈cornerInterval m 4 ∨ t∈runInterval m 5 ∨
      t∈cornerInterval m 5 ∨ t∈runInterval m 6 ∨ t∈cornerInterval m 6 ∨
      t∈runInterval m 7 ∨ t∈cornerInterval m 7 ∨ t∈runInterval m 8 := by
  have hw := width_ge_two m
  by_cases h4 : t≤cornerStart m 4
  · left
    change cornerEnd m 3≤t ∧ t≤cornerStart m 4
    exact ⟨by dsimp [cornerEnd,cornerTime,radius];linarith [ht.1],h4⟩
  · right
    by_cases e4 : t≤cornerEnd m 4
    · left
      exact ⟨(not_le.mp h4).le,e4⟩
    · right
      by_cases h5 : t≤cornerStart m 5
      · left
        change cornerEnd m 4≤t ∧ t≤cornerStart m 5
        exact ⟨(not_le.mp e4).le,h5⟩
      · right
        by_cases e5 : t≤cornerEnd m 5
        · left
          exact ⟨(not_le.mp h5).le,e5⟩
        · right
          by_cases h6 : t≤cornerStart m 6
          · left
            change cornerEnd m 5≤t ∧ t≤cornerStart m 6
            exact ⟨(not_le.mp e5).le,h6⟩
          · right
            by_cases e6 : t≤cornerEnd m 6
            · left
              exact ⟨(not_le.mp h6).le,e6⟩
            · right
              by_cases h7 : t≤cornerStart m 7
              · left
                change cornerEnd m 6≤t ∧ t≤cornerStart m 7
                exact ⟨(not_le.mp e6).le,h7⟩
              · right
                by_cases e7 : t≤cornerEnd m 7
                · left
                  exact ⟨(not_le.mp h7).le,e7⟩
                · right
                  change cornerEnd m 7≤t ∧ t≤period m
                  exact ⟨(not_le.mp e7).le,ht.2⟩

private theorem baseline_corner_axis_bounds (m : ℕ) (i : Fin 8) {t : ℝ}
    (ht : t∈cornerInterval m i) (a : Fin 3) :
    cornerPoint m i a-radius ≤ baseline m t a ∧ baseline m t a ≤ cornerPoint m i a+radius := by
  have he := baseline_eq_corner m i t ht
  change baseline m t=cornerCurve m i t at he
  rw [he]
  exact (DoubleTwistRegions.mem_cornerCube_iff m i (cornerCurve m i t)).mp
    (cornerCurve_mem_cornerCube m i t ht) a

/-- All nine CLOSED top pieces, with the final period endpoint included. -/
theorem baseline_top_cases (m : ℕ) {t : ℝ} (ht : t∈Icc (6*width m+24) (period m)) :
    (2*width m+4≤baseline m t 0 ∧ baseline m t 1=-3) ∨
      2*width m+27/4≤baseline m t 0 ∨ 15/4≤baseline m t 1 ∨
      baseline m t 0≤-11/4 ∨ (baseline m t 0≤0 ∧ baseline m t 1=1) := by
  rcases top_clock_piece_cover m ht with hr | hc | hr | hc | hr | hc | hr | hc | hr
  · rw [baseline_eq_runAffine m 4 t hr]
    left
    change 2*width m+4≤t-4*width m-20 ∧ (-3 : ℝ)=-3
    exact ⟨by linarith [ht.1],rfl⟩
  · right
    left
    have hX := baseline_corner_axis_bounds m 4 hc 0
    norm_num [cornerPoint,radius] at hX
    linarith [hX.1]
  · rw [baseline_eq_runAffine m 5 t hr]
    right
    left
    change 2*width m+27/4≤2*width m+7
    linarith
  · right
    left
    have hX := baseline_corner_axis_bounds m 5 hc 0
    norm_num [cornerPoint,radius] at hX
    linarith [hX.1]
  · rw [baseline_eq_runAffine m 6 t hr]
    right
    right
    left
    change (15/4 : ℝ)≤4
    norm_num
  · right
    right
    left
    have hY := baseline_corner_axis_bounds m 6 hc 1
    norm_num [cornerPoint,radius] at hY
    linarith [hY.1]
  · rw [baseline_eq_runAffine m 7 t hr]
    right
    right
    right
    left
    change (-3 : ℝ)≤-11/4
    norm_num
  · right
    right
    right
    left
    have hX := baseline_corner_axis_bounds m 7 hc 0
    norm_num [cornerPoint,radius] at hX
    linarith [hX.2]
  · rw [baseline_eq_runAffine m 8 t hr]
    right
    right
    right
    right
    change t-period m≤0 ∧ (1 : ℝ)=1
    exact ⟨by linarith [ht.2],rfl⟩

theorem gamma0_top_region (m : ℕ) (hm : 2 ≤ m) {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) :
    gamma0 m 3 s 0≤-11/4 ∨ 4≤gamma0 m 3 s 0 ∨ 15/4≤gamma0 m 3 s 1 := by
  let t := oldClock m 3 s
  have hc := oldClock_mem_connector m 3 hs
  change 6*width m+24≤t ∧ t≤(6*width m+24)+(2*width m+26) at hc
  have ht : t∈Icc (6*width m+24) (period m) :=
    ⟨hc.1,by dsimp [period];linarith [hc.2]⟩
  rw [gamma0_eq_motion_baseline m 3 hs]
  change TwoBoxRightBoxMotion.twoBoxMotion m 1 (baseline m t) 0≤-11/4 ∨
    4≤TwoBoxRightBoxMotion.twoBoxMotion m 1 (baseline m t) 0 ∨
    15/4≤TwoBoxRightBoxMotion.twoBoxMotion m 1 (baseline m t) 1
  rcases baseline_top_cases m ht with hlower | hfar | hhigh | hleft | hlast
  · right
    left
    have hpEq := point_eq_of_y_z (baseline m t) (-3) 0 hlower.2 (baseline_height_zero m t)
    rw [hpEq]
    exact motion_outer_lower_run_x_ge_four m hlower.1
  · right
    left
    rw [twoBoxMotion_one_fixed_far_right m hfar]
    linarith [width_ge_two m]
  · right
    right
    rw [twoBoxMotion_one_fixed_high_y m hhigh]
    exact hhigh
  · left
    exact twoBoxMotion_one_preserves_le_neg_eleven_quarters m hm hleft
  · left
    have hpEq := point_eq_of_y_z (baseline m t) 1 0 hlast.2 (baseline_height_zero m t)
    rw [hpEq]
    have h := motion_final_left_run_x_le_neg_four m hlast.1
    linarith

private theorem transition_half : Real.smoothTransition (1/2 : ℝ)=1/2 := by
  unfold Real.smoothTransition
  apply (div_eq_iff (Real.smoothTransition.pos_denom (1/2 : ℝ)).ne').mpr
  norm_num only [show (1 : ℝ)-1/2=1/2 by norm_num]
  ring

private theorem terminalBend_y_le_half {u : ℝ} (hu : u∈Icc (0 : ℝ) 1) :
    TwoBoxTangleClosure.terminalBend u 1≤1/2 := by
  change (1-u)*Real.smoothTransition u≤1/2
  by_cases h : u≤1/2
  · have hτ := Real.smoothTransition.monotone h
    rw [transition_half] at hτ
    have hp := mul_le_mul_of_nonneg_right (show 1-u≤1 by linarith [hu.1])
      (Real.smoothTransition.nonneg u)
    nlinarith
  · have hp := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) (sub_nonneg.mpr hu.2)
    nlinarith [not_le.mp h]

private theorem terminalBend_y_pos {u : ℝ} (hu : u∈Ioo (0 : ℝ) 1) :
    0<TwoBoxTangleClosure.terminalBend u 1 := by
  change 0<(1-u)*Real.smoothTransition u
  exact mul_pos (by linarith [hu.2]) (Real.smoothTransition.pos_of_pos hu.1)

theorem upperConnection_y_le_three {a : ℝ} (ha : a∈Icc (0 : ℝ) 2) :
    TwoBoxTangleClosure.upperConnection a 1≤3 := by
  have h := terminalBend_y_le_half (show a/2∈Icc (0 : ℝ) 1 from
    ⟨by linarith [ha.1],by linarith [ha.2]⟩)
  change 1+4*TwoBoxTangleClosure.terminalBend (a/2) 1≤3
  linarith

theorem gamma1_U_bounds (m : ℕ) {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) :
    -2≤gamma1 m 0 s 0 ∧ gamma1 m 0 s 0≤2 ∧
      1≤gamma1 m 0 s 1 ∧ gamma1 m 0 s 1≤3 := by
  have hη := targetParameter_mem m 0 hs
  change targetParameter m 0 s∈Icc (0 : ℝ) 2 at hη
  have h := TwoBoxTangleClosure.upperConnection_bounds hη
  rw [gamma1_eq_actualConnection m 0 hs]
  change -2≤TwoBoxTangleClosure.upperConnection (targetParameter m 0 s) 0 ∧
    TwoBoxTangleClosure.upperConnection (targetParameter m 0 s) 0≤2 ∧
    1≤TwoBoxTangleClosure.upperConnection (targetParameter m 0 s) 1 ∧
    TwoBoxTangleClosure.upperConnection (targetParameter m 0 s) 1≤3
  exact ⟨h.1.1,h.1.2,h.2.1,upperConnection_y_le_three hη⟩

theorem gamma1_top_above (m : ℕ) {s : ℝ} (hs : s∈Icc (0 : ℝ) 1) : 1≤gamma1 m 3 s 1 := by
  have hη := targetParameter_mem m 3 hs
  change targetParameter m 3 s∈Icc (0 : ℝ) 10 at hη
  rw [gamma1_eq_actualConnection m 3 hs]
  exact TwoBoxNumeratorCaps.topCap_y_ge_one hη

theorem bottomCap_strict_region {a : ℝ} (ha : a∈Ioo (0 : ℝ) 10) :
    TwoBoxNumeratorCaps.bottomCap a 0 < -4 ∨
      TwoBoxNumeratorCaps.bottomCap a 1 ≤ -7 ∨ 4 < TwoBoxNumeratorCaps.bottomCap a 0 := by
  by_cases h3 : a<3
  · left
    rw [TwoBoxNumeratorCaps.bottomCap,TwoBoxNumeratorCaps.topCap_eq_leftCorner (by linarith : 7≤10-a)]
    change -4-6*TwoBoxTangleClosure.terminalBend ((10-a-7)/3) 1 < -4
    have h := terminalBend_y_pos (show (10-a-7)/3∈Ioo (0 : ℝ) 1 from
      ⟨by linarith,by linarith [ha.1]⟩)
    linarith
  · by_cases h7 : a≤7
    · right
      left
      rw [TwoBoxNumeratorCaps.bottomCap,TwoBoxNumeratorCaps.topCap_eq_acrossCorner
        (by linarith : 3≤10-a) (by linarith [not_lt.mp h3] : 10-a≤7)]
      change -(7+8*TwoBoxTangleClosure.terminalBend ((10-a-3)/4) 1)≤-7
      have h := TwoBoxTangleClosure.terminalBend_bounds
        (show (10-a-3)/4∈Icc (0 : ℝ) 1 from ⟨by linarith,by linarith [not_lt.mp h3]⟩)
      linarith [h.2.1]
    · right
      right
      rw [TwoBoxNumeratorCaps.bottomCap,TwoBoxNumeratorCaps.topCap_eq_rightCorner (by linarith [not_le.mp h7] : 10-a≤3)]
      change 4<4+6*TwoBoxTangleClosure.terminalBend ((10-a)/3) 1
      have h := terminalBend_y_pos (show (10-a)/3∈Ioo (0 : ℝ) 1 from
        ⟨by linarith [ha.2],by linarith [not_le.mp h7]⟩)
      linarith

theorem gamma1_bottom_strict_region (m : ℕ) {s : ℝ} (hs : s∈Ioo (0 : ℝ) 1) :
    gamma1 m 2 s 0 < -4 ∨ gamma1 m 2 s 1 ≤ -7 ∨ 4 < gamma1 m 2 s 0 := by
  have hη0 := targetParameter_strictMono m 2 hs.1
  have hη1 := targetParameter_strictMono m 2 hs.2
  rw [targetParameter_zero] at hη0
  rw [targetParameter_one] at hη1
  change targetParameter m 2 s<10 at hη1
  rw [gamma1_eq_actualConnection m 2 ⟨hs.1.le,hs.2.le⟩]
  exact bottomCap_strict_region ⟨hη0,hη1⟩

private theorem projected_eq_coordinates {p q : R3} (h : projectedPlane p=projectedPlane q) :
    p 0=q 0 ∧ p 1=q 1 := by
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  exact ⟨h0,h1⟩

theorem mixed_U_V (m : ℕ) {s t : ℝ} (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 1 t) := by
  intro h
  have hy := (projected_eq_coordinates h).2
  have hn := (gamma1_U_bounds m hs).2.2.1
  have ho := (gamma0_V_rectangle m ht).2.2.2
  linarith

theorem mixed_U_bottom (m : ℕ) (hm : 2≤m) {s t : ℝ}
    (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 2 t) := by
  intro h
  have hy := (projected_eq_coordinates h).2
  have hn := (gamma1_U_bounds m hs).2.2.1
  have ho := gamma0_bottom_below m hm ht
  linarith

theorem mixed_U_top (m : ℕ) (hm : 2≤m) {s t : ℝ}
    (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 3 t) := by
  intro h
  have he := projected_eq_coordinates h
  have hn := gamma1_U_bounds m hs
  rcases gamma0_top_region m hm ht with ho | ho | ho
  all_goals linarith [hn.1,hn.2.1,hn.2.2.2,he.1,he.2]

theorem mixed_top_V (m : ℕ) {s t : ℝ} (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 3 s)≠projectedPlane (gamma0 m 1 t) := by
  intro h
  have hy := (projected_eq_coordinates h).2
  have hn := gamma1_top_above m hs
  have ho := (gamma0_V_rectangle m ht).2.2.2
  linarith

theorem mixed_top_bottom (m : ℕ) (hm : 2≤m) {s t : ℝ}
    (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 3 s)≠projectedPlane (gamma0 m 2 t) := by
  intro h
  have hy := (projected_eq_coordinates h).2
  have hn := gamma1_top_above m hs
  have ho := gamma0_bottom_below m hm ht
  linarith

theorem mixed_bottom_V (m : ℕ) {s t : ℝ} (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m 2 s)≠projectedPlane (gamma0 m 1 t) := by
  by_cases h0 : s=0
  · subst s
    rw [gamma1_zero,← gamma0_zero m 2]
    exact gamma0_projected_ne_other_connector m 2 1 (by decide) (by norm_num) ht
  · by_cases h1 : s=1
    · subst s
      rw [gamma1_one,← gamma0_one m 2]
      exact gamma0_projected_ne_other_connector m 2 1 (by decide) (by norm_num) ht
    · intro h
      have he := projected_eq_coordinates h
      have hn := gamma1_bottom_strict_region m
        (show s∈Ioo (0 : ℝ) 1 from ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩)
      have ho := gamma0_V_rectangle m ht
      rcases hn with hn | hn | hn
      all_goals linarith [ho.1,ho.2.1,ho.2.2.1,he.1,he.2]

/-- Replacement order U, top, bottom, V; source order is unchanged. -/
def replacementOrder : Fin 4→Fin 4 := ![0,3,2,1]

theorem replacementOrder_involutive : Function.Involutive replacementOrder := by
  intro r
  fin_cases r <;> rfl

theorem mixed_project_ne_in_order (m : ℕ) (hm : 2≤m) (r q : Fin 4) (hrq : r<q)
    {s t : ℝ} (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1) :
    projectedPlane (gamma1 m (replacementOrder r) s)≠projectedPlane (gamma0 m (replacementOrder q) t) := by
  fin_cases r <;> fin_cases q <;> norm_num at hrq
  · change projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 3 t)
    exact mixed_U_top m hm hs ht
  · change projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 2 t)
    exact mixed_U_bottom m hm hs ht
  · change projectedPlane (gamma1 m 0 s)≠projectedPlane (gamma0 m 1 t)
    exact mixed_U_V m hs ht
  · change projectedPlane (gamma1 m 3 s)≠projectedPlane (gamma0 m 2 t)
    exact mixed_top_bottom m hm hs ht
  · change projectedPlane (gamma1 m 3 s)≠projectedPlane (gamma0 m 1 t)
    exact mixed_top_V m hs ht
  · change projectedPlane (gamma1 m 2 s)≠projectedPlane (gamma0 m 1 t)
    exact mixed_bottom_V m hs ht

/-- Literal independent V coordinates; the phase transition is the frozen one. -/
theorem lowerConnection_coordinates (a : ℝ) : TwoBoxTangleClosure.lowerConnection a =
    ![2-2*a+2*a*Real.smoothTransition (1-a/2),
      -1-2*a*Real.smoothTransition (1-a/2),0] := by
  ext i
  fin_cases i <;> simp [TwoBoxTangleClosure.lowerConnection,TwoBoxTangleClosure.upperConnection,
    TwoBoxTangleClosure.terminalBend,show (2-a)/2=1-a/2 by ring] <;> ring

private theorem transition_two_thirds_gt : (13/16 : ℝ)<Real.smoothTransition (2/3 : ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ)≤3/2 by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have he' : (13/3 : ℝ)<Real.exp (3/2) := by linarith
  have hmul : Real.exp (-(3/2) : ℝ)=Real.exp (-3 : ℝ)*Real.exp (3/2 : ℝ) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos (-3 : ℝ)
  have hbig := mul_lt_mul_of_pos_left he' hp
  change 13/16<expNegInvGlue (2/3 : ℝ)/(expNegInvGlue (2/3 : ℝ)+expNegInvGlue (1-2/3 : ℝ))
  norm_num [expNegInvGlue]
  apply (lt_div_iff₀ (by positivity : 0<Real.exp (-(3/2) : ℝ)+Real.exp (-3 : ℝ))).mpr
  rw [hmul]
  nlinarith

/-- The positive magnitude of the actual leftward supported translation. -/
def translationMagnitude (m : ℕ) : ℝ := 3*width m/2+1

theorem translationMagnitude_ge_ten (m : ℕ) (hm : 2≤m) : (10 : ℝ)≤translationMagnitude m := by
  unfold translationMagnitude
  linarith [width_ge_six m hm]

/-- Old horizontal input selected by the genuine translation first integral. -/
def lowerComparisonInput (m : ℕ) (a : ℝ) : ℝ :=
  TwoBoxTangleClosure.lowerConnection a 0+
    translationMagnitude m/2*(TwoBoxTangleClosure.lowerConnection a 1+3)

theorem lowerComparisonInput_eq (m : ℕ) (a : ℝ) : lowerComparisonInput m a =
    translationMagnitude m+2-2*a+(2-translationMagnitude m)*a*Real.smoothTransition (1-a/2) := by
  simp only [lowerComparisonInput,lowerConnection_coordinates,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem lowerComparisonInput_bounds (m : ℕ) (hm : 2≤m) {a : ℝ}
    (ha : a∈Icc (2/3 : ℝ) 1) : lowerComparisonInput m a∈Icc (2 : ℝ) (width m+2) := by
  have hD := translationMagnitude_ge_ten m hm
  have hqlo : (1/2 : ℝ)≤Real.smoothTransition (1-a/2) := by
    have h := Real.smoothTransition.monotone (show (1/2 : ℝ)≤1-a/2 by linarith [ha.2])
    simpa only [transition_half] using h
  have hqhi := Real.smoothTransition.le_one (1-a/2)
  have hneg : (2-translationMagnitude m)*a≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ha.1])
  have hlo := mul_le_mul_of_nonpos_left hqhi hneg
  have hhi := mul_le_mul_of_nonpos_left hqlo hneg
  rw [lowerComparisonInput_eq]
  constructor
  · nlinarith [mul_nonneg (show 0≤translationMagnitude m by linarith) (show 0≤1-a by linarith [ha.2])]
  · have hprod := mul_le_mul_of_nonneg_left ha.1 (show 0≤translationMagnitude m/2+1 by linarith)
    dsimp [translationMagnitude] at hhi hprod ⊢
    nlinarith

theorem lowerComparisonInput_continuous (m : ℕ) : Continuous (lowerComparisonInput m) :=
  ((continuous_apply 0).comp TwoBoxTangleClosure.lowerConnection_smooth.continuous).add
    (continuous_const.mul (((continuous_apply 1).comp TwoBoxTangleClosure.lowerConnection_smooth.continuous).add continuous_const))

/-- On this complete input interval the frozen L,S,R stages are actually inactive. -/
theorem motion_lower_comparison_eq_translation (m : ℕ) (hm : 2≤m) {x : ℝ}
    (hx : x∈Icc (2 : ℝ) (width m+2)) : TwoBoxRightBoxMotion.twoBoxMotion m 1 ![x,-3,0]=
      TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] := by
  rw [twoBoxMotion_one_apply,leftMotion_fixed_y_outside m (Or.inl (by change (-3 : ℝ)≤-3/2;norm_num)),
    shrinkMotion_fixed_below_support m (by change x<width m+7/2;linarith [hx.2])]
  apply rotationMotion_fixed_radius
  have hX := (translation_lower_run_x_bounds m hm hx).2
  have hY := translation_lower_run_y_lt m hm hx
  dsimp [TwoBoxRightBoxMotion.rotationRadiusSq]
  nlinarith [sq_nonneg (TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 0-7/4),
    sq_nonneg (TwoBoxRightBoxMotion.translationMotion m 1 ![x,-3,0] 1+5/3)]

/-- A real old-bottom source, not a formal point on an extended affine run. -/
def lowerComparisonSource (m : ℕ) (a : ℝ) : ℝ := (6+lowerComparisonInput m a)/(width m+10)

theorem lowerComparisonSource_mem (m : ℕ) (hm : 2≤m) {a : ℝ} (ha : a∈Icc (2/3 : ℝ) 1) :
    lowerComparisonSource m a∈Ioo (0 : ℝ) 1 := by
  have hx := lowerComparisonInput_bounds m hm ha
  have hd : (0 : ℝ)<width m+10 := by linarith [width_ge_six m hm]
  unfold lowerComparisonSource
  exact ⟨div_pos (by linarith [hx.1]) hd,(div_lt_one hd).mpr (by linarith [hx.2])⟩

theorem lowerComparisonSource_oldClock (m : ℕ) (a : ℝ) :
    oldClock m 2 (lowerComparisonSource m a)=4*width m+20+lowerComparisonInput m a := by
  have hd : width m+10≠0 := by linarith [width_ge_two m]
  change (4*width m+14)+(width m+10)*((6+lowerComparisonInput m a)/(width m+10))=_
  field_simp
  ring

theorem gamma0_lowerComparisonSource (m : ℕ) (hm : 2≤m) {a : ℝ} (ha : a∈Icc (2/3 : ℝ) 1) :
    gamma0 m 2 (lowerComparisonSource m a)=
      TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] := by
  have hs := lowerComparisonSource_mem m hm ha
  have hx := lowerComparisonInput_bounds m hm ha
  rw [gamma0_eq_motion_baseline m 2 ⟨hs.1.le,hs.2.le⟩,lowerComparisonSource_oldClock]
  have hr : 4*width m+20+lowerComparisonInput m a∈runInterval m 4 := by
    change _∈Icc _ _
    norm_num [runStart,runEnd,cornerStart,cornerEnd,cornerTime,radius]
    constructor <;> linarith [hx.1,hx.2,width_ge_six m hm]
  rw [baseline_eq_runAffine m 4 _ hr]
  change TwoBoxRightBoxMotion.twoBoxMotion m 1 ![(4*width m+20+lowerComparisonInput m a)-4*width m-20,-3,0]=_
  rw [show (4*width m+20+lowerComparisonInput m a)-4*width m-20=lowerComparisonInput m a by ring]
  exact motion_lower_comparison_eq_translation m hm hx

/-- The scalar IVT compares two actual points, with no hypothetical displacement field. -/
def lowerComparisonDifference (m : ℕ) (a : ℝ) : ℝ :=
  TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 0-
    TwoBoxTangleClosure.lowerConnection a 0

theorem lowerComparisonDifference_continuous (m : ℕ) : Continuous (lowerComparisonDifference m) := by
  have hi : Continuous (fun a=> (![lowerComparisonInput m a,-3,0] : R3)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact lowerComparisonInput_continuous m
    · exact continuous_const
    · exact continuous_const
  exact ((continuous_apply 0).comp ((TwoBoxRightBoxMotion.translationMotion m 1).contDiff.continuous.comp hi)).sub
    ((continuous_apply 0).comp TwoBoxTangleClosure.lowerConnection_smooth.continuous)

theorem lowerComparisonDifference_left_neg (m : ℕ) (hm : 2≤m) :
    lowerComparisonDifference m (2/3)<0 := by
  have ht := (translation_lower_run_x_bounds m hm
    (lowerComparisonInput_bounds m hm (by norm_num : (2/3 : ℝ)∈Icc (2/3 : ℝ) 1))).2
  have hv : (7/4 : ℝ)<TwoBoxTangleClosure.lowerConnection (2/3 : ℝ) 0 := by
    rw [lowerConnection_coordinates]
    change 7/4<2-2*(2/3)+2*(2/3)*Real.smoothTransition (1-(2/3)/2)
    norm_num only [show (1-(2/3)/2 : ℝ)=2/3 by norm_num]
    linarith [transition_two_thirds_gt]
  unfold lowerComparisonDifference
  linarith

theorem lowerComparisonDifference_right_pos (m : ℕ) (hm : 2≤m) :
    0<lowerComparisonDifference m 1 := by
  have ht := (translation_lower_run_x_bounds m hm
    (lowerComparisonInput_bounds m hm (by norm_num : (1 : ℝ)∈Icc (2/3 : ℝ) 1))).1
  have hv : TwoBoxTangleClosure.lowerConnection 1 0=(1 : ℝ) := by
    rw [lowerConnection_coordinates]
    norm_num [transition_half]
  unfold lowerComparisonDifference
  rw [hv]
  linarith

/-- A zero of the actual scalar comparison is a genuine three-coordinate equality. -/
theorem translation_lowerComparison_eq (m : ℕ) (hm : 2≤m) {a : ℝ}
    (he : lowerComparisonDifference m a=0) :
    TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0]=
      TwoBoxTangleClosure.lowerConnection a := by
  have hc := translationMotion_character m 1 (![lowerComparisonInput m a,-3,0] : R3)
  change 2*TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 0-
      (3-TwoBoxRightBoxMotion.oldCenterX m)*TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 1=
    2*lowerComparisonInput m a-(3-TwoBoxRightBoxMotion.oldCenterX m)*(-3) at hc
  have hD : 3-TwoBoxRightBoxMotion.oldCenterX m=-translationMagnitude m := by
    unfold TwoBoxRightBoxMotion.oldCenterX translationMagnitude
    ring
  rw [hD] at hc
  have hx : TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 0=
      TwoBoxTangleClosure.lowerConnection a 0 := by
    unfold lowerComparisonDifference at he
    linarith
  have hprod : translationMagnitude m*(TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 1-
      TwoBoxTangleClosure.lowerConnection a 1)=0 := by
    rw [hx] at hc
    have hi : 2*lowerComparisonInput m a=2*TwoBoxTangleClosure.lowerConnection a 0+
        translationMagnitude m*(TwoBoxTangleClosure.lowerConnection a 1+3) := by
      unfold lowerComparisonInput
      ring
    rw [hi] at hc
    nlinarith
  have hy : TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 1=
      TwoBoxTangleClosure.lowerConnection a 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by linarith [translationMagnitude_ge_ten m hm]))
  have hz := TwoBoxRightBoxMotion.translationMotion_z m 1 ![lowerComparisonInput m a,-3,0]
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · change TwoBoxRightBoxMotion.translationMotion m 1 ![lowerComparisonInput m a,-3,0] 2=TwoBoxTangleClosure.lowerConnection a 2
    rw [lowerConnection_coordinates]
    exact hz

/-- Every m≥2 has a true interior mixed new-V / old-bottom collision. This blocks the
opposite replacement order; it does not block the proved U,top,bottom,V order. -/
theorem mixed_V_bottom_exists (m : ℕ) (hm : 2≤m) :
    ∃s∈Ioo (0 : ℝ) 1,∃t∈Ioo (0 : ℝ) 1,gamma1 m 1 s=gamma0 m 2 t := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (2/3 : ℝ)≤1)
    (lowerComparisonDifference_continuous m).continuousOn
    (show (0 : ℝ)∈Icc (lowerComparisonDifference m (2/3)) (lowerComparisonDifference m 1) from
      ⟨(lowerComparisonDifference_left_neg m hm).le,(lowerComparisonDifference_right_pos m hm).le⟩)
  have ha0 : (2/3 : ℝ)<a := by
    by_contra h
    have hae : a=2/3 := le_antisymm (not_lt.mp h) ha.1
    subst a
    linarith [lowerComparisonDifference_left_neg m hm]
  have ha1 : a<(1 : ℝ) := by
    by_contra h
    have hae : a=1 := le_antisymm ha.2 (not_lt.mp h)
    subst a
    linarith [lowerComparisonDifference_right_pos m hm]
  let s:=inverseTargetParameter m 1 a
  have hs0 : (0 : ℝ)<s := by
    have h:=inverseTargetParameter_strictMono m 1 (show (0 : ℝ)<a by linarith)
    simpa only [inverseTargetParameter_zero] using h
  have hs1 : s<(1 : ℝ) := by
    have h:=inverseTargetParameter_strictMono m 1
      (show a<TwoBoxSourceClock.targetLength 1 by change a<2;linarith)
    simpa only [inverseTargetParameter_end] using h
  refine ⟨s,⟨hs0,hs1⟩,lowerComparisonSource m a,lowerComparisonSource_mem m hm ha,?_⟩
  rw [gamma0_lowerComparisonSource m hm ha,translation_lowerComparison_eq m hm he,
    gamma1_eq_actualConnection m 1 ⟨hs0.le,hs1.le⟩]
  change TwoBoxTangleClosure.lowerConnection (targetParameter m 1 (inverseTargetParameter m 1 a))=_
  rw [targetParameter_inverse]

end KnotHolonomy.Family.TwoBoxMixedConnectorIncidence

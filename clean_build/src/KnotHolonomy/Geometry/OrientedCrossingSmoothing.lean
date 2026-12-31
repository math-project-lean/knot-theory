import KnotHolonomy.Geometry.TwistRibbon
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Literal compactly supported oriented crossing caps and actual cosine charts

The two caps are explicit smooth curves with disjoint images and exact original
diagonal rays outside a compact support. Actual fullPhase crossing derivatives
construct genuine local inverse charts. No smoothing-circle, filling disk,
surface, or genus certificate is an input.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.OrientedCrossingSmoothing
open KnotHolonomy.Family SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open DoubleTwistCrossingIndex TwistRibbon
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Literal compactly supported cutoff in the transverse cap parameter. -/
def capBump (r y : ℝ) : ℝ := Real.smoothTransition (1 - (y / r) ^ 2)

theorem capBump_smooth (r : ℝ) : ContDiff ℝ ∞ (capBump r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const r).pow 2))

theorem capBump_nonneg (r y : ℝ) : 0 ≤ capBump r y := Real.smoothTransition.nonneg _
theorem capBump_le_one (r y : ℝ) : capBump r y ≤ 1 := Real.smoothTransition.le_one _

@[simp] theorem capBump_zero (r : ℝ) : capBump r 0 = 1 := by simp [capBump]

theorem capBump_outside (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : r ≤ |y|) : capBump r y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : r ^ 2 ≤ y ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hr.le (abs_nonneg y)).mpr hy
  have hdiv : (1 : ℝ) ≤ (y / r) ^ 2 := by
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using hsq)
  linarith

/-- Strictly positive square-root argument; its value at zero is a². -/
def capRadicand (r a y : ℝ) : ℝ := y ^ 2 + a ^ 2 * capBump r y

theorem capRadicand_smooth (r a : ℝ) : ContDiff ℝ ∞ (capRadicand r a) :=
  (contDiff_id.pow 2).add (contDiff_const.mul (capBump_smooth r))

theorem capRadicand_pos (r a : ℝ) (ha : 0 < a) (y : ℝ) : 0 < capRadicand r a y := by
  by_cases hy : y = 0
  · subst y
    simpa [capRadicand] using sq_pos_of_pos ha
  · have hn := mul_nonneg (sq_nonneg a) (capBump_nonneg r y)
    have hp := sq_pos_of_ne_zero hy
    unfold capRadicand
    linarith

def capGap (r a y : ℝ) : ℝ := Real.sqrt (capRadicand r a y)

theorem capGap_smooth (r a : ℝ) (ha : 0 < a) : ContDiff ℝ ∞ (capGap r a) :=
  (capRadicand_smooth r a).sqrt (fun y => (capRadicand_pos r a ha y).ne')

theorem capGap_pos (r a : ℝ) (ha : 0 < a) (y : ℝ) : 0 < capGap r a y :=
  Real.sqrt_pos.mpr (capRadicand_pos r a ha y)

theorem capGap_sq (r a : ℝ) (ha : 0 < a) (y : ℝ) :
    capGap r a y ^ 2 = capRadicand r a y :=
  Real.sq_sqrt (capRadicand_pos r a ha y).le

theorem capGap_outside (r a : ℝ) (hr : 0 < r) (y : ℝ) (hy : r ≤ |y|) :
    capGap r a y = |y| := by
  simp only [capGap, capRadicand, capBump_outside r hr y hy, mul_zero, add_zero]
  exact Real.sqrt_sq_eq_abs y

@[simp] theorem capGap_zero (r a : ℝ) (ha : 0 < a) : capGap r a 0 = a := by
  simp [capGap, capRadicand, Real.sqrt_sq_eq_abs, abs_of_pos ha]

theorem capGap_inner_bound (r a : ℝ) (hr : 0 < r) (ha : 0 < a) (har : a ≤ r)
    (y : ℝ) (hy : |y| ≤ r) : capGap r a y < 2 * r := by
  have hs := capGap_sq r a ha y
  have hpos := capGap_pos r a ha y
  have hy2 : y ^ 2 ≤ r ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) hr.le).mpr hy
  have ha2 : a ^ 2 ≤ r ^ 2 := (sq_le_sq₀ ha.le hr.le).mpr har
  have hb := mul_le_mul_of_nonneg_left (capBump_le_one r y) (sq_nonneg a)
  unfold capRadicand at hs
  nlinarith [sq_pos_of_pos hr]

theorem capGap_window_bound (r a : ℝ) (hr : 0 < r) (ha : 0 < a) (har : a ≤ r)
    (y : ℝ) (hy : |y| < 2 * r) : capGap r a y < 2 * r := by
  by_cases hi : |y| ≤ r
  · exact capGap_inner_bound r a hr ha har y hi
  · rw [capGap_outside r a hr y (le_of_lt (not_le.mp hi))]
    exact hy

/-- The two literal oriented reconnect arcs in diagonal coordinates. -/
def cap (r a : ℝ) (i : Fin 2) (y : ℝ) : Plane := ![strandSign i * capGap r a y, y]

theorem cap_smooth (r a : ℝ) (ha : 0 < a) (i : Fin 2) : ContDiff ℝ ∞ (cap r a i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.mul (capGap_smooth r a ha)
  · exact contDiff_id

theorem cap_isEmbedding (r a : ℝ) (ha : 0 < a) (i : Fin 2) : IsEmbedding (cap r a i) := by
  apply Function.LeftInverse.isEmbedding (f := fun p : Plane => p 1) (g := cap r a i)
  · intro y; rfl
  · exact continuous_apply 1
  · exact (cap_smooth r a ha i).continuous

def capVelocity (r a : ℝ) (i : Fin 2) (y : ℝ) : Plane :=
  ![strandSign i * deriv (capGap r a) y, 1]

theorem cap_hasDerivAt (r a : ℝ) (ha : 0 < a) (i : Fin 2) (y : ℝ) :
    HasDerivAt (cap r a i) (capVelocity r a i y) y := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact ((capGap_smooth r a ha).differentiable (by simp) y).hasDerivAt.const_mul _
  · exact hasDerivAt_id y

theorem cap_fderiv_injective (r a : ℝ) (ha : 0 < a) (i : Fin 2) (y : ℝ) :
    Injective (fderiv ℝ (cap r a i) y) := by
  intro u v huv
  rw [(cap_hasDerivAt r a ha i y).hasFDerivAt.fderiv] at huv
  have h1 := congrFun huv 1
  simpa [capVelocity, ContinuousLinearMap.toSpanSingleton_apply] using h1

theorem cap_isSmoothEmbedding (r a : ℝ) (ha : 0 < a) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (cap r a i) := by
  refine ⟨?_, cap_isEmbedding r a ha i⟩
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro y
  exact isImmersionAt_of_injective_fderiv (cap_smooth r a ha i) y (cap_fderiv_injective r a ha i y)

theorem cap_union_injective (r a : ℝ) (ha : 0 < a) :
    Injective (fun p : Fin 2 × ℝ => cap r a p.1 p.2) := by
  rintro ⟨i, y⟩ ⟨j, z⟩ h
  have hy : y = z := congrFun h 1
  subst z
  have hc := congrFun h 0
  change strandSign i * capGap r a y = strandSign j * capGap r a y at hc
  have hij : i = j := strandSign_injective (mul_right_cancel₀ (capGap_pos r a ha y).ne' hc)
  exact Prod.ext hij rfl

theorem cap_branches_disjoint (r a : ℝ) (ha : 0 < a) (y z : ℝ) : cap r a 0 y ≠ cap r a 1 z := by
  intro h
  have he : ((0 : Fin 2), y) = (1, z) := cap_union_injective r a ha h
  have hlabel := congrArg Prod.fst he
  norm_num at hlabel

/-- Exact full collars on the two old diagonals; the support is compact. -/
theorem cap_outside (r a : ℝ) (hr : 0 < r) (i : Fin 2) (y : ℝ) (hy : r ≤ |y|) :
    cap r a i y = ![strandSign i * |y|, y] := by rw [cap, capGap_outside r a hr y hy]

/-- The actual cosine coordinate in each fullPhase strand graph. -/
def cosineCoordinate (m : ℕ) (s : ℝ) : ℝ := Real.cos (fullPhase m s)

theorem cosineCoordinate_smooth (m : ℕ) : ContDiff ℝ ∞ (cosineCoordinate m) :=
  Real.contDiff_cos.comp (pairPhase_smooth m (-1) (-1))

@[simp] theorem cosineCoordinate_root (m : ℕ) (k : Fin (2 * m)) :
    cosineCoordinate m (rootParameter m k) = 0 := rootParameter_cos m k

theorem cosineCoordinate_hasDerivAt_root (m : ℕ) (k : Fin (2 * m)) :
    HasDerivAt (cosineCoordinate m) (2 * Real.pi * (2 * ((k.val % 2 : ℕ) : ℝ) - 1))
      (rootParameter m k) := by
  have hd : HasDerivAt (fullPhase m) (-2 * Real.pi) (rootParameter m k) := by
    rw [rootParameter_eq_crossingParameter]
    exact TwistCrossings.fullPhase_hasDerivAt_crossing m _
  convert hd.cos using 1
  · rfl
  · rw [rootParameter_sin]
    ring

theorem parityFactor_ne_zero (k : ℕ) : (2 * ((k % 2 : ℕ) : ℝ) - 1) ≠ 0 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk <;> rw [hk] <;> norm_num

private def scalarEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  map_add' x y := by ring
  map_smul' a x := by simp [smul_eq_mul]; ring
  left_inv x := by simp [hc]
  right_inv x := by simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- A genuine inverse-function chart for the actual cosine, restricted to its half-cell. -/
theorem exists_cosineChart (m : ℕ) (k : Fin (2 * m)) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (∀ s, e s = cosineCoordinate m s) ∧ rootParameter m k ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e.source ⊆ Ioo (rootParameter m k - 1 / 4) (rootParameter m k + 1 / 4) ∧
      ∀ s ∈ e.source, 0 < (2 * Real.pi * (2 * ((k.val % 2 : ℕ) : ℝ) - 1)) * deriv (cosineCoordinate m) s := by
  let c := 2 * Real.pi * (2 * ((k.val % 2 : ℕ) : ℝ) - 1)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (parityFactor_ne_zero k.val)
  have hL : HasFDerivAt (cosineCoordinate m) (scalarEquiv c hc).toContinuousLinearMap
      (rootParameter m k) := by
    convert (cosineCoordinate_hasDerivAt_root m k).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [scalarEquiv, ContinuousLinearMap.toSpanSingleton_apply, c, smul_eq_mul]
    ring
  obtain ⟨e, he, hr, hes, het⟩ := exists_smooth_inverse_chart (cosineCoordinate_smooth m) (scalarEquiv c hc) hL
  let U := Ioo (rootParameter m k - 1 / 4) (rootParameter m k + 1 / 4) ∩
    {s | 0 < c * deriv (cosineCoordinate m) s}
  have hU : IsOpen U := isOpen_Ioo.inter
    (isOpen_Ioi.preimage (continuous_const.mul ((cosineCoordinate_smooth m).continuous_deriv (by simp))))
  have hroot : 0 < c * deriv (cosineCoordinate m) (rootParameter m k) := by
    rw [(cosineCoordinate_hasDerivAt_root m k).deriv]
    change 0 < c * c
    nlinarith [sq_pos_of_ne_zero hc]
  let f := e.restrOpen U hU
  refine ⟨f, he, ⟨hr, ⟨by constructor <;> linarith, hroot⟩⟩,
    hes.mono inter_subset_left, het.mono (fun y hy => hy.1), ?_, ?_⟩
  · intro s hs
    exact hs.2.1
  · intro s hs
    exact hs.2.2

/-- Chosen chart is obtained from the proved actual inverse-function construction. -/
def cosineChart (m : ℕ) (k : Fin (2 * m)) : OpenPartialHomeomorph ℝ ℝ :=
  Classical.choose (exists_cosineChart m k)

theorem cosineChart_apply (m : ℕ) (k : Fin (2 * m)) (s : ℝ) :
    cosineChart m k s = cosineCoordinate m s := (Classical.choose_spec (exists_cosineChart m k)).1 s

theorem cosineChart_root_mem_source (m : ℕ) (k : Fin (2 * m)) :
    rootParameter m k ∈ (cosineChart m k).source := (Classical.choose_spec (exists_cosineChart m k)).2.1

theorem cosineChart_smooth (m : ℕ) (k : Fin (2 * m)) :
    ContDiffOn ℝ ∞ (cosineChart m k) (cosineChart m k).source :=
  (Classical.choose_spec (exists_cosineChart m k)).2.2.1

theorem cosineChart_symm_smooth (m : ℕ) (k : Fin (2 * m)) :
    ContDiffOn ℝ ∞ (cosineChart m k).symm (cosineChart m k).target :=
  (Classical.choose_spec (exists_cosineChart m k)).2.2.2.1

theorem cosineChart_source_range (m : ℕ) (k : Fin (2 * m)) :
    (cosineChart m k).source ⊆ Ioo (rootParameter m k - 1 / 4) (rootParameter m k + 1 / 4) :=
  (Classical.choose_spec (exists_cosineChart m k)).2.2.2.2.1

theorem cosineChart_source_orientation (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ (cosineChart m k).source) :
    0 < (2 * Real.pi * (2 * ((k.val % 2 : ℕ) : ℝ) - 1)) * deriv (cosineCoordinate m) s :=
  (Classical.choose_spec (exists_cosineChart m k)).2.2.2.2.2 s hs

@[simp] theorem cosineChart_zero_mem_target (m : ℕ) (k : Fin (2 * m)) :
    (0 : ℝ) ∈ (cosineChart m k).target := by
  simpa only [cosineChart_apply, cosineCoordinate_root] using
    (cosineChart m k).map_source (cosineChart_root_mem_source m k)

@[simp] theorem cosineChart_symm_zero (m : ℕ) (k : Fin (2 * m)) :
    (cosineChart m k).symm 0 = rootParameter m k := by
  simpa only [cosineChart_apply, cosineCoordinate_root] using
    (cosineChart m k).left_inv (cosineChart_root_mem_source m k)

/-- An actual positive target radius follows from the chart's proved open target. -/
theorem exists_targetRadius (m : ℕ) (k : Fin (2 * m)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 64 ∧ ∀ x : ℝ, |x| < 16 * r → x ∈ (cosineChart m k).target := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    ((cosineChart m k).open_target.mem_nhds (cosineChart_zero_mem_target m k))
  refine ⟨min (ε / 16) (1 / 64), lt_min (by positivity) (by norm_num),
    min_le_right _ _, ?_⟩
  intro x hx
  apply hsub
  change dist x 0 < ε
  rw [dist_zero_right, Real.norm_eq_abs]
  have hmin := min_le_left (ε / 16) (1 / 64)
  linarith

def targetRadius (m : ℕ) (k : Fin (2 * m)) : ℝ := Classical.choose (exists_targetRadius m k)

theorem targetRadius_pos (m : ℕ) (k : Fin (2 * m)) : 0 < targetRadius m k :=
  (Classical.choose_spec (exists_targetRadius m k)).1

theorem targetRadius_le (m : ℕ) (k : Fin (2 * m)) : targetRadius m k ≤ 1 / 64 :=
  (Classical.choose_spec (exists_targetRadius m k)).2.1
theorem abs_lt_targetRadius_mem (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| < 16 * targetRadius m k) : x ∈ (cosineChart m k).target :=
  (Classical.choose_spec (exists_targetRadius m k)).2.2 x hx

/-- Smooth auxiliary clamp; identity on |x|≤4r and range in |x|≤8r. -/
def safeClamp (r x : ℝ) : ℝ := x * Real.smoothTransition (2 - (x / (4 * r)) ^ 2)

theorem safeClamp_smooth (r : ℝ) : ContDiff ℝ ∞ (safeClamp r) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.div_const (4 * r)).pow 2)))

theorem safeClamp_identity (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : |x| ≤ 4 * r) :
    safeClamp r x = x := by
  have hx2 : x ^ 2 ≤ (4 * r) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (by positivity : 0 ≤ 4 * r)).mpr hx
  have hdiv : (x / (4 * r)) ^ 2 ≤ 1 := by
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 4 * r))).mpr (by simpa using hx2)
  rw [safeClamp, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem safeClamp_bound (r : ℝ) (hr : 0 < r) (x : ℝ) : |safeClamp r x| ≤ 8 * r := by
  by_cases hx : |x| ≤ 8 * r
  · rw [safeClamp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg x)
      _ ≤ 8 * r := by simpa using hx
  · have hx2 : (8 * r) ^ 2 ≤ x ^ 2 := by
      have h := (sq_le_sq₀ (by positivity : 0 ≤ 8 * r) (abs_nonneg x)).mpr (le_of_lt (not_le.mp hx))
      simpa only [sq_abs] using h
    have hdiv : (4 : ℝ) ≤ (x / (4 * r)) ^ 2 := by
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 4 * r))).mpr
      nlinarith
    rw [safeClamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]
    positivity

/-- A genuine globally smooth inverse extension, equal to the chart inverse on the cap window. -/
def actualInverse (m : ℕ) (k : Fin (2 * m)) (x : ℝ) : ℝ :=
  (cosineChart m k).symm (safeClamp (targetRadius m k) x)

theorem safeClamp_mem_target (m : ℕ) (k : Fin (2 * m)) (x : ℝ) :
    safeClamp (targetRadius m k) x ∈ (cosineChart m k).target := by
  apply abs_lt_targetRadius_mem
  have hb := safeClamp_bound (targetRadius m k) (targetRadius_pos m k) x
  linarith [targetRadius_pos m k]

theorem actualInverse_smooth (m : ℕ) (k : Fin (2 * m)) : ContDiff ℝ ∞ (actualInverse m k) := by
  apply contDiffOn_univ.mp
  exact (cosineChart_symm_smooth m k).comp (safeClamp_smooth (targetRadius m k)).contDiffOn
    (fun x _ => safeClamp_mem_target m k x)

theorem actualInverse_mem_source (m : ℕ) (k : Fin (2 * m)) (x : ℝ) :
    actualInverse m k x ∈ (cosineChart m k).source := (cosineChart m k).map_target (safeClamp_mem_target m k x)

theorem cosineCoordinate_actualInverse (m : ℕ) (k : Fin (2 * m)) (x : ℝ) :
    cosineCoordinate m (actualInverse m k x) = safeClamp (targetRadius m k) x := by
  simpa only [actualInverse, cosineChart_apply] using (cosineChart m k).right_inv (safeClamp_mem_target m k x)

theorem actualInverse_box_bounds (m : ℕ) (k : Fin (2 * m)) (x : ℝ) :
    actualInverse m k x ∈ Icc (-1) (width m - 1) := by
  have h := cosineChart_source_range m k (actualInverse_mem_source m k x)
  have hk : (k.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast k.isLt
  have hk0 := Nat.cast_nonneg (α := ℝ) k.val
  dsimp [rootParameter, width] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- Actual finite width argument of each pulled-back crossing cap. -/
def actualCapArgument (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) : ℝ :=
  strandSign i * capGap (targetRadius m q.2) (targetRadius m q.2 / 2) y

theorem actualCapArgument_smooth (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    ContDiff ℝ ∞ (actualCapArgument m q i) :=
  contDiff_const.mul (capGap_smooth _ _ (by linarith [targetRadius_pos m q.2]))

theorem actualCapArgument_abs (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    |actualCapArgument m q i y| = capGap (targetRadius m q.2) (targetRadius m q.2 / 2) y := by
  rw [actualCapArgument, abs_mul]
  have hi : |strandSign i| = 1 := by fin_cases i <;> norm_num [strandSign]
  rw [hi, one_mul, abs_of_pos (capGap_pos _ _ (by linarith [targetRadius_pos m q.2]) y)]

theorem actualCapArgument_small (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) : |actualCapArgument m q i y| ≤ 4 * targetRadius m q.2 := by
  rw [actualCapArgument_abs]
  have hR := targetRadius_pos m q.2
  have hg := capGap_window_bound (targetRadius m q.2) (targetRadius m q.2 / 2)
    hR (by linarith) (by linarith) y hy
  linarith

/-- Globally smooth graph extension of the actual local cap; only its selected window is surgery. -/
def actualCap (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) : Plane :=
  ![physicalTranslation m q.1 0 + actualInverse m q.2 (actualCapArgument m q i y),
    physicalTranslation m q.1 1 + y]

theorem actualCap_smooth (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    ContDiff ℝ ∞ (actualCap m q i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.add ((actualInverse_smooth m q.2).comp (actualCapArgument_smooth m q i))
  · exact contDiff_const.add contDiff_id

theorem actualCap_isEmbedding (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    IsEmbedding (actualCap m q i) := by
  apply Function.LeftInverse.isEmbedding
    (f := fun p : Plane => p 1 - physicalTranslation m q.1 1) (g := actualCap m q i)
  · intro y
    simp [actualCap]
  · exact (continuous_apply 1).sub continuous_const
  · exact (actualCap_smooth m q i).continuous

def actualCapVelocity (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) : Plane :=
  ![deriv (fun t : ℝ => actualCap m q i t 0) y, 1]

theorem actualCap_hasDerivAt (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    HasDerivAt (actualCap m q i) (actualCapVelocity m q i y) y := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact ((contDiff_pi.mp (actualCap_smooth m q i) 0).differentiable (by simp) y).hasDerivAt
  · exact (hasDerivAt_id y).const_add (physicalTranslation m q.1 1)

theorem actualCap_fderiv_injective (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    Injective (fderiv ℝ (actualCap m q i) y) := by
  intro u v huv
  rw [(actualCap_hasDerivAt m q i y).hasFDerivAt.fderiv] at huv
  have h1 := congrFun huv 1
  simpa [actualCapVelocity, ContinuousLinearMap.toSpanSingleton_apply] using h1

theorem actualCap_isSmoothEmbedding (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (actualCap m q i) := by
  refine ⟨?_, actualCap_isEmbedding m q i⟩
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro y
  exact isImmersionAt_of_injective_fderiv (actualCap_smooth m q i) y (actualCap_fderiv_injective m q i y)

/-- The true cosine coordinate of the actual cap, on the proved small surgery window. -/
theorem actualCap_cosine (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) :
    cosineCoordinate m (actualCap m q i y 0 - physicalTranslation m q.1 0) = actualCapArgument m q i y := by
  change cosineCoordinate m (physicalTranslation m q.1 0 +
    actualInverse m q.2 (actualCapArgument m q i y) - physicalTranslation m q.1 0) = _
  rw [add_sub_cancel_left, cosineCoordinate_actualInverse,
    safeClamp_identity _ (targetRadius_pos m q.2) _ (actualCapArgument_small m q i y hy)]

/-- Both actual local caps are jointly injective; the auxiliary extensions outside are not surgery. -/
theorem actualCap_local_union_injective (m : ℕ) (q : CrossingIndex m) :
    InjOn (fun p : Fin 2 × ℝ => actualCap m q p.1 p.2)
      {p | |p.2| < 2 * targetRadius m q.2} := by
  rintro ⟨i, y⟩ hy ⟨j, z⟩ hz h
  have hyz : y = z := by
    have h1 := congrFun h 1
    change physicalTranslation m q.1 1 + y = physicalTranslation m q.1 1 + z at h1
    linarith
  subst z
  have hc := congrArg (fun p : Plane => cosineCoordinate m (p 0 - physicalTranslation m q.1 0)) h
  rw [actualCap_cosine m q i y hy, actualCap_cosine m q j y hz] at hc
  change strandSign i * capGap _ _ y = strandSign j * capGap _ _ y at hc
  have hij := strandSign_injective (mul_right_cancel₀
    (capGap_pos _ _ (by linarith [targetRadius_pos m q.2]) y).ne' hc)
  exact Prod.ext hij rfl

/-- Which old strand occurs on a positive/negative outer cap ray. -/
def seamBranch (i : Fin 2) (y : ℝ) : Fin 2 := if 0 ≤ y then i else Fin.rev i

theorem seamBranch_sign (i : Fin 2) (y : ℝ) :
    strandSign (seamBranch i y) * strandSign i * |y| = y := by
  by_cases hy : 0 ≤ y
  · fin_cases i <;> simp [seamBranch, hy, strandSign, abs_of_nonneg hy]
  · have hy' : y < 0 := not_le.mp hy
    fin_cases i <;> simp [seamBranch, hy, strandSign, abs_of_neg hy']

theorem seamBranch_opposite (i : Fin 2) (y : ℝ) (hy : y ≠ 0) :
    seamBranch i (-y) = Fin.rev (seamBranch i y) := by
  by_cases hp : 0 < y
  · have h0 : 0 ≤ y := hp.le
    have hn : ¬0 ≤ -y := by linarith
    simp [seamBranch, h0, hn]
  · have hn : ¬0 ≤ y := by
      intro h
      apply hy
      linarith
    have h0 : 0 ≤ -y := by linarith
    simp [seamBranch, hn, h0]

/-- Literal equality with the original projected strands on full outer collars. -/
theorem actualCap_original_strand_collar (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) (hout : targetRadius m q.2 ≤ |y|) :
    actualCap m q i y = PlanarLift.projection
      (physicalTranslation m q.1 + strand (fullPhase m) (seamBranch i y)
        (actualInverse m q.2 (actualCapArgument m q i y))) := by
  have hc : cosineCoordinate m (actualInverse m q.2 (actualCapArgument m q i y)) =
      strandSign i * |y| := by
    rw [cosineCoordinate_actualInverse, safeClamp_identity _ (targetRadius_pos m q.2) _
      (actualCapArgument_small m q i y hy), actualCapArgument,
      capGap_outside _ _ (targetRadius_pos m q.2) y hout]
  have hphase : strandSign (seamBranch i y) *
      cosineCoordinate m (actualInverse m q.2 (actualCapArgument m q i y)) = y := by
    rw [hc]
    simpa only [mul_assoc] using seamBranch_sign i y
  ext j
  fin_cases j
  · rfl
  · change physicalTranslation m q.1 1 + y = physicalTranslation m q.1 1 +
      strandSign (seamBranch i y) * cosineCoordinate m (actualInverse m q.2 (actualCapArgument m q i y))
    rw [hphase]

/-- Exact existing source Circle point corresponding to an old strand collar of a cap. -/
def seamSourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) : Circle :=
  Circle.exp (2 * Real.pi / period m * traversalClock m
    (physicalBoxTraversal q.1 (seamBranch i y)) (actualInverse m q.2 (actualCapArgument m q i y)))

theorem actualDiagram_cap_collar (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) (hout : targetRadius m q.2 ≤ |y|) :
    (DoubleTwistDiagram.actualDiagram m).curve (seamSourcePoint m q i y) = actualCap m q i y := by
  change PlanarLift.projection (circleCurve m (seamSourcePoint m q i y)) = _
  rw [seamSourcePoint,
    TwistRibbon.circleCurve_boxRibbon_boundary m q.1 (seamBranch i y)
      (actualInverse m q.2 (actualCapArgument m q i y)) (actualInverse_box_bounds m q.2 _),
    TwistRibbon.boxRibbon_boundary]
  exact (actualCap_original_strand_collar m q i y hy hout).symm

/-- The actual single-clock vertical coordinate on a physical box traversal. -/
def boxClockY (m : ℕ) (p i : Fin 2) (t : ℝ) : ℝ :=
  physicalTranslation m p 1 + strandSign i * cosineCoordinate m
    (boxParameter m (physicalBoxTraversal p i) t)

theorem boxClockY_actual (m : ℕ) (p i : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (boxStart m (physicalBoxTraversal p i))
      (boxStart m (physicalBoxTraversal p i) + width m)) : rawCurve m t 1 = boxClockY m p i t := by
  rw [DoubleTwistEmbedding.rawCurve_box_source m _ t ht,
    physicalBoxTraversal_translation, physicalBoxTraversal_label]
  rfl

theorem boxClockY_hasDerivAt (m : ℕ) (p i : Fin 2) (s : ℝ) :
    HasDerivAt (boxClockY m p i)
      (strandSign i * (boxOrientation (physicalBoxTraversal p i) * deriv (cosineCoordinate m) s))
      (traversalClock m (physicalBoxTraversal p i) s) := by
  let b := physicalBoxTraversal p i
  let t := traversalClock m b s
  have hp : HasDerivAt (boxParameter m b) (boxOrientation b) t := by
    convert (((hasDerivAt_id t).sub_const (boxStart m b)).const_mul (boxOrientation b)).add_const
      (boxPhaseStart m b) using 1 <;> first | rfl | simp
  have hd := (((cosineCoordinate_smooth m).differentiable (by simp) s).hasDerivAt).scomp_of_eq t hp
    (traversalClock_parameter m b s).symm
  exact (hd.const_mul (strandSign i)).const_add (physicalTranslation m p 1)

/-- Actual upward/downward source direction; no external writhe convention is used. -/
def capSourceDirection (m : ℕ) (q : CrossingIndex m) : ℝ :=
  (2 * Real.pi * (2 * ((q.2.val % 2 : ℕ) : ℝ) - 1)) * if q.1 = 0 then 1 else -1

theorem capSourceDirection_ne_zero (m : ℕ) (q : CrossingIndex m) : capSourceDirection m q ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (parityFactor_ne_zero q.2.val)
  · split_ifs <;> norm_num

/-- The cap y direction agrees with the actual oriented source derivative on both old branches. -/
theorem capSourceDirection_clockY_pos (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (s : ℝ)
    (hs : s ∈ (cosineChart m q.2).source) :
    0 < capSourceDirection m q *
      (strandSign i * (boxOrientation (physicalBoxTraversal q.1 i) * deriv (cosineCoordinate m) s)) := by
  have h := cosineChart_source_orientation m q.2 s hs
  rcases q with ⟨p, k⟩
  fin_cases p <;> fin_cases i <;>
    norm_num [capSourceDirection, strandSign, boxOrientation, physicalBoxTraversal]
  all_goals nlinarith [h]

/-- Actual caps with the parameter direction chosen from the literal source clocks. -/
def orientedActualCap (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ) : Plane :=
  actualCap m q i (capSourceDirection m q * t)

theorem orientedActualCap_smooth (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    ContDiff ℝ ∞ (orientedActualCap m q i) :=
  (actualCap_smooth m q i).comp (contDiff_const.mul contDiff_id)

theorem orientedActualCap_y_hasDerivAt (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => orientedActualCap m q i u 1) (capSourceDirection m q) t := by
  simpa [orientedActualCap, actualCap] using! ((hasDerivAt_id t).const_mul (capSourceDirection m q)).const_add
    (physicalTranslation m q.1 1)

/-- Exact original-diagram collar equality for the genuinely oriented local cap. -/
theorem orientedActualCap_diagram_collar (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ)
    (ht : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    (DoubleTwistDiagram.actualDiagram m).curve
      (seamSourcePoint m q i (capSourceDirection m q * t)) = orientedActualCap m q i t :=
  actualDiagram_cap_collar m q i _ ht hout

/-- Opposite ends of a cap attach to the actual paired upper/lower branches. -/
theorem orientedActualCap_seamBranch_opposite (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ)
    (ht : t ≠ 0) : seamBranch i (capSourceDirection m q * (-t)) =
      Fin.rev (seamBranch i (capSourceDirection m q * t)) := by
  rw [mul_neg]
  exact seamBranch_opposite i _ (mul_ne_zero (capSourceDirection_ne_zero m q) ht)

/-- The source-directed cap is itself a genuine smooth embedding, with the actual y tangent. -/
theorem orientedActualCap_isEmbedding (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    IsEmbedding (orientedActualCap m q i) := by
  apply Function.LeftInverse.isEmbedding
    (f := fun p : Plane => (p 1 - physicalTranslation m q.1 1) / capSourceDirection m q)
    (g := orientedActualCap m q i)
  · intro t
    simp [orientedActualCap, actualCap, capSourceDirection_ne_zero m q]
  · exact ((continuous_apply 1).sub continuous_const).div_const _
  · exact (orientedActualCap_smooth m q i).continuous

theorem orientedActualCap_hasDerivAt (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ) :
    HasDerivAt (orientedActualCap m q i)
      (capSourceDirection m q • actualCapVelocity m q i (capSourceDirection m q * t)) t := by
  simpa only [orientedActualCap, mul_one] using!
    (actualCap_hasDerivAt m q i (capSourceDirection m q * t)).scomp t
      ((hasDerivAt_id t).const_mul (capSourceDirection m q))

theorem orientedActualCap_fderiv_injective (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ) :
    Injective (fderiv ℝ (orientedActualCap m q i) t) := by
  intro u v huv
  rw [(orientedActualCap_hasDerivAt m q i t).hasFDerivAt.fderiv] at huv
  have h1 := congrFun huv 1
  have hc : u * capSourceDirection m q = v * capSourceDirection m q := by
    simpa [actualCapVelocity, ContinuousLinearMap.toSpanSingleton_apply] using h1
  exact mul_right_cancel₀ (capSourceDirection_ne_zero m q) hc

theorem orientedActualCap_isSmoothEmbedding (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (orientedActualCap m q i) := by
  refine ⟨?_, orientedActualCap_isEmbedding m q i⟩
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro t
  exact isImmersionAt_of_injective_fderiv (orientedActualCap_smooth m q i) t
    (orientedActualCap_fderiv_injective m q i t)

theorem orientedActualCap_local_union_injective (m : ℕ) (q : CrossingIndex m) :
    InjOn (fun p : Fin 2 × ℝ => orientedActualCap m q p.1 p.2)
      {p | |capSourceDirection m q * p.2| < 2 * targetRadius m q.2} := by
  rintro ⟨i, t⟩ ht ⟨j, u⟩ hu h
  have hp : (i, capSourceDirection m q * t) = (j, capSourceDirection m q * u) :=
    actualCap_local_union_injective m q ht hu h
  have hij := congrArg Prod.fst hp
  have htu := congrArg Prod.snd hp
  exact Prod.ext hij (mul_left_cancel₀ (capSourceDirection_ne_zero m q) htu)

/-- Literal quarter rectangles centered at the actual physical crossing locations. -/
def crossingRectangle (m : ℕ) (q : CrossingIndex m) : Set Plane :=
  {p | |p 0 - crossingLocation m q 0| < 1 / 4 ∧ |p 1 - crossingLocation m q 1| < 1 / 4}

theorem actualCap_mem_crossingRectangle (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) : actualCap m q i y ∈ crossingRectangle m q := by
  have hx := cosineChart_source_range m q.2 (actualInverse_mem_source m q.2 (actualCapArgument m q i y))
  change |physicalTranslation m q.1 0 + actualInverse m q.2 (actualCapArgument m q i y) -
      (physicalTranslation m q.1 0 + rootParameter m q.2)| < 1 / 4 ∧
    |physicalTranslation m q.1 1 + y - physicalTranslation m q.1 1| < 1 / 4
  constructor
  · apply abs_lt.mpr
    constructor <;> linarith [hx.1, hx.2]
  · rw [add_sub_cancel_left]
    linarith [targetRadius_le m q.2]

/-- Distinct actual crossing support rectangles are disjoint, by literal integer locations. -/
theorem crossingRectangle_disjoint (m : ℕ) (q r : CrossingIndex m) (hqr : q ≠ r) :
    Disjoint (crossingRectangle m q) (crossingRectangle m r) := by
  apply Set.disjoint_left.mpr
  intro z hzq hzr
  rcases abs_lt.mp hzq.1 with ⟨hq0l, hq0r⟩
  rcases abs_lt.mp hzq.2 with ⟨hq1l, hq1r⟩
  rcases abs_lt.mp hzr.1 with ⟨hr0l, hr0r⟩
  rcases abs_lt.mp hzr.2 with ⟨hr1l, hr1r⟩
  rcases q with ⟨p, k⟩
  rcases r with ⟨b, j⟩
  fin_cases p <;> fin_cases b <;>
    norm_num [crossingLocation, physicalTranslation, rootParameter] at hq0l hq0r hq1l hq1r hr0l hr0r hr1l hr1r
  all_goals first
    | linarith
    | have hkj : k.val < j.val + 1 := by
        exact_mod_cast (show (k.val : ℝ) < (j.val : ℝ) + 1 by linarith)
      have hjk : j.val < k.val + 1 := by
        exact_mod_cast (show (j.val : ℝ) < (k.val : ℝ) + 1 by linarith)
      have he : k = j := Fin.ext (by omega)
      subst j
      exact hqr rfl

/-- Caps from different actual crossings have no mutual image collisions in their surgery windows. -/
theorem actualCaps_distinct_crossings_ne (m : ℕ) (q r : CrossingIndex m) (hqr : q ≠ r)
    (i j : Fin 2) (y z : ℝ) (hy : |y| < 2 * targetRadius m q.2)
    (hz : |z| < 2 * targetRadius m r.2) : actualCap m q i y ≠ actualCap m r j z := by
  intro h
  have hq := actualCap_mem_crossingRectangle m q i y hy
  have hr := actualCap_mem_crossingRectangle m r j z hz
  rw [h] at hq
  exact Set.disjoint_left.mp (crossingRectangle_disjoint m q r hqr) hq hr

/-- The actual crossing point itself is removed from both local cap images. -/
theorem actualCap_avoids_crossingLocation (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) : actualCap m q i y ≠ crossingLocation m q := by
  intro h
  have hc := actualCap_cosine m q i y hy
  rw [h] at hc
  change cosineCoordinate m (physicalTranslation m q.1 0 + rootParameter m q.2 -
    physicalTranslation m q.1 0) = actualCapArgument m q i y at hc
  rw [add_sub_cancel_left, cosineCoordinate_root] at hc
  have ha := actualCapArgument_abs m q i y
  rw [← hc, abs_zero] at ha
  have hp := capGap_pos (targetRadius m q.2) (targetRadius m q.2 / 2)
    (by linarith [targetRadius_pos m q.2]) y
  linarith

end KnotHolonomy.Geometry.OrientedCrossingSmoothing
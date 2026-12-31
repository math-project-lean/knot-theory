import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroClosedHalfHasItsActualC2EvenExtension

#eval IO.eprintln "B1032:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev heightL : X →L[ℝ] ℝ := EuclideanSpace.proj n
private abbrev height (x : X) : ℝ := x n
private abbrev P : Set X := {x | 0 ≤ height x}
private abbrev M : Set X := {x | height x ≤ 0}
private abbrev sign (i : Fin 4) : ℝ := if i = n then -1 else 1
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderiv ℝ f x (b i)
private abbrev dP (f : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderivWithin ℝ f P x (b i)
private def reflectL : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (2 : ℝ) • heightL.smulRight (b n)

private abbrev R (x : X) : X := reflectL x

private abbrev extend (η : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if x ∈ P then f x else η * f (R x)

private theorem height_inner (x : X) : inner ℝ x (b n) = height x := by
  simp only [S4StereographicMetric.basis, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]

private theorem reflect_value (x : X) : R x = x - (2 * height x) • b n := by
  change x - (2 : ℝ) • (height x • b n) = _
  rw [smul_smul]

private theorem reflect_height (x : X) : height (R x) = -height x := by
  have h := OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.1 x
  simpa only [height_inner, ← reflect_value] using h.2

private theorem reflect_coord (x : X) (i : Fin 4) : R x i = sign i * x i := by
  rw [reflect_value]
  change x i - (2 * height x) * b n i = _
  by_cases hi : i = n
  · subst i
    simp [sign, S4StereographicMetric.basis, EuclideanSpace.single, height]
    ring
  · simp [sign, hi, S4StereographicMetric.basis, EuclideanSpace.single]

private theorem sign_sq (i : Fin 4) : sign i * sign i = 1 := by
  by_cases h : i = n <;> simp [sign, h]

private theorem reflect_norm (x : X) : ‖R x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (R x i) ^ 2 = (x i) ^ 2
  rw [reflect_coord, mul_pow, pow_two (sign i), sign_sq, one_mul]

private theorem reflect_basis (i : Fin 4) : R (b i) = sign i • b i := by
  ext j
  rw [reflect_coord]
  change sign j * (b i j) = sign i * (b i j)
  by_cases hj : i = j
  · subst j
    rfl
  · simp [S4StereographicMetric.basis, EuclideanSpace.single, Ne.symm hj]

private theorem reflect_fixes_plane {x : X} (hx : height x = 0) : R x = x := by
  rw [reflect_value, hx, mul_zero, zero_smul, sub_zero]

private theorem height_basis (i : Fin 4) : height (b i) = if i = n then 1 else 0 := by
  change (EuclideanSpace.single i (1 : ℝ)) n = _
  by_cases hi : i = n
  · subst i
    simp
  · simp [hi, Ne.symm hi]

private theorem closed_P : IsClosed P := isClosed_le continuous_const heightL.continuous

private theorem closed_M : IsClosed M := isClosed_le heightL.continuous continuous_const

private theorem halves_cover : P ∪ M = (univ : Set X) := by
  ext x
  exact ⟨fun _ => trivial, fun _ => le_total 0 (height x)⟩

private theorem convex_P : Convex ℝ P := (convex_Ici (0 : ℝ)).linear_preimage heightL.toLinearMap

private theorem inside_P : {x : X | 0 < height x} ⊆ interior P :=
  interior_maximal (fun x hx => (show 0 < height x from hx).le)
    (isOpen_lt continuous_const heightL.continuous)

private theorem interior_P_nonempty : (interior P).Nonempty :=
  ⟨b n, inside_P (show 0 < height (b n) by rw [height_basis]; simp)⟩

private theorem unique_P : UniqueDiffOn ℝ P := uniqueDiffOn_convex convex_P interior_P_nonempty

private theorem M_maps_P : MapsTo R M P := by
  intro x hx
  change height x ≤ 0 at hx
  change 0 ≤ height (R x)
  rw [reflect_height]
  linarith

private theorem extend_P (η : ℝ) (f : X → ℝ) : EqOn (extend η f) f P := by
  intro x hx
  simp [extend, hx]

private theorem extend_M (η : ℝ) (f : X → ℝ)
    (hVal : ∀ x, height x = 0 → η * f x = f x) :
    EqOn (extend η f) (fun x => η * f (R x)) M := by
  intro x hx
  by_cases hp : x ∈ P
  · have hz : height x = 0 := le_antisymm hx hp
    simpa only [extend_P η f hp, reflect_fixes_plane hz] using (hVal x hz).symm
  · simp [extend, hp]

private theorem basis_sum (x : X) : (∑ i : Fin 4, x i • b i) = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private theorem basis_ext {L K : X →L[ℝ] ℝ} (h : ∀ i, L (b i) = K (b i)) : L = K := by
  apply ContinuousLinearMap.ext
  intro x
  calc
    L x = L (∑ i : Fin 4, x i • b i) := congrArg L (basis_sum x).symm
    _ = K (∑ i : Fin 4, x i • b i) := by simp only [map_sum, map_smul, h]
    _ = K x := congrArg K (basis_sum x)

private theorem derivative_piece_basis (η : ℝ) (f : X → ℝ) (x : X) (i : Fin 4) :
    (η • ((fderivWithin ℝ f P (R x)).comp reflectL)) (b i) =
      η * (sign i * dP f i (R x)) := by
  change η * (fderivWithin ℝ f P (R x)) (R (b i)) = _
  rw [reflect_basis, map_smul]
  rfl

#eval IO.eprintln "B1032:ORIGINAL_REFLECTION_AND_HALVES:NOT_PASS"

private theorem c1_reflection (η : ℝ) (f : X → ℝ) (hf : ContDiffOn ℝ 1 f P)
    (hVal : ∀ x, height x = 0 → η * f x = f x)
    (hJet : ∀ x, height x = 0 → ∀ i, η * (sign i * dP f i x) = dP f i x) :
    ContDiff ℝ 1 (extend η f) ∧
      ∀ i, d (extend η f) i = extend (η * sign i) (dP f i) := by
  let pos := fderivWithin ℝ f P
  let neg := fun x : X => η • ((pos (R x)).comp reflectL)
  let slope := fun x : X => if x ∈ P then pos x else neg x
  have hAgree (x : X) (hz : height x = 0) : neg x = pos x := by
    apply basis_ext
    intro i
    change (η • ((fderivWithin ℝ f P (R x)).comp reflectL)) (b i) = dP f i x
    rw [derivative_piece_basis, reflect_fixes_plane hz]
    exact hJet x hz i
  have hPosSlope : EqOn slope pos P := by
    intro x hx
    exact ite_eq_left hx
  have hNegSlope : EqOn slope neg M := by
    intro x hx
    by_cases hp : x ∈ P
    · change (if x ∈ P then pos x else neg x) = neg x
      rw [ite_eq_left hp]
      exact (hAgree x (le_antisymm hx hp)).symm
    · exact ite_eq_right hp
  have hDiff := hf.differentiableOn (by norm_num)
  have hPder (x : X) (hx : x ∈ P) :
      HasFDerivWithinAt (extend η f) (slope x) P x := by
    rw [hPosSlope hx]
    exact (hDiff x hx).hasFDerivWithinAt.congr' (extend_P η f) hx
  have hMder (x : X) (hx : x ∈ M) :
      HasFDerivWithinAt (extend η f) (slope x) M x := by
    rw [hNegSlope hx]
    have hR : HasFDerivWithinAt R reflectL M x := reflectL.hasFDerivWithinAt
    have hc := ((hDiff (R x) (M_maps_P hx)).hasFDerivWithinAt.comp x hR M_maps_P).const_smul η
    exact hc.congr' (extend_M η f hVal) hx
  have hDer (x : X) : HasFDerivAt (extend η f) (slope x) x := by
    by_cases hp : x ∈ P
    · by_cases hm : x ∈ M
      · have h := (hPder x hp).union (hMder x hm)
        rw [halves_cover, hasFDerivWithinAt_univ] at h
        exact h
      · have hStrict : 0 < height x := lt_of_not_ge hm
        have hNear : {y : X | 0 < height y} ∈ 𝓝 x :=
          (isOpen_lt continuous_const heightL.continuous).mem_nhds hStrict
        exact (hPder x hp).hasFDerivAt
          (mem_of_superset hNear fun y hy => (show 0 < height y from hy).le)
    · have hStrict : height x < 0 := lt_of_not_ge hp
      have hNear : {y : X | height y < 0} ∈ 𝓝 x :=
        (isOpen_lt heightL.continuous continuous_const).mem_nhds hStrict
      exact (hMder x hStrict.le).hasFDerivAt
        (mem_of_superset hNear fun y hy => (show height y < 0 from hy).le)
  have hPosCont : ContinuousOn pos P := by
    exact hf.continuousOn_fderivWithin unique_P le_rfl
  have hNegCont : ContinuousOn neg M :=
    ((hPosCont.comp reflectL.continuous.continuousOn M_maps_P).clm_comp continuousOn_const).const_smul η
  have hSlope : Continuous slope := by
    rw [← continuousOn_univ, ← halves_cover]
    exact (hPosCont.congr hPosSlope).union_of_isClosed
      (hNegCont.congr hNegSlope) closed_P closed_M
  have hFDeriv : fderiv ℝ (extend η f) = slope := funext fun x => (hDer x).fderiv
  constructor
  · apply contDiff_one_iff_fderiv.mpr
    exact ⟨fun x => (hDer x).differentiableAt, hFDeriv.symm ▸ hSlope⟩
  · intro i
    funext x
    change (fderiv ℝ (extend η f) x) (b i) = _
    rw [hFDeriv]
    by_cases hx : x ∈ P
    · rw [hPosSlope hx, extend_P _ _ hx]
    · have hz : height x < 0 := lt_of_not_ge hx
      have hm : x ∈ M := hz.le
      rw [hNegSlope hm]
      change (η • ((fderivWithin ℝ f P (R x)).comp reflectL)) (b i) = _
      rw [derivative_piece_basis]
      simp [extend, hx]

#eval IO.eprintln "B1032:ONE_DERIVATIVE_GLUES_ON_THE_PLANE:NOT_PASS"


private theorem height_line (x : X) (r : ℝ) (i : Fin 4) :
    height (x + r • b i) = height x + r * height (b i) := by
  change heightL (x + r • b i) = heightL x + r * heightL (b i)
  rw [map_add, map_smul]
  rfl

private theorem in_closure_interior_P {x : X} (hx : x ∈ P) : x ∈ closure (interior P) := by
  have hp : 0 ≤ height x := hx
  have hLarge : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hSmall : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLarge
  have hConst (y : X) : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
  have hLim : Tendsto (fun k : ℕ => x + ((k : ℝ) + 1)⁻¹ • b n) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hConst x).add (hSmall.smul (hConst (b n)))
  apply mem_closure_of_tendsto hLim
  refine Eventually.of_forall fun k => inside_P ?_
  change 0 < height (x + ((k : ℝ) + 1)⁻¹ • b n)
  rw [height_line, height_basis, ite_eq_left rfl, mul_one]
  exact add_pos_of_nonneg_of_pos hp (by positivity)

private theorem first_component_c1 {u : X → ℝ} (hu : ContDiffOn ℝ 2 u P) (i : Fin 4) :
    ContDiffOn ℝ 1 (dP u i) P :=
  (hu.fderivWithin unique_P (by norm_num)).clm_apply contDiffOn_const

private theorem tangent_of_zero_normal {u : X → ℝ} (hu : ContDiffOn ℝ 2 u P)
    (hz : ∀ x, height x = 0 → dP u n x = 0) {x : X} (hx : height x = 0)
    {i : Fin 4} (hi : i ≠ n) : dP (dP u n) i x = 0 := by
  let line := fun r : ℝ => x + r • b i
  have hHeight (r : ℝ) : height (line r) = 0 := by
    change height (x + r • b i) = 0
    rw [height_line, hx, height_basis, ite_eq_right hi, mul_zero, add_zero]
  have hzero : line 0 = x := by simp [line]
  have hline : HasDerivAt line (b i) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add x
  have ht : HasFDerivWithinAt (dP u n) (fderivWithin ℝ (dP u n) P x) P (line 0) := by
    rw [hzero]
    exact ((first_component_c1 hu n).differentiableOn (by norm_num) x
      (show x ∈ P from hx.symm.le)).hasFDerivWithinAt
  have h := ht.comp_hasDerivAt 0 hline (Eventually.of_forall fun r =>
    (show line r ∈ P from (hHeight r).symm.le))
  have heq : dP u n ∘ line = fun _ : ℝ => 0 :=
    funext fun r => hz (line r) (hHeight r)
  rw [heq] at h
  change fderivWithin ℝ (dP u n) P x (b i) = 0
  rw [← h.deriv, deriv_const]

private theorem second_component {u : X → ℝ} (hu : ContDiffOn ℝ 2 u P)
    {x : X} (hx : x ∈ P) (i j : Fin 4) :
    dP (dP u i) j x = fderivWithin ℝ (fderivWithin ℝ u P) P x (b j) (b i) := by
  let eval := ContinuousLinearMap.apply ℝ ℝ (b i)
  have hf := (hu.fderivWithin (m := 1) unique_P (by norm_num)).differentiableOn
    (by norm_num) x hx
  have h := eval.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b j)) (h.fderivWithin (unique_P x hx))

private theorem mixed_components_agree {u : X → ℝ} (hu : ContDiffOn ℝ 2 u P)
    {x : X} (hx : x ∈ P) (i j : Fin 4) : dP (dP u i) j x = dP (dP u j) i x := by
  have hSym := (hu x hx).isSymmSndFDerivWithinAt (by simp) unique_P (in_closure_interior_P hx) hx
  rw [second_component hu hx, second_component hu hx]
  exact hSym.eq (b j) (b i)

#eval IO.eprintln "B1032:WITHIN_HESSIAN_AT_THE_PLANE:NOT_PASS"

private theorem c2_from_components {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (h : ∀ i, ContDiff ℝ 1 (d f i)) : ContDiff ℝ 2 f := by
  have hCompose : fderiv ℝ f = (∑ i : Fin 4, fun x : X => d f i x • EuclideanSpace.proj i) := by
    funext x
    apply basis_ext
    intro i
    rw [Finset.sum_apply, sum_apply]
    have hCoord (j : Fin 4) : EuclideanSpace.proj j (b i) = if j = i then 1 else 0 := by
      change (EuclideanSpace.single i (1 : ℝ)) j = _
      simp
    simp [smul_apply, hCoord, smul_eq_mul, mul_ite, d]
  have hFDeriv : ContDiff ℝ 1 (fderiv ℝ f) := by
    rw [hCompose]
    exact ContDiff.sum (s := Finset.univ)
      (f := fun i : Fin 4 => fun x : X => d f i x • EuclideanSpace.proj i)
      fun i _ => (h i).smul (contDiff_const : ContDiff ℝ 1 (fun _ : X => EuclideanSpace.proj i))
  have h2 : ContDiff ℝ (1 + 1) f :=
    contDiff_succ_iff_fderiv.mpr ⟨hf.differentiable (by norm_num), by simp, hFDeriv⟩
  have hOrder : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  rwa [hOrder] at h2

private theorem compact_support_by_reflection (u : X → ℝ) {r : ℝ}
    (hBall : tsupport (P.indicator u) ⊆ Metric.ball (0 : X) r) :
    HasCompactSupport (extend 1 u) ∧ tsupport (extend 1 u) ⊆ Metric.ball (0 : X) r := by
  let f := P.indicator u
  have hAll : tsupport (extend 1 u) ⊆ tsupport f ∪ R ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).union ((isClosed_tsupport f).preimage reflectL.continuous))
    intro x hx
    by_cases hp : x ∈ P
    · left
      apply subset_closure
      change f x ≠ 0
      rw [show f x = u x by exact indicator_of_mem hp _]
      change extend 1 u x ≠ 0 at hx
      rwa [extend_P _ _ hp] at hx
    · right
      change R x ∈ tsupport f
      apply subset_closure
      change f (R x) ≠ 0
      have hn : height x < 0 := lt_of_not_ge hp
      have hp' : R x ∈ P := M_maps_P (show x ∈ M from hn.le)
      rw [show f (R x) = u (R x) by exact indicator_of_mem hp' _]
      change extend 1 u x ≠ 0 at hx
      simpa [extend, hp] using hx
  have hBound : tsupport (extend 1 u) ⊆ Metric.ball (0 : X) r := by
    intro x hx
    rcases hAll hx with hx | hx
    · exact hBall hx
    · have h' := hBall hx
      rwa [Metric.mem_ball, dist_zero_right, reflect_norm, ← dist_zero_right, ← Metric.mem_ball] at h'
  exact ⟨(isCompact_closedBall (0 : X) r).of_isClosed_subset (isClosed_tsupport _)
    (hBound.trans Metric.ball_subset_closedBall), hBound⟩

#eval IO.eprintln "B1032:LITERAL_SUPPORT_IN_THE_SAME_BALL:NOT_PASS"


theorem original_homogeneous_normal_closed_half_extends_with_its_literal_two_jets :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let P : Set E4 := {x | 0 ≤ t x};
  let R := fun x : E4 => x - (2 * t x) • b n;
  let s := fun i : Fin 4 => if i = n then (-1 : ℝ) else 1;
  let E := fun (η : ℝ) (f : E4 → ℝ) (x : E4) =>
    if x ∈ P then f x else η * f (R x);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let dP := fun (v : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ v P x (b i);
  ∀ (u : E4 → ℝ), ContDiffOn ℝ 2 u P →
    (∀ x, t x = 0 → dP u n x = 0) →
    ContDiff ℝ 2 (E 1 u) ∧
    EqOn (E 1 u) u P ∧
    (∀ i : Fin 4, d (E 1 u) i = E (s i) (dP u i)) ∧
    (∀ i j : Fin 4, d (d (E 1 u) i) j = E (s i * s j) (dP (dP u i) j)) ∧
    (∀ x, t x = 0 → d (E 1 u) n x = 0) ∧
    (∀ r : ℝ, 0 < r →
      tsupport (P.indicator u) ⊆ Metric.ball (0 : E4) r →
      HasCompactSupport (E 1 u) ∧ tsupport (E 1 u) ⊆ Metric.ball (0 : E4) r)
:= by
  dsimp only
  simp only [height_inner, ← reflect_value]
  intro u hu hNormal
  change ContDiffOn ℝ 2 u P at hu
  change ∀ x : X, height x = 0 → dP u n x = 0 at hNormal
  have hFirst := c1_reflection 1 u (hu.of_le (by norm_num)) (fun _ _ => one_mul _) (by
    intro x hx i
    by_cases hi : i = n
    · subst i
      rw [hNormal x hx, mul_zero, mul_zero]
    · simp [sign, hi])
  have hEach (i : Fin 4) : ContDiff ℝ 1 (extend (sign i) (dP u i)) ∧
      ∀ j : Fin 4, d (extend (sign i) (dP u i)) j =
        extend (sign i * sign j) (dP (dP u i) j) := by
    apply c1_reflection (sign i) (dP u i) (first_component_c1 hu i)
    · intro x hx
      by_cases hi : i = n
      · subst i
        rw [hNormal x hx, mul_zero]
      · simp [sign, hi]
    · intro x hx j
      by_cases hi : i = n
      · subst i
        by_cases hj : j = n
        · subst j
          simp [sign]
        · rw [tangent_of_zero_normal hu hNormal hx hj, mul_zero, mul_zero]
      · by_cases hj : j = n
        · subst j
          have hz := tangent_of_zero_normal hu hNormal hx hi
          rw [mixed_components_agree hu (show x ∈ P from hx.symm.le), hz, mul_zero, mul_zero]
        · simp [sign, hi, hj]
  have hFirstEq (i : Fin 4) : d (extend 1 u) i = extend (sign i) (dP u i) := by
    simpa only [one_mul] using hFirst.2 i
  have hC2 : ContDiff ℝ 2 (extend 1 u) :=
    c2_from_components hFirst.1 (fun i => by rw [hFirstEq i]; exact (hEach i).1)
  have hSecond (i j : Fin 4) :
      d (d (extend 1 u) i) j = extend (sign i * sign j) (dP (dP u i) j) := by
    rw [hFirstEq i]
    exact (hEach i).2 j
  refine ⟨hC2, extend_P 1 u, hFirstEq, hSecond, ?_, ?_⟩
  · intro x hx
    change d (extend 1 u) n x = 0
    rw [hFirstEq n, extend_P _ _ (show x ∈ P from hx.symm.le)]
    exact hNormal x hx
  · intro r _ hBall
    exact compact_support_by_reflection u hBall

#eval IO.eprintln "B1032:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroClosedHalfHasItsActualC2EvenExtension

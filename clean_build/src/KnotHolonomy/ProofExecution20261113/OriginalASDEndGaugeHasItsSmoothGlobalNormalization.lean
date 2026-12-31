import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators
  Matrix.Norms.Elementwise Pointwise

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization

private abbrev V := SU2Model
private abbrev X := ASDWeightedGauge.EndModel
private abbrev op := ASDAdjoint.FrobeniusEnd.toEnd V
private abbrev equiv := ASDAdjoint.FrobeniusEnd.operatorEquiv V
private abbrev ofOp := equiv.symm

private def determinantPair (v w : V) : ℂ := v 0 * w 1 - v 1 * w 0

private def OriginalSU2 (a : X) : Prop :=
  (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, determinantPair (op a v) (op a w) = determinantPair v w

private def endConj (U : V ≃L[ℂ] V) : X →ₗ[ℂ] X where
  toFun a := ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap))
  map_add' a b := by
    apply equiv.injective
    apply ContinuousLinearMap.ext
    intro v
    change U (op (a+b) (U.symm v)) = U (op a (U.symm v)) + U (op b (U.symm v))
    rw [← map_add]
    rfl
  map_smul' c a := by
    apply equiv.injective
    apply ContinuousLinearMap.ext
    intro v
    change U (op (c • a) (U.symm v)) = c • U (op a (U.symm v))
    rw [← map_smul]
    rfl

private theorem endConj_injective (U : V ≃L[ℂ] V) : Function.Injective (endConj U) := by
  intro a b hab
  apply equiv.injective
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun z : X => op z (U v)) hab
  have eval (z : X) : op (endConj U z) (U v) = U (op z v) := by
    change equiv (ofOp (U.toContinuousLinearMap.comp ((op z).comp U.symm.toContinuousLinearMap)))
      (U v) = _
    calc
      _ = (U.toContinuousLinearMap.comp ((op z).comp U.symm.toContinuousLinearMap)) (U v) :=
        congrArg (fun f : V →L[ℂ] V => f (U v)) (equiv.apply_symm_apply _)
      _ = _ := by
        change U (op z (U.symm (U v))) = U (op z v)
        rw [U.symm_apply_apply]
  rw [eval, eval] at h
  exact U.injective h

private theorem endConj_real_smul (U : V ≃L[ℂ] V) (r : ℝ) (a : X) :
    endConj U (r • a) = r • endConj U a :=
  map_smul (endConj U) (r : ℂ) a

/-- Equivariance of the parent projection and its unit normalization detects the same radius. -/
private theorem projection_radius_invariant (P : X →L[ℝ] X) (retract : X → X)
    (hRet : ∀ a, retract a = ‖P a‖⁻¹ • P a)
    (U : V ≃L[ℂ] V) (a : X)
    (h : P (endConj U a) = endConj U (P a) ∧
      retract (endConj U a) = endConj U (retract a)) :
    ‖P (endConj U a)‖ = ‖P a‖ := by
  by_cases ha : P a = 0
  · rw [h.1, ha, map_zero]
  have hn : endConj U (P a) ≠ 0 := by
    intro hz
    exact ha (endConj_injective U (hz.trans (map_zero (endConj U)).symm))
  have hs := h.2
  rw [hRet, hRet, endConj_real_smul, ← h.1] at hs
  have hPc : P (endConj U a) ≠ 0 := by rw [h.1]; exact hn
  apply inv_injective
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hPc)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    using congrArg norm hs

private def cutoff : ContDiffBump (0 : ℝ) where
  rIn := 1 / 64
  rOut := 1 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem cutoff_one (s : ℝ) (h : |s| ≤ 1/64) : cutoff s = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using h)

private theorem cutoff_zero (s : ℝ) (h : 1/16 ≤ s) : cutoff s = 0 :=
  cutoff.zero_of_le_dist (by
    simpa [Real.dist_eq, cutoff] using h.trans (le_abs_self s))

section Radial

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private def radialSquare (z : Y) : ℝ := ‖z‖ ^ 2 + cutoff (‖z‖ ^ 2)

private def smoothRadial (z : Y) : Y := (Real.sqrt (radialSquare z))⁻¹ • z

omit [InnerProductSpace ℝ Y] in
private theorem radialSquare_pos (z : Y) : 0 < radialSquare z := by
  unfold radialSquare
  by_cases hz : z = 0
  · subst z
    simp [cutoff_one 0 (by norm_num)]
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hz) _) cutoff.nonneg

private theorem smoothRadial_smooth : ContDiff ℝ ∞ (smoothRadial : Y → Y) := by
  have hs : ContDiff ℝ ∞ (fun z : Y => ‖z‖ ^ 2) :=
    (contDiff_id : ContDiff ℝ ∞ (id : Y → Y)).norm_sq ℝ
  have hsum : ContDiff ℝ ∞ (radialSquare : Y → ℝ) :=
    hs.add (cutoff.contDiff.comp hs)
  exact ((hsum.sqrt (fun z => (radialSquare_pos z).ne')).inv
    (fun z => (Real.sqrt_pos.2 (radialSquare_pos z)).ne')).smul contDiff_id

private theorem smoothRadial_norm_le (z : Y) : ‖smoothRadial z‖ ≤ 1 := by
  have hp := Real.sqrt_pos.2 (radialSquare_pos z)
  have hle : ‖z‖ ≤ Real.sqrt (radialSquare z) := by
    calc
      ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (radialSquare z) := Real.sqrt_le_sqrt (le_add_of_nonneg_right cutoff.nonneg)
  unfold smoothRadial
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul]
  exact (div_le_one hp).2 hle

private theorem smoothRadial_of_large (z : Y) (hz : (1/4 : ℝ) ≤ ‖z‖) :
    smoothRadial z = ‖z‖⁻¹ • z := by
  have hs : (1/16 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  simp [smoothRadial, radialSquare, cutoff_zero _ hs, Real.sqrt_sq (norm_nonneg _)]

private theorem smoothRadial_lipschitz_ball [FiniteDimensional ℝ Y] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : Y, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖smoothRadial a - smoothRadial b‖ ≤ K * ‖a - b‖ := by
  let B := Metric.closedBall (0 : Y) 1
  have hc : IsCompact B := isCompact_closedBall _ _
  have hd : Continuous (fun z : Y => ‖fderiv ℝ smoothRadial z‖) :=
    (smoothRadial_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨K, hK⟩ := hc.bddAbove_image hd.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun a b ha hb => ?_⟩
  have hbound : ∀ z ∈ B, ‖fderiv ℝ smoothRadial z‖ ≤ max K 0 := fun z hz =>
    (hK (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  exact (convex_closedBall (0 : Y) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (smoothRadial_smooth.differentiable (by simp)).differentiableAt)
    hbound (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hb)
    (by simpa [B, Metric.mem_closedBall, dist_zero_right] using ha)

end Radial

private theorem normalized_lipschitz (P : X →L[ℝ] X) (retract : X → X)
    (hP : ‖P‖ ≤ 1)
    (hRet : ∀ a, (1/4 : ℝ) ≤ ‖P a‖ → smoothRadial (P a) = retract a)
    (hLip : ∀ ε : ℝ, 0 < ε → ∀ a b : X, ε ≤ ‖P a‖ → ε ≤ ‖P b‖ →
      ‖retract a - retract b‖ ≤ (2/ε) * ‖a-b‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : X,
      ‖smoothRadial (P a) - smoothRadial (P b)‖ ≤ C * ‖a-b‖ := by
  obtain ⟨K, hK, hBall⟩ := smoothRadial_lipschitz_ball (Y := X)
  let C := max K 8
  have h8 : (8 : ℝ) ≤ C := le_max_right _ _
  have hcontract (a b : X) : ‖P a - P b‖ ≤ ‖a-b‖ := by
    rw [← map_sub]
    calc
      _ ≤ ‖P‖ * ‖a-b‖ := P.le_opNorm _
      _ ≤ ‖a-b‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (a-b))
  have hcross (a b : X) (ha : ‖P a‖ < 1/4) (hb : 1 < ‖P b‖) :
      ‖smoothRadial (P a) - smoothRadial (P b)‖ ≤ C * ‖a-b‖ := by
    have hn : ‖P b‖ - ‖P a‖ ≤ ‖a-b‖ :=
      (norm_sub_norm_le (P b) (P a)).trans (by
        simpa only [norm_sub_rev] using hcontract a b)
    have hdist : (3/4 : ℝ) ≤ ‖a-b‖ := by linarith
    calc
      _ ≤ ‖smoothRadial (P a)‖ + ‖smoothRadial (P b)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [smoothRadial_norm_le (P a), smoothRadial_norm_le (P b)]
      _ ≤ 8 * ‖a-b‖ := by linarith
      _ ≤ C * ‖a-b‖ := mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
  refine ⟨C, lt_of_lt_of_le (by norm_num) h8, fun a b => ?_⟩
  by_cases ha : (1/4 : ℝ) ≤ ‖P a‖
  · by_cases hb : (1/4 : ℝ) ≤ ‖P b‖
    · rw [hRet a ha, hRet b hb]
      exact (hLip (1/4) (by norm_num) a b ha hb).trans (by
        rw [show (2 / (1/4) : ℝ) = 8 by norm_num]
        exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _))
    · by_cases hA : ‖P a‖ ≤ 1
      · exact (hBall _ _ hA (by linarith)).trans
          ((mul_le_mul_of_nonneg_left (hcontract a b) hK).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      · simpa only [norm_sub_rev] using hcross b a (lt_of_not_ge hb) (lt_of_not_ge hA)
  · by_cases hB : ‖P b‖ ≤ 1
    · exact (hBall _ _ (by linarith) hB).trans
        ((mul_le_mul_of_nonneg_left (hcontract a b) hK).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    · exact hcross a b (lt_of_not_ge ha) (lt_of_not_ge hB)

section OrderedChain

variable {D Y Z ι : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def direction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (d : ι → D) (i : ι) (f : D → W) (x : D) : W :=
  fderiv ℝ f x (d i)

private def orderedJet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (d : ι → D) (word : List ι) (f : D → W) : D → W :=
  word.foldr (direction d) f

private def insertDirection (i : ι) (bs : List (List ι)) : List (List (List ι)) :=
  ([i] :: bs) :: List.ofFn (fun j : Fin bs.length => bs.modify j.val (List.cons i))

private def orderedPartitions (word : List ι) : List (List (List ι)) :=
  word.foldr (fun i terms => terms.flatMap (insertDirection i)) [[]]

private def blockTerm (d : ι → D) (R : Y → Z) (v : D → Y)
    (bs : List (List ι)) (x : D) : Z :=
  iteratedFDeriv ℝ bs.length R (v x) (fun k => orderedJet d (bs.get k) v x)

private theorem orderedJet_smooth (d : ι → D) (v : D → Y) (hv : ContDiff ℝ ∞ v)
    (word : List ι) : ContDiff ℝ ∞ (orderedJet d word v) := by
  induction word with
  | nil => exact hv
  | cons i word ih =>
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (orderedJet d word v) x (d i))
    exact (ih.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private theorem blockTerm_differentiable (d : ι → D) (R : Y → Z)
    (hR : ContDiff ℝ ∞ R) (v : D → Y) (hv : ContDiff ℝ ∞ v)
    (bs : List (List ι)) (x : D) : DifferentiableAt ℝ (blockTerm d R v bs) x := by
  let F := iteratedFDeriv ℝ bs.length R
  let g (k : Fin bs.length) := orderedJet d (bs.get k) v
  have hF : DifferentiableAt ℝ F (v x) :=
    (hR.differentiable_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl bs.length)).differentiableAt
  have hvx := (hv.differentiable (by simp)).differentiableAt (x := x)
  have hg (k : Fin bs.length) : DifferentiableAt ℝ (g k) x :=
    ((orderedJet_smooth d v hv (bs.get k)).differentiable (by simp)).differentiableAt
  exact ((hF.hasFDerivAt.comp x hvx.hasFDerivAt).continuousMultilinearMap_apply
    (fun k => (hg k).hasFDerivAt)).differentiableAt

private theorem blockTerm_insert (d : ι → D) (R : Y → Z) (v : D → Y)
    (i : ι) (bs : List (List ι)) (j : Fin bs.length) (x : D) :
    blockTerm d R v (bs.modify j.val (List.cons i)) x =
      iteratedFDeriv ℝ bs.length R (v x)
        (Function.update (fun k => orderedJet d (bs.get k) v x) j
          (direction d i (orderedJet d (bs.get j) v) x)) := by
  let b := bs.modify j.val (List.cons i)
  have hlen : b.length = bs.length := List.length_modify ..
  have hArgs (k : Fin b.length) :
      orderedJet d (b.get k) v x =
        Function.update (fun k => orderedJet d (bs.get k) v x) j
          (direction d i (orderedJet d (bs.get j) v) x) (Fin.cast hlen k) := by
    by_cases h : (k : ℕ) = (j : ℕ)
    · have hj : Fin.cast hlen k = j := Fin.ext h
      simp [b, List.get_eq_getElem, h, orderedJet, hj, direction]
    · have hj : Fin.cast hlen k ≠ j := fun e => h (congrArg Fin.val e)
      simp [b, List.get_eq_getElem, Ne.symm h, hj]
  change iteratedFDeriv ℝ b.length R (v x)
    (fun k => orderedJet d (b.get k) v x) = _
  simp_rw [hArgs]
  have cast_order (m n : ℕ) (h : m = n) (args : Fin n → Y) :
      iteratedFDeriv ℝ m R (v x) (args ∘ Fin.cast h) =
        iteratedFDeriv ℝ n R (v x) args := by
    cases h
    rfl
  exact cast_order _ _ hlen (Function.update (fun k => orderedJet d (bs.get k) v x) j
    (direction d i (orderedJet d (bs.get j) v) x))

/-- The derivative of a block term adds a singleton or differentiates exactly one slot. -/
private theorem direction_blockTerm (d : ι → D) (R : Y → Z) (hR : ContDiff ℝ ∞ R)
    (v : D → Y) (hv : ContDiff ℝ ∞ v) (i : ι) (bs : List (List ι)) (x : D) :
    direction d i (blockTerm d R v bs) x =
      ((insertDirection i bs).map (fun b => blockTerm d R v b x)).sum := by
  let F := iteratedFDeriv ℝ bs.length R
  let g (k : Fin bs.length) := orderedJet d (bs.get k) v
  have hF : DifferentiableAt ℝ F (v x) :=
    (hR.differentiable_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl bs.length)).differentiableAt
  have hvx := (hv.differentiable (by simp)).differentiableAt (x := x)
  have hg (k : Fin bs.length) : DifferentiableAt ℝ (g k) x :=
    ((orderedJet_smooth d v hv (bs.get k)).differentiable (by simp)).differentiableAt
  have hd := (hF.hasFDerivAt.comp x hvx.hasFDerivAt).continuousMultilinearMap_apply
    (fun k => (hg k).hasFDerivAt)
  change fderiv ℝ (fun y => ((F ∘ v) y) (fun k => g k y)) x (d i) = _
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, sum_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, insertDirection, List.map_cons,
    List.sum_cons, List.map_ofFn, List.sum_ofFn]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := R) (x := v x)
      (n := bs.length) (fun k => orderedJet d (([i] :: bs).get k) v x)).symm
  · apply Finset.sum_congr rfl
    intro j _
    exact (blockTerm_insert d R v i bs j x).symm

private theorem direction_list_sum {A : Type*} (d : ι → D) (i : ι) (f : A → D → Z)
    (L : List A) (x : D) (hf : ∀ a ∈ L, DifferentiableAt ℝ (f a) x) :
    direction d i (fun y => (L.map (fun a => f a y)).sum) x =
      (L.map (fun a => direction d i (f a) x)).sum := by
  induction L with
  | nil => simp [direction]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have hd := hf a (by simp)
    have hsum : DifferentiableAt ℝ (fun y => (L.map (fun b => f b y)).sum) x := by
      clear ih hf hd a
      induction L with
      | nil => exact differentiableAt_const 0
      | cons b L ih =>
        exact (htail b (by simp)).add (ih (fun c hc => htail c (List.mem_cons_of_mem b hc)))
    change fderiv ℝ (f a + fun y => (L.map (fun b => f b y)).sum) x (d i) = _
    rw [fderiv_add hd hsum, add_apply]
    exact congrArg (direction d i (f a) x + ·) (ih htail)

private theorem ordered_chain (d : ι → D) (R : Y → Z) (hR : ContDiff ℝ ∞ R)
    (v : D → Y) (hv : ContDiff ℝ ∞ v) (word : List ι) (x : D) :
    orderedJet d word (R ∘ v) x =
      ((orderedPartitions word).map (fun bs => blockTerm d R v bs x)).sum := by
  induction word generalizing x with
  | nil => simp [orderedJet, orderedPartitions, blockTerm, iteratedFDeriv_zero_apply]
  | cons i word ih =>
    change direction d i (orderedJet d word (R ∘ v)) x =
      (((orderedPartitions word).flatMap (insertDirection i)).map
        (fun bs => blockTerm d R v bs x)).sum
    have he := funext ih
    rw [he, direction_list_sum d i (blockTerm d R v) _ x
      (fun bs _ => blockTerm_differentiable d R hR v hv bs x)]
    simp only [direction_blockTerm d R hR v hv i, List.map_flatMap]
    clear he ih
    generalize orderedPartitions word = L
    induction L with
    | nil => rfl
    | cons bs L ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, ih]

end OrderedChain

/-- On a restricted measure, a fixed-point identity on Q is available a.e. whenever
the right-hand error has a measurable representative. Otherwise its extended norm is infinite. -/
private theorem normalized_error {D Y : Type*} [MeasurableSpace D]
    [NormedAddCommGroup Y] {Q : Set D} {μ : Measure D} {R : Y → Y} {f u : D → Y}
    {C : ℝ} (hC : 0 < C) (hR : Continuous R)
    (hf : AEStronglyMeasurable f (μ.restrict Q))
    (hfixed : ∀ x ∈ Q, R (u x) = u x)
    (hlip : ∀ a b, ‖R a - R b‖ ≤ C * ‖a-b‖) :
    eLpNorm (fun x => R (f x) - u x) 2 (μ.restrict Q) ≤
      ENNReal.ofReal C * eLpNorm (fun x => f x - u x) 2 (μ.restrict Q) := by
  by_cases hdiff : AEStronglyMeasurable (fun x => f x - u x) (μ.restrict Q)
  · have hu : AEStronglyMeasurable u (μ.restrict Q) := by
      convert hf.sub hdiff using 1
      ext x
      simp
    have hRu : AEStronglyMeasurable (R ∘ u) (μ.restrict Q) :=
      hR.comp_aestronglyMeasurable hu
    have hfixedAE : ∀ᵐ x ∂μ.restrict Q, R (u x) = u x :=
      (ae_restrict_iff₀ (hRu.nullMeasurableSet_eq_fun hu)).2
        (Eventually.of_forall hfixed)
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hR.comp_aestronglyMeasurable hf).sub hu) _ 2
    filter_upwards [hfixedAE] with x hx
    change ‖R (f x) - u x‖ ≤ C * ‖f x - u x‖
    simpa only [hx] using hlip (f x) (u x)
  · rw [eLpNorm_of_not_aestronglyMeasurable hdiff,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

private abbrev Chart := EuclideanSpace ℝ (Fin 4)
private abbrev coord (i : Fin 4) : Chart := EuclideanSpace.single i (1 : ℝ)

private theorem normalized_approximation (P : X →L[ℝ] X) (retract R : X → X)
    (hR : ContDiff ℝ ∞ R) {C : ℝ} (hC : 0 < C)
    (hLip : ∀ a b, ‖R a - R b‖ ≤ C * ‖a-b‖)
    (hLarge : ∀ a, (1/4 : ℝ) ≤ ‖P a‖ → R a = retract a ∧ OriginalSU2 (R a))
    (hFix : ∀ a, OriginalSU2 a → R a = a)
    (hNear : ∀ a b, OriginalSU2 b → ‖a-b‖ < 1/2 → (1/2 : ℝ) < ‖P a‖)
    (Q : Set Chart) (μ : Measure Chart) (u : Chart → X) (v : ℕ → Chart → X)
    (hu : ∀ x ∈ Q, OriginalSU2 (u x))
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hU : TendstoUniformlyOn v u atTop Q) :
    ∃ n₀ : ℕ,
      (∀ n, ContDiff ℝ ∞ (R ∘ v n)) ∧
      (∀ n ≥ n₀, ∀ x ∈ Q, R (v n x) = retract (v n x) ∧ OriginalSU2 (R (v n x))) ∧
      TendstoUniformlyOn (fun n => R ∘ v n) u atTop Q ∧
      ∀ n, eLpNorm (fun x => R (v n x) - u x) 2 (μ.restrict Q) ≤
        ENNReal.ofReal C * eLpNorm (fun x => v n x - u x) 2 (μ.restrict Q) := by
  have hfix (x : Chart) (hx : x ∈ Q) : R (u x) = u x := hFix (u x) (hu x hx)
  have hU' := Metric.tendstoUniformlyOn_iff.mp hU
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hU' (1/2) (by norm_num))
  refine ⟨n₀, fun n => hR.comp (hv n), ?_, ?_, fun n =>
    normalized_error hC hR.continuous (hv n).continuous.aestronglyMeasurable hfix hLip⟩
  · intro n hn x hx
    have hnear : ‖v n x - u x‖ < 1/2 := by
      simpa only [dist_comm (u x), dist_eq_norm] using hn₀ n hn x hx
    exact hLarge _ ((by norm_num : (1/4 : ℝ) ≤ 1/2).trans (hNear _ _ (hu x hx) hnear).le)
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hU' (ε / C) (div_pos hε hC)] with n hn x hx
    have hsmall : ‖v n x - u x‖ < ε / C := by
      simpa only [dist_comm (u x), dist_eq_norm] using hn x hx
    have hbound : ‖R (v n x) - u x‖ ≤ C * ‖v n x - u x‖ := by
      simpa only [hfix x hx] using hLip (v n x) (u x)
    have hstrict : C * ‖v n x - u x‖ < ε := by
      simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hsmall
    simpa only [Function.comp_apply, dist_comm (u x), dist_eq_norm] using
      hbound.trans_lt hstrict

set_option linter.unusedVariables false in
private def NormalizationContract : Prop :=
let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let mat := fun (a : X) (i j : Fin 2) => op a (EuclideanSpace.basisFun (Fin 2) ℂ j) i;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let OriginalSU2 := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let conj := fun (U : V ≃L[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap));
  let E := EuclideanSpace ℝ (Fin 4);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (v : E → X) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → X) => word.foldr δ v;
  let partitions := fun (word : List (Fin 4)) =>
    word.foldr (fun i terms => terms.flatMap fun (bs : List (List (Fin 4))) =>
      ([i] :: bs) :: List.ofFn (fun j : Fin bs.length => bs.modify j.val (List.cons i))) [[]];
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∃ (P : X →L[ℝ] X) (retract R : X → X) (χ : ℝ → ℝ) (C : ℝ),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, retract a = (‖P a‖)⁻¹ • P a) ∧
    ContDiff ℝ ∞ χ ∧
    (∀ s, 0 ≤ χ s) ∧
    (∀ s, |s| ≤ 1/64 → χ s = 1) ∧
    (∀ s, 1/16 ≤ s → χ s = 0) ∧
    (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
    ContDiff ℝ ∞ R ∧
    0 < C ∧
    (∀ a b, ‖R a - R b‖ ≤ C * ‖a - b‖) ∧
    (∀ a, ‖R a‖ ≤ 1) ∧
    (∀ a, (1/4 : ℝ) ≤ ‖P a‖ → R a = retract a ∧ OriginalSU2 (R a)) ∧
    (∀ a, OriginalSU2 a → R a = a) ∧
    (∀ (U : V ≃L[ℂ] V), OriginalSU2 (ofOp U.toContinuousLinearMap) →
      ∀ a, R (conj U a) = conj U (R a)) ∧
    (∀ (v : E → X), ContDiff ℝ ∞ v →
      ∀ (word : List (Fin 4)) (x : E),
        δword word (R ∘ v) x =
          ((partitions word).map (fun bs =>
            iteratedFDeriv ℝ bs.length R (v x) (fun j => δword (bs.get j) v x))).sum) ∧
    ∀ (Q : Set E) (μ : Measure E) (u : E → X) (v : ℕ → E → X),
      (∀ x ∈ Q, OriginalSU2 (u x)) →
      (∀ n, ContDiff ℝ ∞ (v n)) →
      TendstoUniformlyOn v u atTop Q →
      ∃ n₀ : ℕ,
        (∀ n, ContDiff ℝ ∞ (R ∘ v n)) ∧
        (∀ n ≥ n₀, ∀ x ∈ Q, R (v n x) = retract (v n x) ∧ OriginalSU2 (R (v n x))) ∧
        TendstoUniformlyOn (fun n => R ∘ v n) u atTop Q ∧
        ∀ n, eLpNorm (fun x => R (v n x) - u x) 2 (μ.restrict Q) ≤
          ENNReal.ofReal C * eLpNorm (fun x => v n x - u x) 2 (μ.restrict Q)

/-- The original end coefficients have a global smooth equivariant normalization,
with the ordered derivatives of the very same smooth approximation. -/
theorem the_same_original_end_gauge_has_its_global_smooth_normalization_and_ordered_chain :
    NormalizationContract := by
  have hParent :=
    OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction.the_original_end_frobenius_model_has_its_literal_smooth_equivariant_su2_retraction
  obtain ⟨P, retract, hFormula, _, _, hP, _, _, hRet, hSU, hOrig, hNear, hEquiv, _, hRetLip, _⟩ :=
    hParent
  let R : X → X := smoothRadial ∘ P
  have hLarge (a : X) (ha : (1/4 : ℝ) ≤ ‖P a‖) : R a = retract a := by
    change smoothRadial (P a) = retract a
    rw [smoothRadial_of_large (P a) ha, hRet a]
  obtain ⟨C, hC, hLip⟩ := normalized_lipschitz P retract hP hLarge hRetLip
  have hR : ContDiff ℝ ∞ R := smoothRadial_smooth.comp P.contDiff
  have hLargeSU (a : X) (ha : (1/4 : ℝ) ≤ ‖P a‖) : R a = retract a ∧ OriginalSU2 (R a) := by
    refine ⟨hLarge a ha, ?_⟩
    rw [hLarge a ha]
    exact hSU a (norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 1/4).trans_le ha)))
  have hFix (a : X) (ha : OriginalSU2 a) : R a = a := by
    obtain ⟨hNorm, hFixed, hRetracted⟩ := hOrig a ha
    refine (hLarge a ?_).trans hRetracted
    rw [hFixed, hNorm]
    norm_num
  have hConj (U : V ≃L[ℂ] V) (hU : OriginalSU2 (ofOp U.toContinuousLinearMap)) (a : X) :
      R (endConj U a) = endConj U (R a) := by
    have heq : P (endConj U a) = endConj U (P a) ∧
        retract (endConj U a) = endConj U (retract a) := hEquiv U hU a
    have hn := projection_radius_invariant P retract hRet U a heq
    change smoothRadial (P (endConj U a)) = endConj U (smoothRadial (P a))
    unfold smoothRadial radialSquare
    rw [endConj_real_smul, hn, heq.1]
  refine ⟨P, retract, R, cutoff, C, hFormula, hRet, cutoff.contDiff, cutoff.nonneg', cutoff_one,
    cutoff_zero, fun _ => rfl, hR, hC, hLip, fun a => smoothRadial_norm_le (P a),
    hLargeSU, hFix, hConj, ?_, normalized_approximation P retract R hR hC hLip hLargeSU hFix hNear⟩
  intro v hv word x
  exact ordered_chain coord R hR v hv word x

end KnotHolonomy.ProofExecution20261113.OriginalASDEndGaugeHasItsSmoothGlobalNormalization


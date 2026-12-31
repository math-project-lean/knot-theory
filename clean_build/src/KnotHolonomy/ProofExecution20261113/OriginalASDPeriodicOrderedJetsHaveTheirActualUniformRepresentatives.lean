import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives

private def OriginalUniformRepresentativeContract : Prop :=
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let cap := fun (n : ℕ) (k : Fin 4 → ℤ) => ∀ i : Fin 4, (k i).natAbs ≤ n;
  let δ := fun (i : Fin 4) (v : E → C) x => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : E → C) => word.foldr δ v;
  let Periodic := fun (v : E → C) => ∀ k : Fin 4 → ℤ, ∀ x, v (x + lattice k) = v x;
  let shortWords := Σ k : Fin 5, Fin k.val → Fin 4;
  let sobFour := fun (v : E → C) => ∑ a : shortWords,
    (eLpNorm (fun z : A => δword (List.ofFn a.2) v (physRead z)) 2 μ).toReal;
  ∃ C₀ > (0 : ℝ),
    (∀ (u : E → C), ContDiff ℝ ∞ u → Periodic u → ∀ x : E, ‖u x‖ ≤ C₀ * sobFour u) ∧
  ∀ (m : ℕ) (jets : List (Fin 4) → H),
    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
      ∀ v : E → C, ContDiff ℝ ∞ v → Periodic v →
        (∫ z : A, inner ℝ (jets (i :: word) z) (v (physRead z)) ∂μ) =
          -(∫ z : A, inner ℝ (jets word z) (δ i v (physRead z)) ∂μ)) →
    ∃ (v : ℕ → E → C) (approx : List (Fin 4) → ℕ → H),
      (∀ n, ContDiff ℝ ∞ (v n) ∧ Periodic (v n)) ∧
      (∀ word, word.length ≤ m → ∀ n,
        (fun z : A => approx word n z) =ᵐ[μ] fun z => δword word (v n) (physRead z)) ∧
      (∀ word, word.length ≤ m → ∀ n s k,
        F.repr (coeff s (approx word n)) k =
          if cap n k then F.repr (coeff s (jets word)) k else 0) ∧
      (∀ word, word.length ≤ m → Tendsto (approx word) atTop (nhds (jets word))) ∧
      ∃ (U : List (Fin 4) → E → C),
        (∀ word, word.length + 4 ≤ m →
          Continuous (U word) ∧ Periodic (U word) ∧
          ((fun z : A => U word (physRead z)) =ᵐ[μ] fun z => jets word z) ∧
          TendstoUniformly (fun n => δword word (v n)) (U word) atTop ∧
          ∀ x : E, ‖U word x‖ ≤ C₀ * ∑ a : shortWords, ‖jets (List.ofFn a.2 ++ word)‖) ∧
        ∀ word, word.length + 5 ≤ m → ∀ i : Fin 4, δ i (U word) = U (i :: word)

open private Phys Mode Color Torus torusVolume ScalarLp VectorLp FB physicalCoeff
  physicalCoeff_value physicalPeriod physicalRead latticePoint coordinateDir frequency
  phaseForm_apply physicalCharacter physicalCharacter_smooth physicalCharacter_periodic
  toUnitTorus modeBox mem_modeBox scalarCap_coeff physicalSeries vectorCore vectorCore_smooth
  vectorCore_periodic vectorCore_direction vectorCap vectorCap_value vectorCap_coefficient vectorCap_tendsto
  weak_deriv_fourier_coeff vectorCore_foldr
  from KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

open private closedBox_compact physicalRead_in_closed physicalRead_measurable
  periodic_integral_derivative_zero derivative_smooth derivative_periodic periodic_read_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance uniformTorusFiniteMeasure : IsFiniteMeasure torusVolume := by
  change IsFiniteMeasure (Measure.pi (fun _ : Fin 4 =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  infer_instance

local instance uniformTorusOpenPosMeasure : Measure.IsOpenPosMeasure torusVolume := by
  change Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin 4 =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  infer_instance

private abbrev ShortWords := Σ k : Fin 5, Fin k.val → Fin 4
private abbrev Periodic {F : Type*} (v : Phys → F) :=
  ∀ k : Mode, ∀ x : Phys, v (x + latticePoint k) = v x

private abbrev derivDir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : Phys → F) (x : Phys) : F :=
  fderiv ℝ v x (coordinateDir i)

private abbrev wordDeriv {r : ℕ} (word : List (Fin 4)) (v : Phys → Color r) :=
  word.foldr derivDir v

private abbrev WeakSteps {r : ℕ} (m : ℕ) (jets : List (Fin 4) → VectorLp r) :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
    ∀ v : Phys → Color r, ContDiff ℝ ∞ v → Periodic v →
      (∫ z : Torus, inner ℝ (jets (i :: word) z) (v (physicalRead z)) ∂torusVolume) =
        -(∫ z : Torus, inner ℝ (jets word z) (derivDir i v (physicalRead z)) ∂torusVolume)

private abbrev readCoeff {r : ℕ} (s : Fin r) (g : VectorLp r) (k : Mode) :=
  FB.repr (physicalCoeff s g) k

private abbrev FourierSteps {r : ℕ} (m : ℕ) (jets : List (Fin 4) → VectorLp r) :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m →
    ∀ (s : Fin r) (k : Mode), readCoeff s (jets (i :: word)) k =
      frequency i k * readCoeff s (jets word) k

private theorem weak_steps_read_same_fourier {r : ℕ} (m : ℕ) (jets : List (Fin 4) → VectorLp r)
    (h : WeakSteps m jets) : FourierSteps m jets :=
  fun word i hi => weak_deriv_fourier_coeff (jets word) (jets (i :: word)) i (h word i hi)

private def axisInverseWeight (z : ℤ) : ℝ := (1 + (z : ℝ) ^ 2)⁻¹

private theorem telescope_inverse_axis :
    Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) := by
  let g (n : ℕ) := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
  have hG (n : ℕ) : 0 ≤ g n := by
    apply sub_nonneg.mpr
    exact inv_anti₀ (by positivity) (by linarith)
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, g n) = 1 - ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g, Nat.cast_succ]
      ring_nf
  exact summable_of_sum_range_le hG fun N => by
    rw [hsum]
    exact sub_le_self _ (by positivity)

private theorem axisInverseWeight_summable : Summable axisInverseWeight := by
  have hInv : Summable (fun n : ℕ => (1 + (((n + 1 : ℕ) : ℝ) ^ 2))⁻¹) := by
    refine (telescope_inverse_axis.mul_left (2 : ℝ)).of_nonneg_of_le (fun _ => by positivity) ?_
    intro n
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx1 : 0 < x + 1 := by positivity
    have hD : 0 < 1 + x ^ 2 := by positivity
    have he : (x⁻¹ - (x + 1)⁻¹) = (x * (x + 1))⁻¹ := by
      field_simp [hx.ne', hx1.ne']
      ring
    change _ ≤ 2 * (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹)
    simp only [Nat.cast_add, Nat.cast_one]
    have hx2 : (n : ℝ) + 2 = x + 1 := by dsimp [x]; ring
    rw [hx2]
    change (1 + x ^ 2)⁻¹ ≤ 2 * (x⁻¹ - (x + 1)⁻¹)
    rw [he, ← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ hD (mul_pos hx hx1)).mpr
    nlinarith [sq_nonneg (x - 1)]
  have hNat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) 1).mp hInv
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [axisInverseWeight, Int.cast_natCast] using hNat
  · simpa only [axisInverseWeight, Int.cast_neg, Int.cast_natCast, neg_sq] using hNat

private theorem axisInverseWeight_nonneg (z : ℤ) : 0 ≤ axisInverseWeight z := by
  unfold axisInverseWeight
  positivity

private def splitModes (n : ℕ) : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) where
  toFun k := (k 0, Fin.tail k)
  invFun p := Fin.cons p.1 p.2
  left_inv k := Fin.cons_self_tail k
  right_inv p := by rcases p with ⟨j, k⟩; simp

private theorem productInverseWeight_summable (n : ℕ) :
    Summable (fun k : Fin n → ℤ => ∏ i, axisInverseWeight (k i)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have h0 : Summable (fun z : ℤ => ‖axisInverseWeight z‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (axisInverseWeight_nonneg _)] using
        axisInverseWeight_summable
    have hProd_nonneg (k : Fin n → ℤ) : 0 ≤ ∏ i, axisInverseWeight (k i) :=
      Finset.prod_nonneg fun i _ => axisInverseWeight_nonneg _
    have h1 : Summable (fun k : Fin n → ℤ => ‖∏ i, axisInverseWeight (k i)‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hProd_nonneg _)] using ih
    have hProd := summable_mul_of_summable_norm h0 h1
    have h := (splitModes n).summable_iff.mpr hProd
    change Summable (fun k : Fin (n + 1) → ℤ =>
      axisInverseWeight (k 0) * ∏ i : Fin n, axisInverseWeight (k i.succ)) at h
    simpa only [Fin.prod_univ_succ] using h

private def weight (k : Mode) : ℝ := ∏ i : Fin 4, (1 + (k i : ℝ) ^ 2)

private theorem weight_pos (k : Mode) : 0 < weight k :=
  Finset.prod_pos fun _ _ => by positivity

private theorem weight_inverse_summable : Summable (fun k : Mode => (weight k)⁻¹) := by
  simpa only [weight, axisInverseWeight, Finset.prod_inv_distrib] using productInverseWeight_summable 4

private def inverseWeightSize : ℝ := Real.sqrt (∑' k : Mode, (weight k)⁻¹)

private theorem inverseWeightSize_nonneg : 0 ≤ inverseWeightSize := Real.sqrt_nonneg _

private def uniformConstant (r : ℕ) : ℝ := 1 + (r : ℝ) * inverseWeightSize

private theorem uniformConstant_pos (r : ℕ) : 0 < uniformConstant r := by
  unfold uniformConstant
  have hn := inverseWeightSize_nonneg
  positivity

private theorem coeff_norm_le {r : ℕ} (s : Fin r) (g : VectorLp r) :
    ‖physicalCoeff s g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [physicalCoeff_value s g] with z hz
  rw [hz, Complex.norm_real]
  exact PiLp.norm_apply_le (g z) s

private theorem parseval_bound {r : ℕ} (s : Fin r) (g : VectorLp r)
    (t : Finset Mode) : ∑ k ∈ t, ‖readCoeff s g k‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hp : HasSum (fun k : Mode => ‖readCoeff s g k‖ ^ 2) (‖physicalCoeff s g‖ ^ 2) := by
    have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (FB.repr (physicalCoeff s g))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  calc
    _ ≤ ‖physicalCoeff s g‖ ^ 2 :=
      hp.summable.sum_le_tsum t (fun _ _ => sq_nonneg _) |>.trans_eq hp.tsum_eq
    _ ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (coeff_norm_le s g) _

private def maskWord (mask : Finset (Fin 4)) : List (Fin 4) := mask.sort (· ≤ ·)

private theorem mask_length (mask : Finset (Fin 4)) : (maskWord mask).length ≤ 4 := by
  rw [maskWord, Finset.length_sort]
  simpa using Finset.card_le_univ mask

private def maskIndex (mask : Finset (Fin 4)) : ShortWords :=
  ⟨⟨(maskWord mask).length, Nat.lt_succ_of_le (mask_length mask)⟩, (maskWord mask).get⟩

private theorem maskIndex_word (mask : Finset (Fin 4)) :
    List.ofFn (maskIndex mask).2 = maskWord mask := List.ofFn_get _

private theorem maskIndex_injective : Function.Injective maskIndex := by
  intro S T h
  have hw := congrArg (fun a : ShortWords => List.ofFn a.2) h
  simp only [maskIndex_word] at hw
  exact Finset.ext fun i => by
    have hmem : i ∈ maskWord S ↔ i ∈ maskWord T := by rw [hw]
    simpa only [maskWord, Finset.mem_sort] using hmem

private theorem mask_frequency_product (mask : Finset (Fin 4)) (k : Mode) :
    ((maskWord mask).map (fun i => (k i : ℝ) ^ 2)).prod = ∏ i ∈ mask, (k i : ℝ) ^ 2 := by
  have h := List.prod_toFinset (fun i => (k i : ℝ) ^ 2) (mask.sort_nodup (· ≤ ·))
  simpa only [maskWord, Finset.sort_toFinset] using h.symm

private theorem frequency_norm_sq (i : Fin 4) (k : Mode) :
    ‖frequency i k‖ ^ 2 = (k i : ℝ) ^ 2 := by
  simp only [frequency, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, sq_abs]

private theorem prefixed_squared_coefficient {r : ℕ} (m : ℕ)
    (jets : List (Fin 4) → VectorLp r) (hStep : FourierSteps m jets)
    (word pref : List (Fin 4)) (hlen : pref.length + word.length ≤ m)
    (s : Fin r) (k : Mode) :
    ‖readCoeff s (jets (pref ++ word)) k‖ ^ 2 =
      (pref.map (fun i => (k i : ℝ)^2)).prod * ‖readCoeff s (jets word) k‖ ^ 2 := by
  induction pref with
  | nil => simp
  | cons i pref ih =>
    have hsub : pref.length + word.length ≤ m := by simp only [List.length_cons] at hlen; omega
    have hlt : (pref ++ word).length < m := by
      simp only [List.length_cons] at hlen
      simp only [List.length_append]
      omega
    rw [List.cons_append, hStep _ i hlt, norm_mul, mul_pow, frequency_norm_sq, ih hsub,
      List.map_cons, List.prod_cons, mul_assoc]

private def jetNormSum {r : ℕ} (jets : List (Fin 4) → VectorLp r) (word : List (Fin 4)) : ℝ :=
  ∑ a : ShortWords, ‖jets (List.ofFn a.2 ++ word)‖

private theorem weighted_parseval_bound {r : ℕ} (m : ℕ)
    (jets : List (Fin 4) → VectorLp r) (hStep : FourierSteps m jets)
    (word : List (Fin 4)) (hLen : word.length + 4 ≤ m) (s : Fin r) (t : Finset Mode) :
    ∑ k ∈ t, weight k * ‖readCoeff s (jets word) k‖ ^ 2 ≤ jetNormSum jets word ^ 2 := by
  classical
  let masks : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powerset
  let normOf (a : ShortWords) : ℝ := ‖jets (List.ofFn a.2 ++ word)‖
  have hm (k : Mode) : weight k * ‖readCoeff s (jets word) k‖ ^ 2 =
      ∑ S ∈ masks, ‖readCoeff s (jets (maskWord S ++ word)) k‖ ^ 2 := by
    unfold weight
    rw [Finset.prod_one_add, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    rw [prefixed_squared_coefficient m jets hStep word (maskWord S) (by
          have h := mask_length S
          omega) s k, mask_frequency_product]
  calc
    _ = ∑ S ∈ masks, ∑ k ∈ t, ‖readCoeff s (jets (maskWord S ++ word)) k‖ ^ 2 := by
      simp only [hm]
      rw [Finset.sum_comm]
    _ ≤ ∑ S ∈ masks, ‖jets (maskWord S ++ word)‖ ^ 2 :=
      Finset.sum_le_sum fun S _ => parseval_bound s _ t
    _ = ∑ a ∈ masks.image maskIndex, normOf a ^ 2 := by
      rw [Finset.sum_image maskIndex_injective.injOn]
      simp only [normOf, maskIndex_word]
    _ ≤ ∑ a : ShortWords, normOf a ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => sq_nonneg _)
    _ ≤ jetNormSum jets word ^ 2 := by
      change (∑ a : ShortWords, normOf a ^ 2) ≤ (∑ a : ShortWords, normOf a) ^ 2
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_le_sum (fun a _ => ?_)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := normOf) (fun b _ => norm_nonneg _) (Finset.mem_univ a)) (norm_nonneg _)

/-- Cauchy--Schwarz applied to the same four-axis weight gives absolute summability
and a quantitative total bound, hence vanishing tails on the original mode boxes. -/
private theorem absolute_coefficient_bound {r : ℕ} (m : ℕ)
    (jets : List (Fin 4) → VectorLp r) (hStep : FourierSteps m jets)
    (word : List (Fin 4)) (hLen : word.length + 4 ≤ m) (s : Fin r) :
    Summable (fun k : Mode => ‖readCoeff s (jets word) k‖) ∧
    (∑' k : Mode, ‖readCoeff s (jets word) k‖) ≤ inverseWeightSize * jetNormSum jets word := by
  let a (k : Mode) := ‖readCoeff s (jets word) k‖
  have hA (k : Mode) : Real.sqrt ((weight k)⁻¹) * Real.sqrt (weight k * a k ^ 2) = a k := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr (weight_pos k).le), ← mul_assoc,
      inv_mul_cancel₀ (weight_pos k).ne', one_mul, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hFin (t : Finset Mode) : ∑ k ∈ t, a k ≤ inverseWeightSize * jetNormSum jets word := by
    have hW : ∑ k ∈ t, (weight k)⁻¹ ≤ ∑' k : Mode, (weight k)⁻¹ :=
      weight_inverse_summable.sum_le_tsum t fun k _ => inv_nonneg.mpr (weight_pos k).le
    have hC := Real.sum_sqrt_mul_sqrt_le t
      (f := fun k => (weight k)⁻¹) (g := fun k => weight k * a k ^ 2)
      (fun k => inv_nonneg.mpr (weight_pos k).le) (fun k => mul_nonneg (weight_pos k).le (sq_nonneg _))
    simp only [hA] at hC
    refine hC.trans (mul_le_mul (Real.sqrt_le_sqrt hW) ?_ (Real.sqrt_nonneg _) inverseWeightSize_nonneg)
    have hs := Real.sqrt_le_sqrt (weighted_parseval_bound m jets hStep word hLen s t)
    have hn : 0 ≤ jetNormSum jets word := Finset.sum_nonneg fun _ _ => norm_nonneg _
    simpa only [Real.sqrt_sq hn] using hs
  have ha : Summable a := summable_of_sum_le (fun _ => norm_nonneg _) hFin
  exact ⟨ha, ha.tsum_le_of_sum_le hFin⟩

private theorem norm_le_coordinate_sum {r : ℕ} (x : Color r) :
    ‖x‖ ≤ ∑ s : Fin r, ‖x s‖ := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hx : (∑ s : Fin r, x s • b s) = x := by
    simpa only [EuclideanSpace.basisFun_repr, b] using b.sum_repr x
  calc
    ‖x‖ = ‖∑ s : Fin r, x s • b s‖ := congrArg norm hx.symm
    _ ≤ ∑ s : Fin r, ‖x s • b s‖ := norm_sum_le _ _
    _ = ∑ s : Fin r, ‖x s‖ := by simp only [norm_smul, b.norm_eq_one, mul_one]

private theorem physicalCharacter_norm (k : Mode) (x : Phys) :
    ‖physicalCharacter k x‖ = 1 := by
  let p : ℝ := ∑ i : Fin 4, (k i : ℝ) * x i
  have h : (∑ i : Fin 4, (k i : ℂ) * (x i : ℂ)) = (p : ℂ) := by
    simp only [p, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [physicalCharacter, phaseForm_apply, h, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I p

private def vectorMode {r : ℕ} (g : VectorLp r) (k : Mode) (x : Phys) : Color r :=
  WithLp.toLp 2 (fun s => (readCoeff s g k * physicalCharacter k x).re)

private def modeMajorant {r : ℕ} (g : VectorLp r) (k : Mode) : ℝ :=
  ∑ s : Fin r, ‖readCoeff s g k‖

private theorem vectorMode_bound {r : ℕ} (g : VectorLp r) (k : Mode) (x : Phys) :
    ‖vectorMode g k x‖ ≤ modeMajorant g k := by
  refine (norm_le_coordinate_sum _).trans (Finset.sum_le_sum fun s _ => ?_)
  change |(readCoeff s g k * physicalCharacter k x).re| ≤ ‖readCoeff s g k‖
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, physicalCharacter_norm, mul_one])

private theorem vectorCore_eq_mode_sum {r : ℕ} (g : VectorLp r) (n : ℕ) (x : Phys) :
    vectorCore g n x = ∑ k ∈ modeBox n, vectorMode g k x := by
  apply PiLp.ext
  intro s
  have hsum := map_sum (EuclideanSpace.proj (𝕜 := ℝ) s) (fun k => vectorMode g k x) (modeBox n)
  change (∑ k ∈ modeBox n, vectorMode g k x) s = ∑ k ∈ modeBox n, (vectorMode g k x) s at hsum
  rw [hsum]
  change (∑ k ∈ modeBox n, readCoeff s g k * physicalCharacter k x).re =
    ∑ k ∈ modeBox n, (readCoeff s g k * physicalCharacter k x).re
  exact map_sum Complex.reCLM _ _

private theorem modeBox_tends : Tendsto modeBox atTop atTop := by
  apply tendsto_atTop.2
  intro s
  have hk (k : Mode) : ∀ᶠ n : ℕ in atTop, k ∈ modeBox n := by
    simp only [mem_modeBox]
    exact Filter.eventually_all.2 (fun i => eventually_ge_atTop (k i).natAbs)
  exact (s.eventually_all.2 fun k _ => hk k).mono fun _ hn => hn

private def uniformRead {r : ℕ} (g : VectorLp r) (x : Phys) : Color r :=
  ∑' k : Mode, vectorMode g k x

private theorem vectorCore_uniform_limit {r : ℕ} (g : VectorLp r)
    (hM : Summable (modeMajorant g)) :
    TendstoUniformly (vectorCore g) (uniformRead g) atTop := by
  have hu := tendstoUniformly_tsum hM (vectorMode_bound g)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [modeBox_tends.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)] with n hn
  intro x
  simpa only [uniformRead, vectorCore_eq_mode_sum] using hn x

private theorem representative_is_same_ae {r : ℕ} (g : VectorLp r)
    (h : TendstoUniformly (vectorCore g) (uniformRead g) atTop) :
    (fun z : Torus => uniformRead g (physicalRead z)) =ᵐ[torusVolume] fun z => g z := by
  obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp (vectorCap_tendsto g)).exists_seq_tendsto_ae
  have hRead : ∀ᵐ z ∂torusVolume, ∀ n, vectorCap g n z = vectorCore g n (physicalRead z) :=
    ae_all_iff.mpr (vectorCap_value g)
  filter_upwards [hsae, hRead] with z hz hr
  exact tendsto_nhds_unique ((h.tendsto_at (physicalRead z)).comp hs.tendsto_atTop)
    (hz.congr' (Eventually.of_forall fun n => hr (s n)))

private theorem all_good_jets_have_uniform_representatives {r : ℕ} (m : ℕ)
    (jets : List (Fin 4) → VectorLp r) (hStep : FourierSteps m jets)
    (word : List (Fin 4)) (hlen : word.length + 4 ≤ m) :
    Continuous (uniformRead (jets word)) ∧ Periodic (uniformRead (jets word)) ∧
    ((fun z : Torus => uniformRead (jets word) (physicalRead z)) =ᵐ[torusVolume] fun z => jets word z) ∧
    TendstoUniformly (vectorCore (jets word)) (uniformRead (jets word)) atTop ∧
    ∀ x : Phys, ‖uniformRead (jets word) x‖ ≤ uniformConstant r * jetNormSum jets word := by
  let g := jets word
  have hS (s : Fin r) := absolute_coefficient_bound m jets hStep word hlen s
  have hTotal : HasSum (modeMajorant g) (∑ s : Fin r, ∑' k : Mode, ‖readCoeff s g k‖) := by
    have hComponent (s : Fin r) : Tendsto
        (fun t : Finset Mode => ∑ k ∈ t, ‖readCoeff s g k‖) atTop
        (nhds (∑' k : Mode, ‖readCoeff s g k‖)) := (hS s).1.hasSum
    change Tendsto (fun t : Finset Mode => ∑ k ∈ t, modeMajorant g k) atTop _
    convert (tendsto_finsetSum (s := (Finset.univ : Finset (Fin r))) (fun s _ => hComponent s)) using 1
    funext t
    exact Finset.sum_comm
  have hM : Summable (modeMajorant g) := hTotal.summable
  have hU := vectorCore_uniform_limit g hM
  refine ⟨hU.continuous (Frequently.of_forall fun n => (vectorCore_smooth g n).continuous),
    ?_, representative_is_same_ae g hU, hU, ?_⟩
  · intro k x
    refine tendsto_nhds_unique (hU.tendsto_at (x + latticePoint k)) ?_
    exact (hU.tendsto_at x).congr' (Eventually.of_forall fun n => (vectorCore_periodic g n k x).symm)
  · intro x
    have hnonneg : 0 ≤ jetNormSum jets word := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      ‖uniformRead g x‖ ≤ ∑' k : Mode, modeMajorant g k :=
        tsum_of_norm_bounded hM.hasSum (fun k => vectorMode_bound g k x)
      _ = ∑ s : Fin r, ∑' k : Mode, ‖readCoeff s g k‖ := by
        exact hTotal.tsum_eq
      _ ≤ ∑ _ : Fin r, inverseWeightSize * jetNormSum jets word :=
        Finset.sum_le_sum fun s _ => (hS s).2
      _ ≤ uniformConstant r * jetNormSum jets word := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          uniformConstant, add_mul, one_mul, mul_assoc]
        linarith

private def assembleDirections {r : ℕ} (q : Fin 4 → Color r) : Phys →L[ℝ] Color r :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (q i)

private theorem assembleDirections_apply {r : ℕ} (q : Fin 4 → Color r) (y : Phys) :
    assembleDirections q y = ∑ i : Fin 4, y i • q i := by
  simp only [assembleDirections, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem assembleDirections_coordinate {r : ℕ} (q : Fin 4 → Color r) (i : Fin 4) :
    assembleDirections q (coordinateDir i) = q i := by
  rw [assembleDirections_apply]
  simp [coordinateDir, PiLp.single_apply, ite_smul]

private theorem rebuild_linear_derivative {r : ℕ} (A : Phys →L[ℝ] Color r) :
    assembleDirections (fun i => A (coordinateDir i)) = A := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : (∑ i : Fin 4, y i • coordinateDir i) = y := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
  calc
    _ = ∑ i : Fin 4, y i • A (coordinateDir i) := assembleDirections_apply _ _
    _ = A (∑ i : Fin 4, y i • coordinateDir i) := by simp only [map_sum, map_smul]
    _ = A y := congrArg A hy

private theorem assembleDirections_sub {r : ℕ} (q p : Fin 4 → Color r) :
    assembleDirections q - assembleDirections p = assembleDirections (fun i => q i - p i) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [_root_.sub_apply, assembleDirections_apply, smul_sub, Finset.sum_sub_distrib]

private theorem assembleDirections_norm {r : ℕ} (q : Fin 4 → Color r) :
    ‖assembleDirections q‖ ≤ ∑ i : Fin 4, ‖q i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  rw [assembleDirections_apply]
  calc
    _ ≤ ∑ i : Fin 4, ‖x i • q i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖x‖ * ‖q i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm (‖x‖)]

/-- All four directional limits give uniform convergence of the original Fréchet
derivatives in operator norm, using the same four orthonormal coordinate vectors. -/
private theorem uniform_directions_give_fderiv {r : ℕ}
    (f : ℕ → Phys → Color r) (u : Phys → Color r) (d : Fin 4 → Phys → Color r)
    (hf : ∀ n, Differentiable ℝ (f n))
    (hU : TendstoUniformly f u atTop)
    (hD : ∀ i, TendstoUniformly (fun n => derivDir i (f n)) (d i) atTop) :
    ∀ i, derivDir i u = d i := by
  let D (x : Phys) := assembleDirections (fun i => d i x)
  have hF : TendstoUniformly (fun n x => fderiv ℝ (f n) x) D atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hε' : 0 < ε/5 := by positivity
    have he := Filter.eventually_all.mpr (fun i : Fin 4 =>
      (Metric.tendstoUniformly_iff.mp (hD i)) (ε/5) hε')
    filter_upwards [he] with n hn
    intro x
    rw [dist_eq_norm, ← rebuild_linear_derivative (fderiv ℝ (f n) x)]
    change ‖assembleDirections (fun i => d i x) -
      assembleDirections (fun i => derivDir i (f n) x)‖ < ε
    rw [assembleDirections_sub]
    refine (assembleDirections_norm _).trans_lt ?_
    have hsum : (∑ i : Fin 4, ‖d i x - derivDir i (f n) x‖) ≤ ∑ _ : Fin 4, ε/5 := by
      exact Finset.sum_le_sum fun i _ => by simpa only [← dist_eq_norm] using (hn i x).le
    exact hsum.trans_lt (by simp; linarith)
  intro i
  funext x
  have h := hasFDerivAt_of_tendstoUniformly hF (fun n x => (hf n x).hasFDerivAt)
    (fun x => hU.tendsto_at x) x
  rw [derivDir, h.fderiv]
  exact assembleDirections_coordinate _ i

private theorem good_extra_slot_derivative {r : ℕ} (m : ℕ)
    (jets : List (Fin 4) → VectorLp r) (hStep : FourierSteps m jets)
    (word : List (Fin 4)) (hLen : word.length + 5 ≤ m) :
    ∀ i, derivDir i (uniformRead (jets word)) = uniformRead (jets (i :: word)) := by
  apply uniform_directions_give_fderiv (fun n => vectorCore (jets word) n)
    (uniformRead (jets word)) (fun i => uniformRead (jets (i :: word)))
  · exact fun n => (vectorCore_smooth (jets word) n).differentiable (by simp)
  · exact (all_good_jets_have_uniform_representatives m jets hStep word (by omega)).2.2.2.1
  · intro i
    have hlt : word.length < m := by omega
    have hgood : (i :: word).length + 4 ≤ m := by simpa only [List.length_cons, Nat.add_assoc] using hLen
    have hd (n : ℕ) : derivDir i (vectorCore (jets word) n) = vectorCore (jets (i :: word)) n :=
      funext (vectorCore_direction (jets word) (jets (i :: word)) n i (hStep word i hlt))
    simpa only [hd] using (all_good_jets_have_uniform_representatives m jets hStep (i :: word) hgood).2.2.2.1

private theorem continuous_physical_memLp {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] (f : Phys → F) (hf : Continuous f) :
    MemLp (fun z : Torus => f (physicalRead z)) 2 torusVolume := by
  obtain ⟨K, hK⟩ := closedBox_compact.bddAbove_image hf.norm.continuousOn
  exact (memLp_const K).mono' (hf.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (ae_of_all _ fun z => hK ⟨physicalRead z, physicalRead_in_closed z, rfl⟩)

private theorem direction_smooth_periodic {r : ℕ} (f : Phys → Color r)
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (word : List (Fin 4)) :
    ContDiff ℝ ∞ (wordDeriv word f) ∧ Periodic (wordDeriv word f) := by
  induction word with
  | nil => exact ⟨hf, hp⟩
  | cons i word ih =>
    exact ⟨derivative_smooth _ ih.1 i, derivative_periodic _ ih.1 ih.2 i⟩

/-- Smooth physical functions satisfy the original Haar weak equation, by
applying the parent's Haar derivative identity to their real inner product. -/
private theorem physical_periodic_integration_by_parts {r : ℕ}
    (a b : Phys → Color r) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hA : Periodic a) (hB : Periodic b) (i : Fin 4) :
    (∫ z : Torus, inner ℝ (derivDir i a (physicalRead z)) (b (physicalRead z)) ∂torusVolume) =
      -(∫ z : Torus, inner ℝ (a (physicalRead z)) (derivDir i b (physicalRead z)) ∂torusVolume) := by
  let pair (x : Phys) := inner ℝ (a x) (b x)
  let f (x : Phys) : ℂ := (pair x : ℂ)
  have hs : ContDiff ℝ ∞ pair := ha.inner ℝ hb
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hs
  have hp : Periodic f := by
    intro k x
    dsimp only [f, pair]
    rw [hA, hB]
  let l (x : Phys) := inner ℝ (derivDir i a x) (b x)
  let r (x : Phys) := inner ℝ (a x) (derivDir i b x)
  have hDir (x : Phys) : derivDir i f x = ((l x + r x : ℝ) : ℂ) := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hs.differentiable (by simp)) x).hasFDerivAt).fderiv
    change fderiv ℝ f x = _ at hd
    rw [derivDir, hd, ContinuousLinearMap.comp_apply]
    change ((fderiv ℝ pair x (coordinateDir i) : ℝ) : ℂ) = _
    rw [fderiv_inner_apply ℝ ((ha.differentiable (by simp)) x)
      ((hb.differentiable (by simp)) x)]
    exact congrArg Complex.ofReal (add_comm _ _)
  have hZero := periodic_integral_derivative_zero f hf hp i
  change (∫ z : Torus, derivDir i f (physicalRead z) ∂torusVolume) = 0 at hZero
  simp_rw [hDir] at hZero
  rw [integral_complex_ofReal] at hZero
  have hr0 : (∫ z : Torus, (l (physicalRead z) + r (physicalRead z)) ∂torusVolume) = 0 := by
    exact Complex.ofReal_eq_zero.mp hZero
  have hl : Integrable (fun z : Torus => l (physicalRead z)) torusVolume :=
    (continuous_physical_memLp l ((derivative_smooth a ha i).continuous.inner hb.continuous)).integrable (by norm_num)
  have hr : Integrable (fun z : Torus => r (physicalRead z)) torusVolume :=
    (continuous_physical_memLp r (ha.continuous.inner (derivative_smooth b hb i).continuous)).integrable (by norm_num)
  rw [integral_add hl hr] at hr0
  exact eq_neg_iff_add_eq_zero.mpr hr0

private theorem same_quotient_is_open : Topology.IsQuotientMap toUnitTorus := by
  let piCircle : (Fin 4 → ℝ) → Torus :=
    Pi.map (fun _ : Fin 4 => ((↑) : ℝ → UnitAddCircle))
  let e := PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)
  have hP : physicalPeriod ≠ 0 := by unfold physicalPeriod; positivity
  have hp (x : Phys) : toUnitTorus x = piCircle (e (physicalPeriod⁻¹ • x)) := by
    funext i
    change (((x i / physicalPeriod : ℝ)) : UnitAddCircle) =
      (((physicalPeriod⁻¹ * x i : ℝ)) : UnitAddCircle)
    rw [div_eq_inv_mul]
  have hEq : toUnitTorus = piCircle ∘ e ∘ (fun x : Phys => physicalPeriod⁻¹ • x) := funext hp
  have hSurjCircle : Surjective ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.mk_surjective
  have ho : IsOpenMap piCircle :=
    IsOpenMap.piMap (fun _ : Fin 4 => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => hSurjCircle)
  have hOpen : IsOpenMap toUnitTorus := by
    rw [hEq]
    exact ho.comp (e.isOpenMap.comp (isOpenMap_smul₀ (inv_ne_zero hP)))
  have hCont : Continuous toUnitTorus :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div_const _)
  have hSurj : Function.Surjective toUnitTorus := by
    intro z
    exact ⟨physicalRead z,
      (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.1 z).2⟩
  exact hOpen.isQuotientMap hCont hSurj

private theorem continuous_periodic_descends {r : ℕ} (f : Phys → Color r)
    (hf : Continuous f) (hp : Periodic f) :
    Continuous (fun z : Torus => f (physicalRead z)) := by
  apply same_quotient_is_open.continuous_iff.mpr
  have he : ((fun z : Torus => f (physicalRead z)) ∘ toUnitTorus) = f :=
    funext (periodic_read_value f hp)
  simpa only [he] using hf

private theorem continuous_periodic_ae_eq_is_eq {r : ℕ} (f g : Phys → Color r)
    (hf : Continuous f) (hg : Continuous g) (hF : Periodic f) (hG : Periodic g)
    (h : (fun z : Torus => f (physicalRead z)) =ᵐ[torusVolume] fun z => g (physicalRead z)) :
    f = g := by

  have he := Measure.eq_of_ae_eq h (continuous_periodic_descends f hf hF)
    (continuous_periodic_descends g hg hG)
  funext x
  exact (periodic_read_value f hF x).symm.trans
    ((congrFun he (toUnitTorus x)).trans (periodic_read_value g hG x))

private def fourthSobolevNorm {r : ℕ} (v : Phys → Color r) : ℝ :=
  ∑ a : ShortWords,
    (eLpNorm (fun z : Torus => wordDeriv (List.ofFn a.2) v (physicalRead z)) 2 torusVolume).toReal

private theorem smooth_periodic_bound {r : ℕ} (u : Phys → Color r)
    (hu : ContDiff ℝ ∞ u) (hp : Periodic u) (x : Phys) :
    ‖u x‖ ≤ uniformConstant r * fourthSobolevNorm u := by
  have hS (w : List (Fin 4)) := direction_smooth_periodic u hu hp w
  have hMem (w : List (Fin 4)) :=
    continuous_physical_memLp (wordDeriv w u) (hS w).1.continuous
  let jets (w : List (Fin 4)) : VectorLp r := (hMem w).toLp
    (fun z : Torus => wordDeriv w u (physicalRead z))
  have hRead (w : List (Fin 4)) : (fun z : Torus => jets w z) =ᵐ[torusVolume]
      fun z => wordDeriv w u (physicalRead z) := (hMem w).coeFn_toLp
  have hWeak : WeakSteps 4 jets := by
    intro w i _ v hv hV
    have h1 : (∫ z : Torus, inner ℝ (jets (i :: w) z) (v (physicalRead z)) ∂torusVolume) =
        ∫ z : Torus, inner ℝ (derivDir i (wordDeriv w u) (physicalRead z)) (v (physicalRead z)) ∂torusVolume := by
      apply integral_congr_ae
      filter_upwards [hRead (i :: w)] with z hz
      rw [hz]
      rfl
    have h0 : (∫ z : Torus, inner ℝ (jets w z) (derivDir i v (physicalRead z)) ∂torusVolume) =
        ∫ z : Torus, inner ℝ (wordDeriv w u (physicalRead z)) (derivDir i v (physicalRead z)) ∂torusVolume := by
      apply integral_congr_ae
      filter_upwards [hRead w] with z hz
      rw [hz]
    rw [h1, h0]
    exact physical_periodic_integration_by_parts _ v (hS w).1 hv (hS w).2 hV i
  have hUni := all_good_jets_have_uniform_representatives 4 jets
    (weak_steps_read_same_fourier 4 jets hWeak) [] (by decide)
  have hEq : uniformRead (jets []) = u :=
    continuous_periodic_ae_eq_is_eq _ u hUni.1 hu.continuous hUni.2.1 hp
      (hUni.2.2.1.trans (hRead []))
  have hNorm : jetNormSum jets [] = fourthSobolevNorm u := by
    apply Finset.sum_congr rfl
    intro a _
    simp only [List.append_nil, jets, Lp.norm_toLp]
  have h := hUni.2.2.2.2 x
  rw [hEq, hNorm] at h
  exact h

theorem the_same_original_periodic_ordered_jets_have_uniform_continuous_representatives :
    OriginalUniformRepresentativeContract := by
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  refine ⟨uniformConstant r, uniformConstant_pos r, smooth_periodic_bound, ?_⟩
  intro m jets hWeak
  have hStep := weak_steps_read_same_fourier m jets hWeak
  refine ⟨vectorCore (jets []), fun word => vectorCap (jets word), ?_, ?_, ?_, ?_,
    fun word => uniformRead (jets word), ?_, ?_⟩
  · exact fun n => ⟨vectorCore_smooth (jets []) n, vectorCore_periodic (jets []) n⟩
  · intro word hlen n
    filter_upwards [vectorCap_value (jets word) n] with z hz
    have hFold := congrFun (vectorCore_foldr m jets hStep n word hlen) (physicalRead z)
    exact hz.trans hFold.symm
  · intro word _ n s k
    change FB.repr (physicalCoeff s (vectorCap (jets word) n)) k = _
    rw [vectorCap_coefficient, scalarCap_coeff]
    by_cases hk : k ∈ modeBox n
    · rw [ite_eq_left hk, ite_eq_left ((mem_modeBox n k).1 hk)]
    · rw [ite_eq_right hk, ite_eq_right (mt (mem_modeBox n k).2 hk)]
  · intro word _
    exact vectorCap_tendsto (jets word)
  · intro word hLen
    have h := all_good_jets_have_uniform_representatives m jets hStep word hLen
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
    change TendstoUniformly (fun n => wordDeriv word (vectorCore (jets []) n))
      (uniformRead (jets word)) atTop
    have hn : (fun n => wordDeriv word (vectorCore (jets []) n)) = vectorCore (jets word) :=
      funext fun n => vectorCore_foldr m jets hStep n word (by omega)
    rw [hn]
    exact h.2.2.2.1
  · exact good_extra_slot_derivative m jets hStep

end KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicOrderedJetsHaveTheirActualUniformRepresentatives

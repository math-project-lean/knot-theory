import KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate

universe u

open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate (coulombSymbol)

abbrev E4 := S4StereographicMetric.E4

def signedRows {V : Type u} [AddCommGroup V] [Module ℝ V]
    (J : Fin 4 → Fin 4 → V) (a : Fin 4) : V :=
  ∑ j : Fin 4, ∑ i : Fin 4, coulombSymbol (Pi.single j (1 : ℝ)) a i • J j i

def divergence {V : Type u} [AddCommGroup V] (J : Fin 4 → Fin 4 → V) : V :=
  ∑ i : Fin 4, J i i

def curl {V : Type u} [AddCommGroup V] (J : Fin 4 → Fin 4 → V) (j i : Fin 4) : V :=
  J j i - J i j

def ExpectedActualFourSignedRows : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (J : Fin 4 → Fin 4 → V),
    signedRows J 0 = -divergence J ∧
    signedRows J 1 = curl J 0 1 + curl J 2 3 ∧
    signedRows J 2 = curl J 0 2 - curl J 1 3 ∧
    signedRows J 3 = curl J 0 3 + curl J 1 2

def ExpectedSameFiniteDimensionalP3DivCurl : Prop :=
  let μ : Measure E4 := volume
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [FiniteDimensional ℝ V],
    let Y := Lp V 3 μ
    let Jet := Fin 4 → Fin 4 → Y
    let d := fun (f : E4 → V) (j : Fin 4) (x : E4) =>
      fderiv ℝ f x (S4StereographicMetric.basis j)
    let read := fun (f : Fin 4 → E4 → V) (J : Jet) =>
      ∀ j i : Fin 4, (fun x : E4 => J j i x) =ᵐ[μ] d (f i) j
    let estimate := fun (C : ℝ) (J : Jet) =>
      ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖)
    ∃ C : ℝ, 0 < C ∧
      (∀ f : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
        ∃ J : Jet, read f J ∧ estimate C J) ∧
      ∀ (J : Jet) (Jₙ : ℕ → Jet) (fₙ : ℕ → Fin 4 → E4 → V),
        (∀ n i, ContDiff ℝ ∞ (fₙ n i) ∧ HasCompactSupport (fₙ n i)) →
        (∀ n, read (fₙ n) (Jₙ n)) → Tendsto Jₙ atTop (nhds J) → estimate C J

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option Elab.async false

open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
  (derivativeRead gradientRow the_same_compact_coulomb_field_has_its_actual_p3_gradient_estimate)

theorem the_same_signed_coulomb_rows_are_the_actual_div_and_curl_rows :
    ExpectedActualFourSignedRows.{u} := by
  intro V _ _ J
  simp only [signedRows, divergence, curl, Fin.sum_univ_four, coulombSymbol]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
    Pi.single_apply, Fin.isValue]
  abel_nf
  simp

private abbrev volume4 : Measure E4 := volume
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev L3 (V : Type u) [NormedAddCommGroup V] := Lp V 3 volume4
private abbrev Jets (V : Type u) [NormedAddCommGroup V] := Fin 4 → Fin 4 → L3 V

private theorem signed_rows_bound {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : Fin 4 → Fin 4 → X) (k : Fin 4) :
    ‖signedRows J k‖ ≤ 2 * (‖divergence J‖ + ‖curl J‖) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := the_same_signed_coulomb_rows_are_the_actual_div_and_curl_rows X J
  have hCurl (j i : Fin 4) : ‖curl J j i‖ ≤ ‖curl J‖ :=
    (norm_le_pi_norm (curl J j) i).trans (norm_le_pi_norm (curl J) j)
  have hDiv : 0 ≤ ‖divergence J‖ := norm_nonneg _
  have hc : 0 ≤ ‖curl J‖ := norm_nonneg _
  fin_cases k
  · change ‖signedRows J 0‖ ≤ _
    rw [h₀, norm_neg]
    linarith
  · change ‖signedRows J 1‖ ≤ _
    rw [h₁]
    exact (norm_add_le _ _).trans (by linarith [hCurl 0 1, hCurl 2 3])
  · change ‖signedRows J 2‖ ≤ _
    rw [h₂]
    exact (norm_sub_le _ _).trans (by linarith [hCurl 0 2, hCurl 1 3])
  · change ‖signedRows J 3‖ ≤ _
    rw [h₃]
    exact (norm_add_le _ _).trans (by linarith [hCurl 0 3, hCurl 1 2])

private theorem signed_rows_read {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : Jets V) (a : Fin 4) :
    (fun x : E4 => signedRows J a x) =ᵐ[volume4]
      fun x : E4 => signedRows (fun j i => J j i x) a := by
  unfold signedRows
  apply (Lp.coeFn_fun_finsetSum Finset.univ _).trans
  have hEach (j : Fin 4) :
      (fun x : E4 => (∑ i : Fin 4, coulombSymbol (Pi.single j 1) a i • J j i) x)
        =ᵐ[volume4]
      fun x : E4 => ∑ i : Fin 4, coulombSymbol (Pi.single j 1) a i • J j i x := by
    apply (Lp.coeFn_fun_finsetSum Finset.univ _).trans
    have hAll : ∀ᵐ x ∂volume4, ∀ i : Fin 4,
        (coulombSymbol (Pi.single j 1) a i • J j i) x =
          coulombSymbol (Pi.single j 1) a i • J j i x :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul (coulombSymbol (Pi.single j 1) a i) (J j i)
    exact hAll.mono fun x hx => Finset.sum_congr rfl (fun i _ => hx i)
  exact (ae_all_iff.mpr hEach).mono fun x hx => Finset.sum_congr rfl (fun j _ => hx j)

private theorem norm_linear_read {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (v : L3 X) :
    ‖L.compLpL 3 volume4 v‖ ≤ ‖L‖ * ‖v‖ :=
  ((L.compLpL 3 volume4).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (L.norm_compLpL_le (p := 3) (μ := volume4)) (norm_nonneg v))

private theorem scalar_coordinate_bound {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ℝ) (hC : 0 < C)
    (hScalar : ∀ a : Fin 4 → E4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, HasCompactSupport (a i)) →
      ∃ (F : Fin 4 → L3 ℝ) (K : Jets ℝ),
        (∀ k, (fun x : E4 => F k x) =ᵐ[volume4]
          gradientRow (fun j i => derivativeRead (a i) j) k) ∧
        (∀ j i, (fun x : E4 => K j i x) =ᵐ[volume4] derivativeRead (a i) j) ∧
        ‖K‖ ≤ C * ‖F‖)
    (f : Fin 4 → E4 → V) (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
    (J : Jets V) (hJ : ∀ j i, (fun x : E4 => J j i x) =ᵐ[volume4]
      fun x => fderiv ℝ (f i) x (S4StereographicMetric.basis j)) (L : V →L[ℝ] ℝ)
    (j i : Fin 4) :
    ‖L.compLpL 3 volume4 (J j i)‖ ≤
      (C * (2 * ‖L‖)) * (‖divergence J‖ + ‖curl J‖) := by
  let a : Fin 4 → E4 → ℝ := fun i => L ∘ f i
  have ha (i : Fin 4) : ContDiff ℝ ∞ (a i) := L.contDiff.comp (hf i).1
  have haSupport (i : Fin 4) : HasCompactSupport (a i) :=
    (hf i).2.comp_left (L.map_zero)
  obtain ⟨F, K, hF, hK, hEstimate⟩ := hScalar a ha haSupport
  have hD (j i : Fin 4) (x : E4) : derivativeRead (a i) j x =
      L (fderiv ℝ (f i) x (S4StereographicMetric.basis j)) := by
    have hx := ((hf i).1.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun g : E4 →L[ℝ] ℝ => g (S4StereographicMetric.basis j))
      ((L.hasFDerivAt.comp x hx).fderiv)
  have hK_same (j i : Fin 4) : K j i = L.compLpL 3 volume4 (J j i) := by
    apply Lp.ext
    filter_upwards [hK j i, L.coeFn_compLpL (J j i), hJ j i] with x hk hl hj
    exact hk.trans ((hD j i x).trans ((congrArg L hj).symm.trans hl.symm))
  have hJetAll : ∀ᵐ x ∂volume4, ∀ j i, J j i x =
      fderiv ℝ (f i) x (S4StereographicMetric.basis j) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hJ j)
  have hF_same (k : Fin 4) : F k = L.compLpL 3 volume4 (signedRows J k) := by
    apply Lp.ext
    filter_upwards [hF k, L.coeFn_compLpL (signedRows J k), signed_rows_read J k, hJetAll]
      with x hfK hL hRow hx
    rw [hfK, hL, hRow]
    simp only [gradientRow, signedRows, map_sum, map_smul, smul_eq_mul, hD, hx]
  have hSize : ‖F‖ ≤ ‖L‖ * (2 * (‖divergence J‖ + ‖curl J‖)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    rw [hF_same k]
    exact (norm_linear_read L _).trans
      (mul_le_mul_of_nonneg_left (signed_rows_bound J k) (norm_nonneg _))
  rw [← hK_same j i]
  calc
    ‖K j i‖ ≤ ‖K‖ := (norm_le_pi_norm (K j) i).trans (norm_le_pi_norm K j)
    _ ≤ C * ‖F‖ := hEstimate
    _ ≤ C * (‖L‖ * (2 * (‖divergence J‖ + ‖curl J‖))) :=
      mul_le_mul_of_nonneg_left hSize hC.le
    _ = _ := by ring

private theorem finite_coordinate_reconstruction {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (z : L3 V) :
    let coord := fun k : ι => (b.coord k).toContinuousLinearMap
    let insert := fun k : ι => (ContinuousLinearMap.id ℝ ℝ).smulRight (b k)
    ‖z‖ ≤ ∑ k : ι, ‖insert k‖ * ‖(coord k).compLpL 3 volume4 z‖ := by
  classical
  intro coord insert
  let s : ι → L3 V := fun k => (insert k).compLpL 3 volume4 ((coord k).compLpL 3 volume4 z)
  have hReconstruct : (∑ k, s k) = z := by
    apply Lp.ext
    have hs (k : ι) : (fun x : E4 => s k x) =ᵐ[volume4]
        fun x => b.repr (z x) k • b k := by
      filter_upwards [(insert k).coeFn_compLpL ((coord k).compLpL 3 volume4 z),
        (coord k).coeFn_compLpL z] with x hi hc
      exact hi.trans (congrArg (insert k) hc)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ s, ae_all_iff.mpr hs] with x hx hcoord
    exact hx.trans ((Finset.sum_congr rfl (fun k _ => hcoord k)).trans (b.sum_repr (z x)))
  calc
    ‖z‖ = ‖∑ k, s k‖ := congrArg norm hReconstruct.symm
    _ ≤ ∑ k, ‖s k‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => norm_linear_read (insert k) _

theorem the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound :
    ExpectedSameFiniteDimensionalP3DivCurl.{u} := by
  classical
  obtain ⟨C₀, hC₀, hScalar⟩ := the_same_compact_coulomb_field_has_its_actual_p3_gradient_estimate
  intro V _ _ _ _
  dsimp only
  let b := Module.finBasis ℝ V
  let coord := fun k : Fin (Module.finrank ℝ V) => (b.coord k).toContinuousLinearMap
  let insert := fun k : Fin (Module.finrank ℝ V) => (ContinuousLinearMap.id ℝ ℝ).smulRight (b k)
  let D := ∑ k : Fin (Module.finrank ℝ V), ‖insert k‖ * (C₀ * (2 * ‖coord k‖))
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun k _ => by positivity
  let C := D + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos hD₀ zero_lt_one
  have hEstimate (f : Fin 4 → E4 → V)
      (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i))
      (J : Jets V) (hJ : ∀ j i, (fun x : E4 => J j i x) =ᵐ[volume4]
        fun x => fderiv ℝ (f i) x (S4StereographicMetric.basis j)) :
      ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖) := by
    let R := ‖divergence J‖ + ‖curl J‖
    have hR : 0 ≤ R := by positivity
    change ‖J‖ ≤ C * R
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hR)).2
    intro j
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hR)).2
    intro i
    calc
      ‖J j i‖ ≤ ∑ k, ‖insert k‖ * ‖(coord k).compLpL 3 volume4 (J j i)‖ :=
        finite_coordinate_reconstruction b (J j i)
      _ ≤ ∑ k, (‖insert k‖ * (C₀ * (2 * ‖coord k‖))) * R := by
        apply Finset.sum_le_sum
        intro k _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (scalar_coordinate_bound C₀ hC₀ hScalar f hf J hJ (coord k) j i) (norm_nonneg _)
      _ = D * R := (Finset.sum_mul _ _ _).symm
      _ ≤ C * R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR
  refine ⟨C, hC, ?_, ?_⟩
  · intro f hf
    let derivative := fun j i : Fin 4 =>
      fun x : E4 => fderiv ℝ (f i) x (S4StereographicMetric.basis j)
    have hLp (j i : Fin 4) : MemLp (derivative j i) 3 volume4 := by
      have hSmooth : ContDiff ℝ ∞ (derivative j i) :=
        (ContinuousLinearMap.apply ℝ V (S4StereographicMetric.basis j)).contDiff.comp
          ((hf i).1.fderiv_right (by simp))
      exact hSmooth.continuous.memLp_of_hasCompactSupport
        ((hf i).2.fderiv_apply ℝ (S4StereographicMetric.basis j))
    let J : Jets V := fun j i => (hLp j i).toLp (derivative j i)
    have hJ (j i : Fin 4) : (fun x : E4 => J j i x) =ᵐ[volume4] derivative j i :=
      (hLp j i).coeFn_toLp
    exact ⟨J, hJ, hEstimate f hf J hJ⟩
  · intro J Jₙ fₙ hfₙ hJₙ hlim
    have hEval (j i : Fin 4) : Continuous (fun X : Jets V => X j i) :=
      (continuous_apply i : Continuous (fun z : Fin 4 → L3 V => z i)).comp (continuous_apply j)
    have hDiv : Continuous (divergence : Jets V → L3 V) := by
      unfold divergence
      exact continuous_finsetSum _ (fun i _ => hEval i i)
    have hCurl : Continuous (curl : Jets V → Jets V) := by
      unfold curl
      exact continuous_pi fun j => continuous_pi fun i => (hEval j i).sub (hEval i j)
    have hRhs : Continuous (fun X : Jets V => C * (‖divergence X‖ + ‖curl X‖)) :=
      continuous_const.mul (hDiv.norm.add hCurl.norm)
    exact le_of_tendsto_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim)
      (hRhs.continuousAt.tendsto.comp hlim) fun n => hEstimate (fₙ n) (hfₙ n) (Jₙ n) (hJₙ n)

#print axioms the_same_signed_coulomb_rows_are_the_actual_div_and_curl_rows
#print axioms the_same_compact_finite_dimensional_fields_have_their_actual_p3_div_curl_bound

end KnotHolonomy.ProofExecution20261113.OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate

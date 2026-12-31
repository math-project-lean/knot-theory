import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 half atBoundary flatBasis)
open OriginalCompactFieldsHaveTheirActualP3DivCurlEstimate (divergence curl)
open OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl (V)

def halfVolume : Measure E := (volume : Measure E).restrict half

abbrev HalfLp := Lp V 3 halfVolume
abbrev Values := Fin 4 → HalfLp
abbrev Jets := Fin 4 → Fin 4 → HalfLp
abbrev Coefficients := Fin 4 → Fin 4 → E → ℝ

def coefficientBound (a : Coefficients) (K : ℝ) : Prop :=
  ∀ i j, AEStronglyMeasurable (a i j) halfVolume ∧ (∀ᵐ x ∂halfVolume, |a i j x| ≤ K)

def divergenceDefect (u : Values) (J : Jets) (D : HalfLp)
    (lower principal : Coefficients) : Prop :=
  ∀ᵐ x ∂halfVolume, (divergence J) x =
    D x - (∑ i : Fin 4, ∑ j : Fin 4, lower i j x • u j x) -
      (∑ i : Fin 4, ∑ j : Fin 4, principal i j x • J i j x)

def curlTransport (J R : Jets) (A : Coefficients) : Prop :=
  ∀ i j, ∀ᵐ x ∂halfVolume,
    curl J i j x = ∑ k : Fin 4, ∑ l : Fin 4, (A k i x * A l j x) • R k l x

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem the_actual_half_space_scalar_coefficient_has_its_bounded_lp_product :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (a : E → ℝ) (u : HalfLp) (K : ℝ),
    AEStronglyMeasurable a halfVolume → 0 ≤ K →
    (∀ᵐ x ∂halfVolume, |a x| ≤ K) →
    ∃ w : HalfLp, (fun x : E => w x) =ᵐ[halfVolume] (fun x => a x • u x) ∧ ‖w‖ ≤ K * ‖u‖ := by
  intro a u K hMeas _ hBound
  let f (x : E) := a x • u x
  have hF : AEStronglyMeasurable f halfVolume :=
    hMeas.smul (Lp.aestronglyMeasurable u)
  have hBoundF : ∀ᵐ x ∂halfVolume, ‖f x‖ ≤ K * ‖u x‖ := by
    filter_upwards [hBound] with x hx
    exact (norm_smul (a x) (u x)).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hf : MemLp f 3 halfVolume := (Lp.memLp u).of_le_mul hF hBoundF
  let w := hf.toLp f
  have hw : (fun x : E => w x) =ᵐ[halfVolume] f := hf.coeFn_toLp
  refine ⟨w, hw, Lp.norm_le_mul_norm_of_ae_le_mul (g := u) ?_⟩
  filter_upwards [hw,hBoundF] with x hx hp
  rw [hx]
  exact hp

private theorem sum_read (w : Fin 4 → HalfLp) (f : Fin 4 → E → V)
    (hw : ∀ i, (fun x : E => w i x) =ᵐ[halfVolume] f i) :
    (fun x : E => (∑ i : Fin 4, w i) x) =ᵐ[halfVolume]
      fun x => ∑ i : Fin 4, f i x := by
  have hAll : ∀ᵐ x ∂halfVolume, ∀ i : Fin 4, w i x = f i x :=
    Filter.eventually_all.2 hw
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w,hAll] with x hx h
  rw [hx]
  simp only [Finset.sum_apply, h]

private theorem coefficient_sum (a : Coefficients) (v : Jets) (K N : ℝ)
    (hK : 0 ≤ K) (ha : coefficientBound a K) (hv : ∀ i j, ‖v i j‖ ≤ N) :
    ∃ w : HalfLp,
      (fun x : E => w x) =ᵐ[halfVolume]
        (fun x => ∑ i : Fin 4, ∑ j : Fin 4, a i j x • v i j x) ∧
      ‖w‖ ≤ 16 * K * N := by
  choose w hw hNorm using fun i j =>
    the_actual_half_space_scalar_coefficient_has_its_bounded_lp_product
      (a i j) (v i j) K (ha i j).1 hK (ha i j).2
  have hRead (i : Fin 4) :
      (fun x : E => (∑ j : Fin 4, w i j) x) =ᵐ[halfVolume]
        fun x => ∑ j : Fin 4, a i j x • v i j x :=
    sum_read (w i) (fun j x => a i j x • v i j x) (hw i)
  refine ⟨∑ i : Fin 4, ∑ j : Fin 4, w i j,
    sum_read (fun i => ∑ j : Fin 4, w i j) (fun i x => ∑ j : Fin 4, a i j x • v i j x) hRead, ?_⟩
  calc
    _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4, w i j‖ := norm_sum_le Finset.univ (fun i : Fin 4 => ∑ j : Fin 4, w i j)
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, K * N := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le Finset.univ (w i)).trans
      exact Finset.sum_le_sum fun j _ =>
        (hNorm i j).trans (mul_le_mul_of_nonneg_left (hv i j) hK)
    _ = _ := by
      norm_num [Finset.sum_const]
      ring

theorem the_same_half_space_divergence_has_its_actual_defect_bound :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (u : Values) (J : Jets) (D : HalfLp) (lower principal : Coefficients) (B ε : ℝ),
    0 ≤ B → 0 ≤ ε → coefficientBound lower B → coefficientBound principal ε →
    divergenceDefect u J D lower principal →
    ‖divergence J‖ ≤ ‖D‖ + 16 * B * ‖u‖ + 16 * ε * ‖J‖ := by
  intro u J D lower principal B ε hB hε hLower hPrincipal hDefect
  obtain ⟨L,hReadL,hNormL⟩ := coefficient_sum lower (fun _ j => u j) B ‖u‖ hB hLower
    (fun _ j => norm_le_pi_norm u j)
  obtain ⟨P,hReadP,hNormP⟩ := coefficient_sum principal J ε ‖J‖ hε hPrincipal
    (fun i j => (norm_le_pi_norm (J i) j).trans (norm_le_pi_norm J i))
  have hEq : divergence J = D - L - P := by
    apply Lp.ext
    filter_upwards [hDefect, hReadL, hReadP, Lp.coeFn_sub D L, Lp.coeFn_sub (D - L) P]
      with x hx hL hP hDL hDLP
    change (D - L) x = D x - L x at hDL
    change (D - L - P) x = (D - L) x - P x at hDLP
    rw [hDLP, hDL, hL, hP]
    exact hx
  rw [hEq]
  calc
    _ ≤ ‖D - L‖ + ‖P‖ := norm_sub_le (D - L) P
    _ ≤ _ := add_le_add ((norm_sub_le D L).trans (add_le_add_right hNormL ‖D‖)) hNormP

theorem the_actual_half_space_curl_transport_has_both_jacobian_factors :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (J R : Jets) (A : Coefficients) (M : ℝ),
    0 ≤ M → coefficientBound A M → curlTransport J R A →
    ‖curl J‖ ≤ 16 * M ^ 2 * ‖R‖ := by
  intro J R A M hM hA hTransport
  have hBound : 0 ≤ 16 * M ^ 2 * ‖R‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hBound).2
  intro j
  let coeff (k l : Fin 4) (x : E) := A k i x * A l j x
  have hCoeff : coefficientBound coeff (M ^ 2) := by
    intro k l
    refine ⟨(hA k i).1.mul (hA l j).1,?_⟩
    filter_upwards [(hA k i).2, (hA l j).2] with x hk hl
    change |A k i x * A l j x| ≤ M ^ 2
    rw [abs_mul, pow_two]
    exact mul_le_mul hk hl (abs_nonneg _) hM
  obtain ⟨w,hRead,hNorm⟩ := coefficient_sum coeff R (M ^ 2) ‖R‖ (sq_nonneg M)
    hCoeff (fun k l => (norm_le_pi_norm (R k) l).trans (norm_le_pi_norm R k))
  have hEq : curl J i j = w := by
    apply Lp.ext
    filter_upwards [hTransport i j, hRead] with x hx hw
    exact hx.trans hw.symm
  rw [hEq]
  exact hNorm

theorem the_same_half_space_absorbs_its_small_principal_coefficient :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (u : Values) (J R : Jets) (D : HalfLp) (lower principal A : Coefficients) (C B ε M : ℝ),
    0 < C → 0 ≤ B → 0 ≤ ε → 0 ≤ M → 16 * C * ε ≤ 1 / 2 →
    coefficientBound lower B → coefficientBound principal ε → coefficientBound A M →
    divergenceDefect u J D lower principal → curlTransport J R A →
    ‖J‖ ≤ C * (‖divergence J‖ + ‖curl J‖) →
    ‖J‖ ≤ (2 * C) * (‖D‖ + 16 * M ^ 2 * ‖R‖ + 16 * B * ‖u‖) := by
  intro u J R D lower principal A C B ε M hC hB hε hM hSmall hLower hPrincipal hA hDef hTransport hFlat
  have hd := the_same_half_space_divergence_has_its_actual_defect_bound
    u J D lower principal B ε hB hε hLower hPrincipal hDef
  have hc := the_actual_half_space_curl_transport_has_both_jacobian_factors J R A M hM hA hTransport
  let rhs := ‖D‖ + 16 * M ^ 2 * ‖R‖ + 16 * B * ‖u‖
  have hFirst : ‖J‖ ≤ C * rhs + (16 * C * ε) * ‖J‖ := by
    calc
      _ ≤ C * ((‖D‖ + 16 * B * ‖u‖ + 16 * ε * ‖J‖) + 16 * M ^ 2 * ‖R‖) :=
        hFlat.trans (mul_le_mul_of_nonneg_left (add_le_add hd hc) hC.le)
      _ = _ := by dsimp [rhs]; ring
  have hHalf : ‖J‖ ≤ C * rhs + (1 / 2) * ‖J‖ :=
    hFirst.trans (add_le_add_right (mul_le_mul_of_nonneg_right hSmall (norm_nonneg J)) _)
  calc
    _ ≤ 2 * (C * rhs) := by linarith only [hHalf]
    _ = _ := (mul_assoc 2 C rhs).symm

theorem the_actual_half_space_physical_p3_estimate_uses_the_same_normal_zero_graph :
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let ν := halfVolume
  let ν₀ : Measure E3 := volume
  let dd := fun (f : E → ℝ) (j : Fin 4) (x : E) => fderiv ℝ f x (flatBasis j)
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : Fin 4 → E → V) (Jraw : Fin 4 → Fin 4 → E → V) (tr : Fin 4 → E3 → V) (J : Jets),
      (∀ i, MemLp (a i) 3 ν ∧ MemLp (tr i) 3 ν₀) →
      (∀ j i, MemLp (Jraw j i) 3 ν ∧ (fun x : E => J j i x) =ᵐ[ν] Jraw j i) →
      (∀ (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ j i : Fin 4,
        Integrable (fun x : E => ψ x • Jraw j i x) ν ∧
        Integrable (fun x : E => dd ψ j x • a i x) ν ∧
        Integrable (fun y : E3 => ψ (atBoundary y) • tr i y) ν₀ ∧
        (∫ x : E, ψ x • Jraw j i x ∂ν) + (∫ x : E, dd ψ j x • a i x ∂ν) =
          if j = 0 then -(∫ y : E3, ψ (atBoundary y) • tr i y ∂ν₀) else 0) →
      tr 0 =ᵐ[ν₀] (0 : E3 → V) →
      ∀ K : Set E, IsCompact K →
        (∀ i, Function.support (a i) ∩ half ⊆ K) →
        (∀ j i, Function.support (Jraw j i) ∩ half ⊆ K) →
        ∀ (u : Values) (R : Jets) (D : HalfLp) (lower principal A : Coefficients) (B ε M : ℝ),
          (∀ i, (fun x : E => u i x) =ᵐ[ν] a i) →
          0 ≤ B → 0 ≤ ε → 0 ≤ M → 16 * C * ε ≤ 1 / 2 →
          coefficientBound lower B → coefficientBound principal ε → coefficientBound A M →
          divergenceDefect u J D lower principal → curlTransport J R A →
          ‖J‖ ≤ (2 * C) * (‖D‖ + 16 * M ^ 2 * ‖R‖ + 16 * B * ‖u‖) := by
  obtain ⟨C,hC,_,_,hFlat⟩ :=
    OriginalNormalZeroHalfSpaceHasItsActualP3DivCurl.the_same_flat_and_half_space_jets_have_their_actual_p3_div_curl_bound
  refine ⟨C,hC,?_⟩
  intro a Jraw tr J hA hJ hGreen hNormal K hK hSupportA hSupportJ
    u R D lower principal A B ε M _ hB hε hM hSmall hLower hPrincipal hCoefficient hDef hTransport
  exact the_same_half_space_absorbs_its_small_principal_coefficient
    u J R D lower principal A C B ε M hC hB hε hM hSmall hLower hPrincipal hCoefficient hDef hTransport
    (hFlat a Jraw tr J hA hJ hGreen hNormal K hK hSupportA hSupportJ)

#print axioms the_actual_half_space_scalar_coefficient_has_its_bounded_lp_product
#print axioms the_same_half_space_divergence_has_its_actual_defect_bound
#print axioms the_actual_half_space_curl_transport_has_both_jacobian_factors
#print axioms the_same_half_space_absorbs_its_small_principal_coefficient
#print axioms the_actual_half_space_physical_p3_estimate_uses_the_same_normal_zero_graph

end KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceAbsorbsItsActualP3CoefficientDefect

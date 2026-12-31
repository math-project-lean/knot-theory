import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallPerturbationsOfTheFlatCoulombSymbolHaveOneSixthPowerWeakGradientEstimate

open private volume4 Values Jets fourDual threeDual twelveDual holder_of_real ofReal_atLeastOne
  WeakJet weakGraph actual_graph_injective gradientRow_ae
  from KnotHolonomy.ProofExecution20261113.OriginalCoulombCompactCoreHasItsActualP3GradientEstimate

set_option backward.isDefEq.respectTransparency false

-- The coefficients are fixed scalars. In particular no regularity of the inputs
-- beyond the stated membership is needed at either exponent.
private theorem rows_memLp
    {p : ℝ≥0∞}
    {J : Fin 4 → Fin 4 → E4 → ℝ}
    (hJ : ∀ j i, MemLp (J j i) p volume4)
    (k : Fin 4) :
    MemLp (gradientRow J k) p volume4 := by
  let component (j i : Fin 4) (x : E4) :=
    coulombSymbol (Pi.single j (1 : ℝ)) k i * J j i x
  have hComponent (j i : Fin 4) :
      MemLp (component j i) p volume4 :=
    (hJ j i).const_mul (coulombSymbol (Pi.single j 1) k i)
  have hInner (j : Fin 4) :
      MemLp (fun x => ∑ i, component j i x) p volume4 :=
    memLp_finsetSum Finset.univ (f := component j) fun i _ => hComponent j i
  exact memLp_finsetSum Finset.univ
    (f := fun j x => ∑ i, component j i x) fun j _ => hInner j

-- Move the two integrands separately to the representatives used by the
-- Hilbert graph. The test function and the direction of differentiation
-- remain the ones in the hypothesis.
private theorem representatives_are_weak
    {u : Fin 4 → E4 → ℝ}
    {J : Fin 4 → Fin 4 → E4 → ℝ}
    {U : Values 4} {D : Jets 2}
    (hU : ∀ i, (fun x => U i x) =ᵐ[volume4] u i)
    (hD : ∀ j i, (fun x => D j i x) =ᵐ[volume4] J j i)
    (hw : ∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => J j i x * φ x) volume4 ∧
      Integrable (fun x => u i x * derivativeRead φ j x) volume4 ∧
      (∫ x, J j i x * φ x ∂volume4) =
        -(∫ x, u i x * derivativeRead φ j x ∂volume4)) :
    WeakJet U D := by
  intro i j φ hφ hc
  obtain ⟨hLeft, hRight, hIdentity⟩ := hw i j φ hφ hc
  have hL :
      (fun x => D j i x * φ x) =ᵐ[volume4]
        (fun x => J j i x * φ x) := by
    filter_upwards [hD j i] with x hx
    exact congrArg (fun t : ℝ => t * φ x) hx
  have hR :
      (fun x => U i x * derivativeRead φ j x) =ᵐ[volume4]
        (fun x => u i x * derivativeRead φ j x) := by
    filter_upwards [hU i] with x hx
    exact congrArg (fun t : ℝ => t * derivativeRead φ j x) hx
  refine ⟨hLeft.congr hL.symm, hRight.congr hR.symm, ?_⟩
  calc
    (∫ x, D j i x * φ x ∂volume4)
        = (∫ x, J j i x * φ x ∂volume4) := integral_congr_ae hL
    _ = -(∫ x, u i x * derivativeRead φ j x ∂volume4) := hIdentity
    _ = -(∫ x, U i x * derivativeRead φ j x ∂volume4) :=
      congrArg Neg.neg (integral_congr_ae hR).symm

-- Compare the two actual graphs before passing to the sixth power.
private theorem identify_square_jet
    {J : Fin 4 → Fin 4 → E4 → ℝ}
    {U V : Values 4} {D H : Jets 2}
    {F : Values 2}
    (hD : ∀ j i, (fun x => D j i x) =ᵐ[volume4] J j i)
    (hF : ∀ k, (fun x => F k x) =ᵐ[volume4] gradientRow J k)
    (hw : WeakJet U D)
    (hv : WeakJet V H)
    (hr : ∀ k, gradientRow (fun j i x => H j i x) k =ᵐ[volume4]
      (fun x => F k x)) :
    D = H := by
  let w := weakGraph U D hw
  let v := weakGraph V H hv
  have hGraph : w = v := by
    apply actual_graph_injective
    intro k
    change gradientRow (fun j i x => D j i x) k =ᵐ[volume4]
      gradientRow (fun j i x => H j i x) k
    have hOriginal :
        gradientRow (fun j i x => D j i x) k =ᵐ[volume4] gradientRow J k :=
      gradientRow_ae hD k
    have hSupplied :
        gradientRow (fun j i x => H j i x) k =ᵐ[volume4] gradientRow J k :=
      (hr k).trans (hF k)
    exact hOriginal.trans hSupplied.symm
  have hPair : (U, D) = (V, H) :=
    congrArg WithLp.ofLp (congrArg Subtype.val hGraph)
  exact congrArg Prod.snd hPair

-- The operator norm controls the nested maximum. The estimate used in
-- the perturbation hypothesis instead sums all sixteen coordinate norms.
private theorem six_sum_of_readouts
    [Fact (1 ≤ (6 : ℝ≥0∞))]
    {J : Fin 4 → Fin 4 → E4 → ℝ}
    (F : Values 6) (D : Jets 6)
    (hF : ∀ k, (fun x => F k x) =ᵐ[volume4] gradientRow J k)
    (hD : ∀ j i, (fun x => D j i x) =ᵐ[volume4] J j i)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hop : ‖D‖ ≤ K * ‖F‖)
    (hRows : ∀ k, (eLpNorm (gradientRow J k) 6 volume4).toReal ≤ R) :
    (∑ j, ∑ i, (eLpNorm (J j i) 6 volume4).toReal) ≤ 16 * K * R := by
  have hInput : ‖F‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro k
    rw [Lp.norm_def, eLpNorm_congr_ae (hF k)]
    exact hRows k
  have hOutput : ‖D‖ ≤ K * R :=
    hop.trans (mul_le_mul_of_nonneg_left hInput hK)
  have hEntry (j i : Fin 4) :
      (eLpNorm (J j i) 6 volume4).toReal ≤ K * R := by
    calc
      (eLpNorm (J j i) 6 volume4).toReal
          = ‖D j i‖ := by rw [Lp.norm_def, eLpNorm_congr_ae (hD j i)]
      _ ≤ ‖D j‖ := norm_le_pi_norm (D j) i
      _ ≤ ‖D‖ := norm_le_pi_norm D j
      _ ≤ K * R := hOutput
  have hInner (j : Fin 4) :
      (∑ i, (eLpNorm (J j i) 6 volume4).toReal) ≤ 4 * (K * R) := by
    calc
      _ ≤ ∑ _i : Fin 4, K * R := Finset.sum_le_sum fun i _ => hEntry j i
      _ = 4 * (K * R) := by simp
  calc
    _ ≤ ∑ _j : Fin 4, 4 * (K * R) := Finset.sum_le_sum fun j _ => hInner j
    _ = 4 * (4 * (K * R)) := by simp
    _ = 16 * K * R := by ring

-- Increase the constant by one so that the choice of radius also works
-- when the operator norm vanishes.
private theorem absorb_six_sum
    {A B S : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (h : S ≤ (A - 1) * (B + (2 * A)⁻¹ * S)) :
    S ≤ 2 * A * B := by
  have hRadius : 0 < (2 * A)⁻¹ := by positivity
  have hBudget : 0 ≤ B + (2 * A)⁻¹ * S :=
    add_nonneg hB (mul_nonneg hRadius.le hS)
  have hLarger : S ≤ A * (B + (2 * A)⁻¹ * S) :=
    h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hBudget)
  have hHalf : A * ((2 * A)⁻¹ * S) = S / 2 := by
    field_simp
  rw [mul_add, hHalf] at hLarger
  linarith only [hLarger]

theorem the_exact_weak_coulomb_rows_have_a_uniform_sixth_norm_bound_after_absorbing_the_same_small_gradient :
  let μ : Measure E4 := volume
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (u : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      (∀ i, MemLp (u i) 4 μ) →
      (∀ j i, MemLp (J j i) 2 μ ∧ MemLp (J j i) 6 μ) →
      (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => J j i x * φ x) μ ∧
        Integrable (fun x => u i x * derivativeRead φ j x) μ ∧
        (∫ x, J j i x * φ x ∂μ) = -(∫ x, u i x * derivativeRead φ j x ∂μ)) →
      let N := fun v : E4 → ℝ => (eLpNorm v 6 μ).toReal
      ∀ (B : ℝ), 0 ≤ B →
        (∀ k, N (gradientRow J k) ≤ B + δ * (∑ j, ∑ i, N (J j i))) →
        ∑ j, ∑ i, N (J j i) ≤ C * B := by
  let hExponent1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hExponent2 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hExponent3 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hExponent4 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hExponent5 : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hExponent6 : Fact (1 ≤ fourDual) := ofReal_atLeastOne (by norm_num)
  let hExponent7 : Fact (1 ≤ threeDual) := ofReal_atLeastOne (by norm_num)
  let hExponent8 : Fact (1 ≤ twelveDual) := ofReal_atLeastOne (by norm_num)
  let hExponent9 : ENNReal.HolderConjugate 2 2 := by
    simpa only [ENNReal.ofReal_ofNat] using
      holder_of_real (p := 2) (q := 2) (by norm_num) (by norm_num)
  let hExponent10 : ENNReal.HolderConjugate 4 fourDual := by
    simpa only [ENNReal.ofReal_ofNat] using
      holder_of_real (p := 4) (q := 4 / 3) (by norm_num) (by norm_num)
  let hExponent11 : ENNReal.HolderConjugate 3 threeDual := by
    simpa only [ENNReal.ofReal_ofNat] using
      holder_of_real (p := 3) (q := 3 / 2) (by norm_num) (by norm_num)
  let hExponent12 : ENNReal.HolderConjugate 12 twelveDual := by
    simpa only [ENNReal.ofReal_ofNat] using
      holder_of_real (p := 12) (q := 12 / 11) (by norm_num) (by norm_num)
  have supplier :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      2 threeDual fourDual twelveDual
  obtain ⟨_C₂, _C₃, Q₂, _Q₃, G₂, _G₃, G₆, _hC₂, _hC₃, _hQ₂, _hQ₃, _hG₂, _hG₃, _hG₆,
    _hCoreQ, _hCoreG₂, _hCoreG₃, _hCoreG₆, hWeak₂, _hWeak₃, _hCommonG₂₃, hCommonG₂₆,
    _hCommonQ, _hGraphs⟩ := supplier
  let A : ℝ := 16 * ‖G₆‖ + 1
  have hA : 0 < A :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (norm_nonneg _)) zero_lt_one
  have hδ : 0 < (2 * A)⁻¹ := by positivity
  refine ⟨(2 * A)⁻¹, 2 * A, hδ, by positivity, ?_⟩
  intro u J hu hJ hw N B hB hRows
  let g : Fin 4 → E4 → ℝ := gradientRow J
  have hg₂ : ∀ k, MemLp (g k) 2 volume4 :=
    rows_memLp (J := J) fun j i => (hJ j i).1
  have hg₆ : ∀ k, MemLp (g k) 6 volume4 :=
    rows_memLp (J := J) fun j i => (hJ j i).2
  let F₂ : Values 2 := fun k => (hg₂ k).toLp (g k)
  let F₆ : Values 6 := fun k => (hg₆ k).toLp (g k)
  have hF₂ (k : Fin 4) : (fun x => F₂ k x) =ᵐ[volume4] g k :=
    (hg₂ k).coeFn_toLp
  have hF₆ (k : Fin 4) : (fun x => F₆ k x) =ᵐ[volume4] g k :=
    (hg₆ k).coeFn_toLp
  let U : Values 4 := fun i => (hu i).toLp (u i)
  let D : Jets 2 := fun j i => (hJ j i).1.toLp (J j i)
  have hU (i : Fin 4) : (fun x => U i x) =ᵐ[volume4] u i :=
    (hu i).coeFn_toLp
  have hD (j i : Fin 4) : (fun x => D j i x) =ᵐ[volume4] J j i :=
    (hJ j i).1.coeFn_toLp
  have hGraph : WeakJet U D :=
    representatives_are_weak hU hD hw
  have hInverseWeak : WeakJet (Q₂ F₂) (G₂ F₂) :=
    (hWeak₂ F₂).1
  have hInverseRows (k : Fin 4) :
      gradientRow (fun j i x => G₂ F₂ j i x) k =ᵐ[volume4]
        (fun x => F₂ k x) :=
    (hWeak₂ F₂).2 k
  have hIdent : D = G₂ F₂ :=
    identify_square_jet (V := Q₂ F₂) (F := F₂)
      hD hF₂ hGraph hInverseWeak hInverseRows
  have hRead (j i : Fin 4) :
      (fun x => G₆ F₆ j i x) =ᵐ[volume4] J j i := by
    have hSame :
        (fun x => G₂ F₂ j i x) =ᵐ[volume4] fun x => G₆ F₆ j i x :=
      hCommonG₂₆ g hg₂ hg₆ j i
    apply hSame.symm.trans
    rw [← hIdent]
    exact hD j i
  let S := ∑ j, ∑ i, (eLpNorm (J j i) 6 volume4).toReal
  have hNonneg (j i : Fin 4) :
      0 ≤ (eLpNorm (J j i) 6 volume4).toReal :=
    ENNReal.toReal_nonneg
  have hRowSum (j : Fin 4) :
      0 ≤ ∑ i, (eLpNorm (J j i) 6 volume4).toReal :=
    Finset.sum_nonneg fun i _ => hNonneg j i
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun j _ => hRowSum j
  have hR : 0 ≤ B + (2 * A)⁻¹ * S :=
    add_nonneg hB (mul_nonneg hδ.le hS)
  have hInputBudget (k : Fin 4) :
      (eLpNorm (gradientRow J k) 6 volume4).toReal ≤
        B + (2 * A)⁻¹ * S :=
    hRows k
  have hLinearBound :
      ‖G₆ F₆‖ ≤ ‖G₆‖ * ‖F₆‖ :=
    G₆.le_opNorm F₆
  have hEstimate : S ≤ 16 * ‖G₆‖ * (B + (2 * A)⁻¹ * S) :=
    six_sum_of_readouts (J := J) F₆ (G₆ F₆) hF₆ hRead
      (norm_nonneg G₆) hR hLinearBound hInputBudget
  apply absorb_six_sum hA hB hS
  have hCoefficient : A - 1 = 16 * ‖G₆‖ := add_sub_cancel_right _ _
  rw [hCoefficient]
  exact hEstimate

end KnotHolonomy.ProofExecution20261113.OriginalSmallPerturbationsOfTheFlatCoulombSymbolHaveOneSixthPowerWeakGradientEstimate

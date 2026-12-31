import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedPairComparisonsApproachIdentityWithTheirFirstRows

universe u

private theorem chooseUniformRadius
    (ι : Type u) [Fintype ι] (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ A : ι → Matrix2, (∀ i, ‖A i‖ ≤ (C + 1) * δ) → ‖∑ i, A i‖ < ε := by
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let D := 1 + n * (C + 1)
  have hD : 0 < D := by
    unfold D
    have hfactor : 0 ≤ C + 1 := add_nonneg hC zero_le_one
    have htotal : 0 ≤ n * (C + 1) := mul_nonneg hn hfactor
    exact add_pos_of_pos_of_nonneg zero_lt_one htotal
  let δ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  have hbudget : n * ((C + 1) * δ) < ε := by
    calc
      n * ((C + 1) * δ) = (n * (C + 1)) * δ := (mul_assoc _ _ _).symm
      _ < D * δ := by
        apply mul_lt_mul_of_pos_right _ hδ
        exact lt_add_of_pos_left _ zero_lt_one
      _ = ε := mul_div_cancel₀ ε hD.ne'
  refine ⟨δ, hδ, ?_⟩
  intro A hA
  calc
    ‖∑ i, A i‖ ≤ ∑ i, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (C + 1) * δ :=
      Finset.sum_le_sum fun i _ => hA i
    _ = n * ((C + 1) * δ) := by
      calc
        (∑ _i : ι, (C + 1) * δ) =
            (Finset.univ : Finset ι).card • ((C + 1) * δ) :=
          by rw [Finset.sum_const]
        _ = Fintype.card ι • ((C + 1) * δ) := by
          rw [Finset.card_univ]
        _ = n * ((C + 1) * δ) := nsmul_eq_mul _ _
    _ < ε := hbudget

private theorem subtractWeightedIdentity
    {ι : Type u} [Fintype ι] (a : ι → ℝ) (A : ι → Matrix2)
    (ha : ∑ i, a i = 1) :
    (∑ i, a i • A i) - 1 = ∑ i, a i • (A i - 1) := by
  have hunit : (∑ i, a i • (1 : Matrix2)) = 1 := by
    calc
      (∑ i, a i • (1 : Matrix2)) = (∑ i, a i) • (1 : Matrix2) :=
        by rw [Finset.sum_smul]
      _ = (1 : ℝ) • (1 : Matrix2) := by rw [ha]
      _ = 1 := one_smul ℝ _
  calc
    (∑ i, a i • A i) - 1 =
        (∑ i, a i • A i) - ∑ i, a i • (1 : Matrix2) := by
          rw [hunit]
    _ = ∑ i, (a i • A i - a i • (1 : Matrix2)) :=
      (Finset.sum_sub_distrib (fun i => a i • A i) (fun i => a i • (1 : Matrix2))).symm
    _ = ∑ i, a i • (A i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (smul_sub _ _ _).symm

private theorem weightedDerivativeAt
    {ι : Type u} [Fintype ι] (w : ι → E4 → ℝ) (h : ι → E4 → Matrix2)
    (x v : E4)
    (hw : ∀ i, DifferentiableAt ℝ (w i) x)
    (hh : ∀ i, DifferentiableAt ℝ (h i) x) :
    fderiv ℝ (fun y => ∑ i, w i y • h i y) x v =
      ∑ i, (fderiv ℝ (w i) x v • h i x +
        w i x • fderiv ℝ (h i) x v) := by
  let A : ι → E4 → Matrix2 := fun i y => w i y • h i y
  have hA : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (A i) x := by
    intro i _
    have hwi : DifferentiableAt ℝ (w i) x := hw i
    have hhi : DifferentiableAt ℝ (h i) x := hh i
    exact hwi.smul hhi
  have hsum :
      fderiv ℝ (fun y => ∑ i, A i y) x v =
        ∑ i, fderiv ℝ (A i) x v := by
    have heq := congrArg (fun L : E4 →L[ℝ] Matrix2 => L v)
      (fderiv_fun_sum hA)
    exact heq.trans (by simp only [_root_.sum_apply])
  refine hsum.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hprod :
      fderiv ℝ (A i) x v =
        w i x • fderiv ℝ (h i) x v + fderiv ℝ (w i) x v • h i x :=
    congrArg (fun L : E4 →L[ℝ] Matrix2 => L v)
      ((hw i).hasFDerivAt.smul (hh i).hasFDerivAt).fderiv
  exact hprod.trans (add_comm _ _)

private theorem cancelConstantDerivative
    {ι : Type u} [Fintype ι] (L : ι → E4 →L[ℝ] ℝ)
    (A B : ι → Matrix2) (v : E4)
    (hL : (∑ i, L i) = 0) :
    (∑ i, (L i v • A i + B i)) =
      ∑ i, (L i v • (A i - 1) + B i) := by
  have heval : (∑ i, L i v) = 0 := by
    have heq := congrArg (fun T : E4 →L[ℝ] ℝ => T v) hL
    calc
      (∑ i, L i v) = (∑ i, L i) v := by
        simp only [_root_.sum_apply]
      _ = (0 : E4 →L[ℝ] ℝ) v := heq
      _ = 0 := rfl
  have hzero : (∑ i, L i v • (1 : Matrix2)) = 0 := by
    calc
      (∑ i, L i v • (1 : Matrix2)) =
          (∑ i, L i v) • (1 : Matrix2) :=
        by rw [Finset.sum_smul]
      _ = (0 : ℝ) • (1 : Matrix2) := by rw [heval]
      _ = 0 := zero_smul ℝ _
  have hsub :
      (∑ i, L i v • (A i - 1)) = ∑ i, L i v • A i := by
    calc
      (∑ i, L i v • (A i - 1)) =
          ∑ i, (L i v • A i - L i v • (1 : Matrix2)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact smul_sub _ _ _
      _ = (∑ i, L i v • A i) - ∑ i, L i v • (1 : Matrix2) :=
        Finset.sum_sub_distrib (fun i => L i v • A i) (fun i => L i v • (1 : Matrix2))
      _ = ∑ i, L i v • A i := by rw [hzero, sub_zero]
  calc
    (∑ i, (L i v • A i + B i)) =
        (∑ i, L i v • A i) + ∑ i, B i :=
      Finset.sum_add_distrib
    _ = (∑ i, L i v • (A i - 1)) + ∑ i, B i := by
      rw [hsub]
    _ = ∑ i, (L i v • (A i - 1) + B i) :=
      Finset.sum_add_distrib.symm

private theorem weightedFirstJetBound
    {C δ a : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (L : E4 →L[ℝ] ℝ) (hL : ‖L‖ ≤ C)
    (A : Matrix2) (hA : ‖A‖ < δ)
    (B : E4 →L[ℝ] Matrix2)
    (hB : ∀ k, ‖B (S4StereographicMetric.basis k)‖ < δ) :
    ‖a • A‖ ≤ (C + 1) * δ ∧
    ∀ k, ‖L (S4StereographicMetric.basis k) • A +
        a • B (S4StereographicMetric.basis k)‖ ≤ (C + 1) * δ := by
  have haNorm : ‖a‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ha]
    exact ha'
  have hscale : ∀ T : Matrix2, ‖T‖ < δ → ‖a • T‖ ≤ δ := by
    intro T hT
    calc
      ‖a • T‖ = ‖a‖ * ‖T‖ := norm_smul _ _
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right haNorm (norm_nonneg _)
      _ = ‖T‖ := one_mul _
      _ ≤ δ := hT.le
  constructor
  · calc
      ‖a • A‖ ≤ δ := hscale A hA
      _ ≤ (C + 1) * δ := by
        rw [add_mul, one_mul]
        exact le_add_of_nonneg_left (mul_nonneg hC hδ.le)
  intro k
  let v := S4StereographicMetric.basis k
  have hv : ‖v‖ = 1 := by
    simp [v, S4StereographicMetric.basis]
  have hLv : ‖L v‖ ≤ C := by
    calc
      ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ = ‖L‖ := by rw [hv, mul_one]
      _ ≤ C := hL
  have hleft : ‖L v • A‖ ≤ C * δ := by
    calc
      ‖L v • A‖ = ‖L v‖ * ‖A‖ := norm_smul _ _
      _ ≤ C * ‖A‖ := mul_le_mul_of_nonneg_right hLv (norm_nonneg _)
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hA.le hC
  have hright : ‖a • B v‖ ≤ δ := hscale (B v) (hB k)
  calc
    ‖L v • A + a • B v‖ ≤ ‖L v • A‖ + ‖a • B v‖ :=
      norm_add_le _ _
    _ ≤ C * δ + δ := add_le_add hleft hright
    _ = (C + 1) * δ := by rw [add_mul, one_mul]

theorem one_radius_for_all_windows_turns_the_partition_identity_and_zero_derivative_into_a_small_first_jet :
  ∀ {ι : Type u} [Fintype ι] (C : ℝ), 0 ≤ C →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (W : Set E4) (w : ι → E4 → ℝ) (h : ι → E4 → Matrix2),
      let e := S4StereographicMetric.basis
      let H := fun x => ∑ i, w i x • h i x
      IsOpen W →
      (∀ i, ContDiffOn ℝ ∞ (w i) W ∧ ∀ x ∈ W, 0 ≤ w i x ∧ w i x ≤ 1 ∧
        ‖fderiv ℝ (w i) x‖ ≤ C) →
      (∀ x ∈ W, (∑ i, w i x) = 1 ∧ (∑ i, fderiv ℝ (w i) x) = 0) →
      (∀ i, ContDiffOn ℝ 1 (h i) W ∧ ∀ x ∈ W, ‖h i x - 1‖ < δ ∧
        ∀ k, ‖fderiv ℝ (h i) x (e k)‖ < δ) →
      ContDiffOn ℝ 1 H W ∧
      ∀ x ∈ W,
        H x - 1 = ∑ i, w i x • (h i x - 1) ∧
        ‖H x - 1‖ < ε ∧
        ∀ k, fderiv ℝ H x (e k) =
          ∑ i, (fderiv ℝ (w i) x (e k) • (h i x - 1) +
            w i x • fderiv ℝ (h i) x (e k)) ∧
          ‖fderiv ℝ H x (e k)‖ < ε := by
  intro ι inst C hC ε hε
  obtain ⟨δ, hδ, hsum⟩ := chooseUniformRadius ι C ε hC hε
  refine ⟨δ, hδ, ?_⟩
  intro W w h e H hW hw hpartition hh
  have hwOne : ∀ i, ContDiffOn ℝ 1 (w i) W := by
    intro i
    exact (hw i).1.of_le (by simp)
  have hH : ContDiffOn ℝ 1 H W := by
    refine ContDiffOn.sum (f := fun i y => w i y • h i y)
      (s := Finset.univ) ?_
    intro i _
    exact (hwOne i).smul (hh i).1
  refine ⟨hH, ?_⟩
  intro x hx
  obtain ⟨hunit, hzero⟩ := hpartition x hx
  have hvalue :
      H x - 1 = ∑ i, w i x • (h i x - 1) :=
    subtractWeightedIdentity (fun i => w i x) (fun i => h i x) hunit
  have hterms : ∀ i,
      ‖w i x • (h i x - 1)‖ ≤ (C + 1) * δ ∧
      ∀ k, ‖fderiv ℝ (w i) x (e k) • (h i x - 1) +
        w i x • fderiv ℝ (h i) x (e k)‖ ≤ (C + 1) * δ := by
    intro i
    obtain ⟨ha, ha', hdw⟩ := (hw i).2 x hx
    obtain ⟨hsmall, hdsmall⟩ := (hh i).2 x hx
    exact weightedFirstJetBound hC hδ ha ha'
      (fderiv ℝ (w i) x) hdw
      (h i x - 1) hsmall
      (fderiv ℝ (h i) x) hdsmall
  have hvalueNorm : ‖H x - 1‖ < ε := by
    rw [hvalue]
    exact hsum (fun i => w i x • (h i x - 1)) (fun i => (hterms i).1)
  refine ⟨hvalue, hvalueNorm, ?_⟩
  have hmem : W ∈ 𝓝 x := hW.mem_nhds hx
  have hdw : ∀ i, DifferentiableAt ℝ (w i) x := by
    intro i
    have hwithin : DifferentiableWithinAt ℝ (w i) W x :=
      (hwOne i).differentiableOn_one x hx
    exact hwithin.differentiableAt hmem
  have hdh : ∀ i, DifferentiableAt ℝ (h i) x := by
    intro i
    have hwithin : DifferentiableWithinAt ℝ (h i) W x :=
      (hh i).1.differentiableOn_one x hx
    exact hwithin.differentiableAt hmem
  intro k
  have hrow :
      fderiv ℝ H x (e k) =
        ∑ i, (fderiv ℝ (w i) x (e k) • (h i x - 1) +
          w i x • fderiv ℝ (h i) x (e k)) := by
    calc
      fderiv ℝ H x (e k) =
          ∑ i, (fderiv ℝ (w i) x (e k) • h i x +
            w i x • fderiv ℝ (h i) x (e k)) :=
        weightedDerivativeAt w h x (e k) hdw hdh
      _ = ∑ i, (fderiv ℝ (w i) x (e k) • (h i x - 1) +
            w i x • fderiv ℝ (h i) x (e k)) :=
        cancelConstantDerivative
          (fun i => fderiv ℝ (w i) x)
          (fun i => h i x)
          (fun i => w i x • fderiv ℝ (h i) x (e k))
          (e k) hzero
  refine ⟨hrow, ?_⟩
  rw [hrow]
  exact hsum
    (fun i => fderiv ℝ (w i) x (e k) • (h i x - 1) +
      w i x • fderiv ℝ (h i) x (e k))
    (fun i => (hterms i).2 k)

end KnotHolonomy.ProofExecution20261113.OriginalWeightedPairComparisonsApproachIdentityWithTheirFirstRows

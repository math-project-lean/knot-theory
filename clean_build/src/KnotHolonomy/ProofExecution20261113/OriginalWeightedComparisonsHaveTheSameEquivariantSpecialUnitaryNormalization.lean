import KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge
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
open private quaternionicCoefficients quaternionic_coefficients_su2 normalizeQuaternionic
  normalizedQuaternionic_is_unit normalizeQuaternionic_twosided normalizeQuaternionic_one
  normalizeQuaternionic_smooth_at determinant_positive_near_unit from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedInfinityTransitionsGlueTheirActualSmallAnnularGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization

universe u

/-- Changing the two frames does not alter the determinant, even before
we impose the quaternionic relations or the positivity hypothesis. -/
private theorem transport_normalization
    (L R : SU2) (M : Matrix2) :
    ((L : Matrix2) * M * (R : Matrix2)).det = M.det ∧
    normalizeQuaternionic ((L : Matrix2) * M * (R : Matrix2)) =
      (L : Matrix2) * normalizeQuaternionic M * (R : Matrix2) := by
  have hL : (L : Matrix2).det = 1 :=
    L.property.2
  have hR : (R : Matrix2).det = 1 :=
    R.property.2
  constructor
  · calc
      ((L : Matrix2) * M * (R : Matrix2)).det =
          ((L : Matrix2) * M).det * (R : Matrix2).det :=
        Matrix.det_mul _ _
      _ = (L : Matrix2).det * M.det * (R : Matrix2).det := by
        rw [Matrix.det_mul]
      _ = M.det := by
        rw [hL, hR, one_mul, mul_one]
  · exact normalizeQuaternionic_twosided L R M

/-- Real coefficients preserve the quaternionic equations. Transport
acts on each summand before taking the very same finite sum. -/
private theorem transport_real_blend
    {ι : Type u} [Fintype ι] (w : ι → ℝ) (U : ι → SU2) :
    let Q := ∑ i, w i • (U i : Matrix2)
    0 < Q.det.re →
      normalizeQuaternionic Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ L R : SU2,
        let A := ∑ i, w i • ((L * U i * R : SU2) : Matrix2)
        A = (L : Matrix2) * Q * (R : Matrix2) ∧
        A.det = Q.det ∧
        normalizeQuaternionic A =
          (L : Matrix2) * normalizeQuaternionic Q * (R : Matrix2) := by
  intro Q hpos
  have hterm : ∀ i : ι, w i • (U i : Matrix2) ∈ quaternionicCoefficients := by
    intro i
    have hU : (U i : Matrix2) ∈ quaternionicCoefficients :=
      quaternionic_coefficients_su2 (U i)
    exact quaternionicCoefficients.smul_mem (w i) hU
  have hQ : Q ∈ quaternionicCoefficients := by
    change (∑ i, w i • (U i : Matrix2)) ∈ quaternionicCoefficients
    exact quaternionicCoefficients.sum_mem (fun i _ => hterm i)
  refine ⟨normalizedQuaternionic_is_unit Q hQ hpos, ?_⟩
  intro L R A
  have hsingle (i : ι) :
      w i • ((L * U i * R : SU2) : Matrix2) =
        (L : Matrix2) * (w i • (U i : Matrix2)) * (R : Matrix2) := by
    change w i • ((L : Matrix2) * (U i : Matrix2) * (R : Matrix2)) =
      (L : Matrix2) * (w i • (U i : Matrix2)) * (R : Matrix2)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hA : A = (L : Matrix2) * Q * (R : Matrix2) := by
    calc
      A = ∑ i, (L : Matrix2) * (w i • (U i : Matrix2)) * (R : Matrix2) := by
        exact Finset.sum_congr rfl (fun i _ => hsingle i)
      _ = (L : Matrix2) * Q * (R : Matrix2) := by
        dsimp only [Q]
        rw [Matrix.mul_sum, Matrix.sum_mul]
  have htransport := transport_normalization L R Q
  refine ⟨hA, ?_, ?_⟩
  · calc
      A.det = ((L : Matrix2) * Q * (R : Matrix2)).det :=
        congrArg (fun B : Matrix2 => B.det) hA
      _ = Q.det := htransport.1
  · calc
      normalizeQuaternionic A =
          normalizeQuaternionic ((L : Matrix2) * Q * (R : Matrix2)) :=
        congrArg normalizeQuaternionic hA
      _ = (L : Matrix2) * normalizeQuaternionic Q * (R : Matrix2) :=
        htransport.2

/-- The differential is evaluated at a variable matrix in a variable
direction. At the center of the product ball the direction is zero. -/
private theorem small_evaluated_differential
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧
      ∀ M : Matrix2, ‖M - 1‖ < r →
      ∀ X : Matrix2, ‖X‖ < r →
        ‖fderiv ℝ normalizeQuaternionic M X‖ < ε := by
  let center : Matrix2 × Matrix2 := (1, 0)
  let evaluate : Matrix2 × Matrix2 → Matrix2 :=
    fun p => fderiv ℝ normalizeQuaternionic p.1 p.2
  have hpos : 0 < (1 : Matrix2).det.re := by
    simp
  have hsmooth : ContDiffAt ℝ ∞ normalizeQuaternionic (1 : Matrix2) :=
    normalizeQuaternionic_smooth_at 1 hpos
  have hd : ContinuousAt (fderiv ℝ normalizeQuaternionic) (1 : Matrix2) :=
    hsmooth.continuousAt_fderiv (by simp)
  have hbase : ContinuousAt (fun p : Matrix2 × Matrix2 => p.1) center :=
    continuousAt_fst
  have hdir : ContinuousAt (fun p : Matrix2 × Matrix2 => p.2) center :=
    continuousAt_snd
  have hfamily :
      ContinuousAt (fun p : Matrix2 × Matrix2 =>
        fderiv ℝ normalizeQuaternionic p.1) center :=
    hd.comp_of_eq hbase rfl
  have heval : ContinuousAt evaluate center :=
    hfamily.clm_apply hdir
  have hzero : evaluate center = 0 := by
    change fderiv ℝ normalizeQuaternionic (1 : Matrix2) 0 = 0
    exact map_zero _
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp heval ε hε
  refine ⟨r, hr, ?_⟩
  intro M hM X hX
  have hdist : dist (M, X) center < r := by
    change dist (M, X) ((1 : Matrix2), (0 : Matrix2)) < r
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    exact ⟨hM, hX⟩
  have hread : dist (evaluate (M, X)) (evaluate center) < ε :=
    hball hdist
  rw [hzero, dist_zero_right] at hread
  exact hread

/-- Intersect the determinant neighborhood and the two metric estimates.
The resulting radius is independent of the map used to read a row. -/
private theorem common_normalization_radius
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ M : Matrix2, ‖M - 1‖ < δ →
        0 < M.det.re ∧
        ContDiffAt ℝ ∞ normalizeQuaternionic M ∧
        ‖normalizeQuaternionic M - 1‖ < ε ∧
        ∀ X : Matrix2, ‖X‖ < δ →
          ‖fderiv ℝ normalizeQuaternionic M X‖ < ε := by
  obtain ⟨a, ha, hdet⟩ := determinant_positive_near_unit
  have hone : ContDiffAt ℝ ∞ normalizeQuaternionic (1 : Matrix2) :=
    normalizeQuaternionic_smooth_at 1 (by simp)
  obtain ⟨b, hb, hvalue⟩ :=
    Metric.continuousAt_iff.mp hone.continuousAt ε hε
  obtain ⟨c, hc, hrow⟩ := small_evaluated_differential ε hε
  let δ := min a (min b c)
  have hδ : 0 < δ :=
    lt_min ha (lt_min hb hc)
  have hδa : δ ≤ a :=
    min_le_left _ _
  have hδb : δ ≤ b :=
    le_trans (min_le_right a (min b c)) (min_le_left b c)
  have hδc : δ ≤ c :=
    le_trans (min_le_right a (min b c)) (min_le_right b c)
  refine ⟨δ, hδ, ?_⟩
  intro M hM
  have hpositive : 0 < M.det.re :=
    hdet M (lt_of_lt_of_le hM hδa)
  have hsmooth : ContDiffAt ℝ ∞ normalizeQuaternionic M :=
    normalizeQuaternionic_smooth_at M hpositive
  have hdist : dist M (1 : Matrix2) < b := by
    rw [dist_eq_norm]
    exact lt_of_lt_of_le hM hδb
  have hclose : ‖normalizeQuaternionic M - 1‖ < ε := by
    have hread :
        dist (normalizeQuaternionic M) (normalizeQuaternionic (1 : Matrix2)) < ε :=
      hvalue hdist
    rw [normalizeQuaternionic_one, dist_eq_norm] at hread
    exact hread
  refine ⟨hpositive, hsmooth, hclose, ?_⟩
  intro X hX
  have hbase : ‖M - 1‖ < c :=
    lt_of_lt_of_le hM hδc
  have hdir : ‖X‖ < c :=
    lt_of_lt_of_le hX hδc
  exact hrow M hbase X hdir

/-- Evaluate the chain rule on the given vector. Only the image of this
vector under the inner differential has to satisfy the smallness bound. -/
private theorem normalized_composite_row
    (M : Matrix2) (δ ε : ℝ)
    (hsmooth : ContDiffAt ℝ ∞ normalizeQuaternionic M)
    (hrow : ∀ X : Matrix2, ‖X‖ < δ →
      ‖fderiv ℝ normalizeQuaternionic M X‖ < ε)
    (H : E4 → Matrix2) (x : E4) (hx : H x = M)
    (hH : ContDiffAt ℝ 1 H x) :
    ContDiffAt ℝ 1 (normalizeQuaternionic ∘ H) x ∧
    ∀ v : E4, ‖fderiv ℝ H x v‖ < δ →
      fderiv ℝ (normalizeQuaternionic ∘ H) x v =
        fderiv ℝ normalizeQuaternionic M (fderiv ℝ H x v) ∧
      ‖fderiv ℝ (normalizeQuaternionic ∘ H) x v‖ < ε := by
  have houter : ContDiffAt ℝ 1 normalizeQuaternionic (H x) := by
    rw [hx]
    exact hsmooth.of_le (by simp)
  have hcomp : ContDiffAt ℝ 1 (normalizeQuaternionic ∘ H) x :=
    houter.comp x hH
  have hdouter : DifferentiableAt ℝ normalizeQuaternionic (H x) :=
    houter.differentiableAt_one
  have hdinner : DifferentiableAt ℝ H x :=
    hH.differentiableAt_one
  have hchain :
      fderiv ℝ (normalizeQuaternionic ∘ H) x =
        (fderiv ℝ normalizeQuaternionic (H x)).comp (fderiv ℝ H x) :=
    fderiv_comp x hdouter hdinner
  refine ⟨hcomp, ?_⟩
  intro v hv
  have heq :
      fderiv ℝ (normalizeQuaternionic ∘ H) x v =
        fderiv ℝ normalizeQuaternionic M (fderiv ℝ H x v) := by
    calc
      fderiv ℝ (normalizeQuaternionic ∘ H) x v =
          ((fderiv ℝ normalizeQuaternionic (H x)).comp (fderiv ℝ H x)) v :=
        congrArg (fun D : E4 →L[ℝ] Matrix2 => D v) hchain
      _ = fderiv ℝ normalizeQuaternionic (H x) (fderiv ℝ H x v) :=
        ContinuousLinearMap.comp_apply _ _ _
      _ = fderiv ℝ normalizeQuaternionic M (fderiv ℝ H x v) :=
        congrArg (fun P : Matrix2 =>
          fderiv ℝ normalizeQuaternionic P (fderiv ℝ H x v)) hx
  refine ⟨heq, ?_⟩
  calc
    ‖fderiv ℝ (normalizeQuaternionic ∘ H) x v‖ =
        ‖fderiv ℝ normalizeQuaternionic M (fderiv ℝ H x v)‖ :=
      congrArg (fun Y : Matrix2 => ‖Y‖) heq
    _ < ε := hrow (fderiv ℝ H x v) hv

theorem a_finite_real_blend_normalizes_in_both_frames_with_arbitrarily_small_value_and_first_row_errors :
  let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M;
    (∀ (L R : SU2) (M : Matrix2),
      let B := (L : Matrix2) * M * (R : Matrix2)
      B.det = M.det ∧ N B = (L : Matrix2) * N M * (R : Matrix2)) ∧
    (∀ {ι : Type u} [Fintype ι] (w : ι → ℝ) (U : ι → SU2),
      let Q := ∑ i, w i • (U i : Matrix2)
      0 < Q.det.re → N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ L R : SU2,
        let A := ∑ i, w i • ((L * U i * R : SU2) : Matrix2)
        A = (L : Matrix2) * Q * (R : Matrix2) ∧ A.det = Q.det ∧
        N A = (L : Matrix2) * N Q * (R : Matrix2)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : Matrix2, ‖M - 1‖ < δ →
        0 < M.det.re ∧ ContDiffAt ℝ ∞ N M ∧ ‖N M - 1‖ < ε ∧
        (∀ X : Matrix2, ‖X‖ < δ → ‖fderiv ℝ N M X‖ < ε) ∧
        ∀ (H : E4 → Matrix2) (x : E4), H x = M → ContDiffAt ℝ 1 H x →
          ContDiffAt ℝ 1 (N ∘ H) x ∧
          ∀ v : E4, ‖fderiv ℝ H x v‖ < δ →
            fderiv ℝ (N ∘ H) x v = fderiv ℝ N M (fderiv ℝ H x v) ∧
            ‖fderiv ℝ (N ∘ H) x v‖ < ε := by
  intro N
  constructor
  · intro L R M
    exact transport_normalization L R M
  constructor
  · intro ι inst w U
    exact transport_real_blend w U
  intro ε hε
  obtain ⟨δ, hδ, hall⟩ := common_normalization_radius ε hε
  refine ⟨δ, hδ, ?_⟩
  intro M hM
  obtain ⟨hpos, hsmooth, hvalue, hrow⟩ := hall M hM
  refine ⟨hpos, hsmooth, hvalue, hrow, ?_⟩
  intro H x hx hH
  exact normalized_composite_row M δ ε hsmooth hrow H x hx hH

end KnotHolonomy.ProofExecution20261113.OriginalWeightedComparisonsHaveTheSameEquivariantSpecialUnitaryNormalization

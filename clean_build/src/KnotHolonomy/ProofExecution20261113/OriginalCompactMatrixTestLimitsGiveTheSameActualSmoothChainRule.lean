import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOverlapTransfersSameMixedOrderedGaugeJets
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
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactMatrixTestLimitsGiveTheSameActualSmoothChainRule

open private direction_continuous direction_tsupport_subset from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

-- First expand the derivative at a point where the chart is defined.
-- The coordinate of the image vector is the coefficient multiplying
-- the corresponding directional derivative of the outer map.
private theorem matrix_direction_in_chart
    (F : OpenPartialHomeomorph E4 E4)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (g : E4 → Matrix2) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) (hx : x ∈ F.source) :
    DifferentiableAt ℝ (g ∘ F) x ∧
    direction (g ∘ F) i x =
      ∑ j : Fin 4, (fderiv ℝ (fun z => F z) x
        (S4StereographicMetric.basis i)).ofLp j • direction g j (F x) := by
  have hinner : DifferentiableAt ℝ (fun z => F z) x :=
    (hF.differentiableOn (by simp) x hx).differentiableAt
      (F.open_source.mem_nhds hx)
  have houter : DifferentiableAt ℝ g (F x) :=
    hg.differentiable (by simp) (F x)
  refine ⟨houter.comp x hinner, ?_⟩
  let v := fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)
  let L : E4 →L[ℝ] Matrix2 := fderiv ℝ g (F x)
  have hv : (∑ j : Fin 4, v.ofLp j • S4StereographicMetric.basis j) = v := by
    simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    direction (g ∘ F) i x = L v := by
      change fderiv ℝ (g ∘ (fun z => F z)) x (S4StereographicMetric.basis i) = _
      exact congrArg (fun H : E4 →L[ℝ] Matrix2 => H (S4StereographicMetric.basis i))
        (fderiv_comp x houter hinner)
    _ = L (∑ j : Fin 4, v.ofLp j • S4StereographicMetric.basis j) :=
      congrArg L hv.symm
    _ = ∑ j : Fin 4, v.ofLp j • L (S4StereographicMetric.basis j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul L _ _
    _ = _ := rfl

-- For a scalar test supported in O there are no boundary contributions.
-- In particular no extension of the chart as a smooth global map is used.
private theorem local_integration_by_parts
    (O : Set E4) (i : Fin 4) (φ : E4 → ℝ) (u : E4 → Matrix2)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ O)
    (hu : ∀ x ∈ O, DifferentiableAt ℝ u x)
    (hbase : IntegrableOn (fun x => φ x • u x) O volume)
    (hright : IntegrableOn (fun x => direction φ i x • u x) O volume)
    (hleft : IntegrableOn (fun x => φ x • direction u i x) O volume) :
    (∫ x in O, φ x • direction u i x) =
      -(∫ x in O, direction φ i x • u x) := by
  have hzero (x : E4) (hx : x ∉ O) : φ x = 0 := by
    by_contra hn
    exact hx (hs (subset_tsupport φ hn))
  have hdsub : tsupport (direction φ i) ⊆ O :=
    (direction_tsupport_subset i).trans hs
  have hdzero (x : E4) (hx : x ∉ O) : direction φ i x = 0 := by
    by_contra hn
    exact hx (hdsub (subset_tsupport (direction φ i) hn))
  have h0 (x : E4) (hx : x ∉ O) : φ x • u x = 0 := by
    rw [hzero x hx, zero_smul]
  have h1 (x : E4) (hx : x ∉ O) : direction φ i x • u x = 0 := by
    rw [hdzero x hx, zero_smul]
  have h2 (x : E4) (hx : x ∉ O) : φ x • direction u i x = 0 := by
    rw [hzero x hx, zero_smul]
  have hB : Integrable (fun x => φ x • u x) volume :=
    hbase.integrable_of_forall_notMem_eq_zero h0
  have hR : Integrable (fun x => direction φ i x • u x) volume :=
    hright.integrable_of_forall_notMem_eq_zero h1
  have hL : Integrable (fun x => φ x • direction u i x) volume :=
    hleft.integrable_of_forall_notMem_eq_zero h2
  have hglobal :
      (∫ x, φ x • direction u i x) = -(∫ x, direction φ i x • u x) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := φ) (g := u) (v := S4StereographicMetric.basis i)
      hR hL hB (fun x _ => hφ.differentiable (by simp) x)
      (fun x hx => hu x (hs hx))
  calc
    _ = ∫ x, φ x • direction u i x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => φ x • direction u i x) (s := O) h2
    _ = -(∫ x, direction φ i x • u x) := hglobal
    _ = _ := by
      have hrestrict :
          (∫ x in O, direction φ i x • u x) =
            ∫ x, direction φ i x • u x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (f := fun x => direction φ i x • u x) (s := O) h1
      exact congrArg Neg.neg hrestrict.symm

-- Distribute the test before integrating. This form also applies to the
-- limit rows, which are only L² and need not have pointwise derivatives.
private theorem tested_matrix_sum
    (ν : Measure E4) (φ : E4 → ℝ)
    (A : Fin 4 → E4 → ℝ) (R : Fin 4 → E4 → Matrix2)
    (hi : ∀ j, Integrable (fun x => (φ x * A j x) • R j x) ν) :
    Integrable (fun x => φ x • ∑ j : Fin 4, A j x • R j x) ν ∧
      (∫ x, φ x • ∑ j : Fin 4, A j x • R j x ∂ν) =
        ∑ j : Fin 4, ∫ x, (φ x * A j x) • R j x ∂ν := by
  let L := fun (j : Fin 4) (x : E4) => (φ x * A j x) • R j x
  have he :
      (fun x => φ x • ∑ j : Fin 4, A j x • R j x) =
      (fun x => ∑ j : Fin 4, L j x) := by
    funext x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_smul (φ x) (A j x) (R j x)).symm
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin 4)), Integrable (L j) ν :=
    fun j _ => hi j
  constructor
  · rw [he]
    exact integrable_finsetSum Finset.univ hall
  · change (∫ x, (fun z => φ z • ∑ j : Fin 4, A j z • R j z) x ∂ν) = _
    exact (congrArg (fun u : E4 → Matrix2 => ∫ x, u x ∂ν) he).trans
      (integral_finsetSum Finset.univ hall)

private theorem smooth_test_identity
    (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (ho : IsOpen O) (hO : O ⊆ F.source)
    (g : E4 → Matrix2) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ O) :
    let ν := (volume : Measure E4).restrict O
    let A := fun (j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    Integrable (fun x => φ x • g (F x)) ν →
    Integrable (fun x => direction φ i x • g (F x)) ν →
    (∀ j, Integrable (fun x => (φ x * A j x) • direction g j (F x)) ν) →
    (∑ j : Fin 4, ∫ x, (φ x * A j x) • direction g j (F x) ∂ν) =
      -(∫ x, direction φ i x • g (F x) ∂ν) := by
  intro ν A hbase hright hi
  let u : E4 → Matrix2 := g ∘ F
  let R := fun (j : Fin 4) (x : E4) => direction g j (F x)
  let Q := fun x : E4 => ∑ j : Fin 4, A j x • R j x
  have hu (x : E4) (hx : x ∈ O) : DifferentiableAt ℝ u x :=
    (matrix_direction_in_chart F hF g hg i x (hO hx)).1
  have he : (fun x => φ x • Q x) =ᵐ[ν] (fun x => φ x • direction u i x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hxQ : direction u i x = Q x :=
      (matrix_direction_in_chart F hF g hg i x (hO hx)).2
    exact congrArg (fun z : Matrix2 => φ x • z) hxQ.symm
  obtain ⟨hQ, hsum⟩ := tested_matrix_sum ν φ A R hi
  have hleft : Integrable (fun x => φ x • direction u i x) ν :=
    hQ.congr he
  calc
    _ = ∫ x, φ x • Q x ∂ν := hsum.symm
    _ = ∫ x, φ x • direction u i x ∂ν := integral_congr_ae he
    _ = _ := local_integration_by_parts O i φ u hφ hs hu hbase hright hleft

-- Each coefficient is essentially bounded for the restricted measure,
-- so the Jacobian action on the four rows keeps exponent two.
private theorem matrix_row_bound
    (ν : Measure E4) (T : E4 → E4)
    (A : Fin 4 → E4 → ℝ) (D : Fin 4 → E4 → Matrix2)
    (hA : ∀ j, MemLp (A j) ⊤ ν)
    (hD : ∀ j, MemLp (fun x => D j (T x)) 2 ν) :
    MemLp (fun x => ∑ j : Fin 4, A j x • D j (T x)) 2 ν := by
  let B := fun (j : Fin 4) (x : E4) => D j (T x)
  let W := fun (j : Fin 4) (x : E4) => A j x • B j x
  have hterm (j : Fin 4) : MemLp (W j) 2 ν := by
    have hcoeff : MemLp (A j) ⊤ ν := hA j
    have hmatrix : MemLp (B j) 2 ν := hD j
    change MemLp (A j • B j) 2 ν
    exact hcoeff.smul hmatrix
  exact memLp_finsetSum Finset.univ (f := W) (fun j _ => hterm j)

theorem the_same_compact_matrix_limits_pull_back_to_the_actual_weak_chain_rule_on_the_overlap :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4),
    let K := F '' closure O
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict K
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → closure O ⊆ F.source →
    ∀ (f : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
      MemLp f 2 η → (∀ j, MemLp (D j) 2 η) →
      (∃ g : ℕ → E4 → Matrix2,
          (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
          (∀ n, MemLp (g n) 2 η) ∧
          Tendsto (fun n => eLpNorm (fun y => g n y - f y) 2 η) atTop (𝓝 0) ∧
          ∀ j : Fin 4, (∀ n, MemLp (direction (g n) j) 2 η) ∧
            Tendsto (fun n => eLpNorm (fun y => direction (g n) j y - D j y) 2 η) atTop (𝓝 0)) →
      MemLp (fun x => f (F x)) 2 ν ∧
      ∀ i, let Q := fun x => ∑ j : Fin 4, P i j x • D j (F x)
           MemLp Q 2 ν ∧ overlapWeakDerivative O (fun x => f (F x)) Q i := by
  intro F O K ν η P hF hInv ho hBall hs f D hf hD happrox
  obtain ⟨g, hg, hglp, hgconv, hdconv⟩ := happrox
  obtain ⟨_, _, _, _, hP, htransfer⟩ :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hInv ho hBall hs
  obtain ⟨hpull, htest⟩ := htransfer Matrix2
  have hvalue : MemLp (fun x => f (F x)) 2 ν :=
    hpull 2 f hf
  have hrow (j : Fin 4) : MemLp (fun x => D j (F x)) 2 ν :=
    hpull 2 (D j) (hD j)
  refine ⟨hvalue, ?_⟩
  intro i Q
  have hQ : MemLp Q 2 ν :=
    matrix_row_bound ν (fun x => F x) (P i) D (fun j => (hP i j).2) hrow
  refine ⟨hQ, ?_⟩
  intro φ hφ _hcompact hsupport
  have hφc : ContinuousOn φ (closure O) := hφ.continuous.continuousOn
  have hdφc : ContinuousOn (direction φ i) (closure O) :=
    (direction_continuous hφ i).continuousOn
  obtain ⟨_, hbase, _⟩ := htest φ f g hφc hf hglp hgconv
  obtain ⟨hright, hrightSeq, hrightLim⟩ :=
    htest (direction φ i) f g hdφc hf hglp hgconv
  let a := fun (j : Fin 4) (x : E4) => φ x * P i j x
  let R := fun (j : Fin 4) (x : E4) => D j (F x)
  let S := fun (n : ℕ) (j : Fin 4) (x : E4) => direction (g n) j (F x)
  have ha (j : Fin 4) : ContinuousOn (a j) (closure O) :=
    hφc.mul (hP i j).1
  -- The single approximating sequence supplies all four limits.
  have hslot (j : Fin 4) :
      Integrable (fun x => a j x • R j x) ν ∧
      (∀ n, Integrable (fun x => a j x • S n j x) ν) ∧
      Tendsto (fun n => ∫ x, a j x • S n j x ∂ν)
        atTop (𝓝 (∫ x, a j x • R j x ∂ν)) := by
    obtain ⟨hmem, hlim⟩ := hdconv j
    exact htest (a j) (D j) (fun n => direction (g n) j)
      (ha j) (hD j) hmem hlim
  obtain ⟨hleft, hleftEq⟩ :=
    tested_matrix_sum ν φ (P i) R (fun j => (hslot j).1)
  have hleftNorm : Integrable (fun x => ‖φ x • Q x‖) ν :=
    hleft.norm
  have hrightNorm :
      Integrable (fun x => ‖direction φ i x • f (F x)‖) ν :=
    hright.norm
  refine ⟨hleftNorm, hrightNorm, ?_⟩
  let L := fun n : ℕ => ∑ j : Fin 4, ∫ x, a j x • S n j x ∂ν
  let B := fun n : ℕ => -(∫ x, direction φ i x • g n (F x) ∂ν)
  have hsource : O ⊆ F.source := subset_closure.trans hs
  have heq (n : ℕ) : L n = B n := by
    have hslots (j : Fin 4) : Integrable (fun x => a j x • S n j x) ν :=
      (hslot j).2.1 n
    exact smooth_test_identity F O hF ho hsource (g n) (hg n).1
      i φ hφ hsupport (hbase n) (hrightSeq n) hslots
  -- Sum the four limits before identifying the two sides by uniqueness.
  have hpiece (j : Fin 4) :
      Tendsto (fun n => ∫ x, a j x • S n j x ∂ν)
        atTop (𝓝 (∫ x, a j x • R j x ∂ν)) :=
    (hslot j).2.2
  have hL : Tendsto L atTop (𝓝 (∑ j : Fin 4, ∫ x, a j x • R j x ∂ν)) :=
    tendsto_finsetSum Finset.univ (fun j _ => hpiece j)
  have hB : Tendsto B atTop (𝓝 (-(∫ x, direction φ i x • f (F x) ∂ν))) :=
    hrightLim.neg
  have hBL : Tendsto L atTop (𝓝 (-(∫ x, direction φ i x • f (F x) ∂ν))) :=
    hB.congr' (Eventually.of_forall fun n => (heq n).symm)
  calc
    (∫ x, φ x • Q x ∂ν) =
        ∑ j : Fin 4, ∫ x, a j x • R j x ∂ν := hleftEq
    _ = -(∫ x, direction φ i x • f (F x) ∂ν) :=
      tendsto_nhds_unique hL hBL

end KnotHolonomy.ProofExecution20261113.OriginalCompactMatrixTestLimitsGiveTheSameActualSmoothChainRule

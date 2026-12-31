import KnotHolonomy.ProofExecution20261113.OriginalWeakMatrixRowsHaveOneActualCompactSmoothingOperator
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalCompactMatrixTestLimitsGiveTheSameActualSmoothChainRule
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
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
open OriginalWeakMatrixRowsHaveOneActualCompactSmoothingOperator
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalCompactMatrixTestLimitsGiveTheSameActualSmoothChainRule

namespace KnotHolonomy.ProofExecution20261113.OriginalOverlappingCoordinatesTransferEveryActualWeakGaugeRow

open ASDSectors (SU2Model)
open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

-- The coordinates of the pullback are real. Restrict the matrix/operator
-- equivalence to real scalars before using it on the adjoint fiber.
private theorem read_weighted_row
    (c : Fin 4 → ℝ)
    (T : Fin 4 → V) :
    matrixRead (∑ j : Fin 4, c j • T j) =
      ∑ j : Fin 4, c j • matrixRead (T j) := by
  let L : Matrix2 →ₗ[ℝ] (SU2Model →L[ℂ] SU2Model) :=
    matrixOperator.toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ
  let E : V →L[ℝ] (SU2Model →L[ℂ] SU2Model) :=
    ASDAdjoint.AdjointFiber.endInclusion SU2Model
  have hread (v : V) : L (matrixRead v) = E v :=
    matrixOperator_read v
  have hinj : Function.Injective L := by
    intro M N h
    exact matrixOperator.injective h
  apply hinj
  rw [hread, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, hread]

-- Keep left and right multiplication in the order of the gauge equation.
-- The coefficients used for the derivative and both connection rows agree.
private theorem weighted_equation
    (c : Fin 4 → ℝ)
    (Z : Matrix2)
    (D : Fin 4 → Matrix2)
    (A a : Fin 4 → V)
    (heq : ∀ j, D j = Z * matrixRead (A j) - matrixRead (a j) * Z) :
    (∑ j : Fin 4, c j • D j) =
      Z * matrixRead (∑ j : Fin 4, c j • A j) -
        matrixRead (∑ j : Fin 4, c j • a j) * Z := by
  have hterm (j : Fin 4) :
      c j • D j =
        Z * (c j • matrixRead (A j)) -
          (c j • matrixRead (a j)) * Z := by
    rw [heq j, smul_sub, mul_smul_comm, smul_mul_assoc]
  calc
    (∑ j : Fin 4, c j • D j)
        = ∑ j : Fin 4,
            (Z * (c j • matrixRead (A j)) -
              (c j • matrixRead (a j)) * Z) :=
          Finset.sum_congr rfl fun j _ => hterm j
    _ = Z * (∑ j : Fin 4, c j • matrixRead (A j)) -
          (∑ j : Fin 4, c j • matrixRead (a j)) * Z := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = Z * matrixRead (∑ j : Fin 4, c j • A j) -
          matrixRead (∑ j : Fin 4, c j • a j) * Z := by
          rw [read_weighted_row c A, read_weighted_row c a]

-- Fix W only after obtaining the compact image K. In particular no
-- extension across the boundary of the chart is assumed for the weak row.
private theorem limits_on_image
    (W K : Set E4)
    (f : E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2)
    (hW : IsOpen W)
    (hWB : W ⊆ Ball)
    (hK : IsCompact K)
    (hKW : K ⊆ W)
    (hf : MemLp f 2 (volume.restrict W))
    (hD : ∀ j, MemLp (D j) 2 (volume.restrict W) ∧
      overlapWeakDerivative W f (D j) j) :
    let η := (volume : Measure E4).restrict K
    MemLp f 2 η ∧
    (∀ j, MemLp (D j) 2 η) ∧
    ∃ g : ℕ → E4 → Matrix2,
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n, MemLp (g n) 2 η) ∧
      Tendsto
        (fun n => eLpNorm (fun y => g n y - f y) 2 η)
        atTop (𝓝 0) ∧
      ∀ j : Fin 4, (∀ n, MemLp (direction (g n) j) 2 η) ∧
        Tendsto
          (fun n => eLpNorm (fun y => direction (g n) j y - D j y) 2 η)
          atTop (𝓝 0) := by
  intro η
  have hle : η ≤ (volume : Measure E4).restrict W :=
    Measure.restrict_mono hKW le_rfl
  have hfK : MemLp f 2 η :=
    hf.mono_measure hle
  have hDK (j : Fin 4) : MemLp (D j) 2 η :=
    (hD j).1.mono_measure hle
  obtain ⟨S, hrow, _, hjet⟩ :=
    each_compact_physical_window_has_one_matrix_smoothing_sequence_commuting_with_the_actual_weak_directions
      W K hW hWB hK hKW
  let g : ℕ → E4 → Matrix2 := fun n => S n f
  have hreg (n : ℕ) : ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) := by
    obtain ⟨hsmooth, hcompact, _⟩ := (hrow f hf).1 n
    exact ⟨hsmooth, hcompact⟩
  obtain ⟨hg, hconv, hder⟩ := hjet f D hf hD
  exact ⟨hfK, hDK, g, hreg, hg, hconv, hder⟩

-- Both the chart derivative and its point of evaluation here coincide
-- with those in the compact-test limit theorem.
private theorem pull_row
    (F : OpenPartialHomeomorph E4 E4)
    (O : Set E4)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hInv : ContDiffOn ℝ ∞ F.symm F.target)
    (hO : IsOpen O)
    (hOB : O ⊆ Ball)
    (hsource : closure O ⊆ F.source)
    (hK : IsCompact (F '' closure O))
    (W : Set E4)
    (f : E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2)
    (hW : IsOpen W)
    (hWB : W ⊆ Ball)
    (hKW : F '' closure O ⊆ W)
    (hf : MemLp f 2 (volume.restrict W))
    (hD : ∀ j, MemLp (D j) 2 (volume.restrict W) ∧
      overlapWeakDerivative W f (D j) j) :
    let ν := (volume : Measure E4).restrict O
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    MemLp (fun x => f (F x)) 2 ν ∧
    ∀ i, let Q := fun x => ∑ j : Fin 4, P i j x • D j (F x)
         MemLp Q 2 ν ∧ overlapWeakDerivative O (fun x => f (F x)) Q i := by
  obtain ⟨hfK, hDK, hseq⟩ :=
    limits_on_image W (F '' closure O) f D hW hWB hK hKW hf hD
  exact the_same_compact_matrix_limits_pull_back_to_the_actual_weak_chain_rule_on_the_overlap
    F O hF hInv hO hOB hsource f D hfK hDK hseq

-- The gauge representative is only identified with the first L² class
-- almost everywhere. Use the overlap restriction theorem to obtain the
-- weak derivative of that representative, retaining H.2.1 literally.
private theorem gauge_on_ball
    (H : GaugeSecondJet)
    (U : E4 → SU2)
    (hH : weakMatrixSecond H)
    (hU : (fun x => H.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) :
    let f := fun x => (U x : Matrix2)
    let D := fun (j : Fin 4) (x : E4) => H.2.1 j x
    MemLp f ⊤ μ ∧
    MemLp f 2 μ ∧
    ∀ j, MemLp (D j) 2 μ ∧ overlapWeakDerivative Ball f (D j) j := by
  intro f D
  have hopen : IsOpen Ball := Metric.isOpen_ball
  obtain ⟨htop, hweak⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap
      Ball H U hopen (Set.Subset.refl Ball) hH hU
  have hclass : MemLp (fun x => H.1 x) 2 μ :=
    Lp.memLp H.1
  have hf : MemLp f 2 μ :=
    (memLp_congr_ae hU).mp hclass
  exact ⟨htop, hf, hweak⟩

theorem a_genuine_smooth_change_transfers_the_original_matrix_rows_and_the_same_weak_gauge_equation :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4),
    let K := F '' closure O
    let ν := (volume : Measure E4).restrict O
    let η := (volume : Measure E4).restrict K
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → closure O ⊆ F.source →
    (∀ (W : Set E4) (f : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
      IsOpen W → W ⊆ Ball → K ⊆ W →
      MemLp f 2 (volume.restrict W) →
      (∀ j, MemLp (D j) 2 (volume.restrict W) ∧ overlapWeakDerivative W f (D j) j) →
      MemLp (fun x => f (F x)) 2 ν ∧
      ∀ i, let Q := fun x => ∑ j : Fin 4, P i j x • D j (F x)
           MemLp Q 2 ν ∧ overlapWeakDerivative O (fun x => f (F x)) Q i) ∧
    ∀ (H : GaugeSecondJet) (U : E4 → SU2) (A a : Fin 4 → E4 → V),
      let Z := fun x => U (F x)
      let Q := fun i x => ∑ j : Fin 4, P i j x • H.2.1 j (F x)
      let B := fun i x => ∑ j : Fin 4, P i j x • A j (F x)
      let b := fun i x => ∑ j : Fin 4, P i j x • a j (F x)
      K ⊆ Ball → weakMatrixSecond H →
      ((fun x => H.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
      (∀ᵐ x ∂μ, ∀ j, H.2.1 j x =
        (U x : Matrix2) * matrixRead (A j x) - matrixRead (a j x) * (U x : Matrix2)) →
      MemLp (fun x => (Z x : Matrix2)) ⊤ ν ∧
      (∀ i, MemLp (Q i) 2 ν ∧ overlapWeakDerivative O (fun x => (Z x : Matrix2)) (Q i) i) ∧
      (∀ᵐ x ∂ν, ∀ i, Q i x =
        (Z x : Matrix2) * matrixRead (B i x) - matrixRead (b i x) * (Z x : Matrix2)) := by
  intro F O K ν η P hF hInv hO hOB hsource
  obtain ⟨hK, _, _, hnull, _, hpull⟩ :=
    one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F O hF hInv hO hOB hsource
  have hchain := pull_row F O hF hInv hO hOB hsource hK
  refine ⟨hchain, ?_⟩
  intro H U A a Z Q B b hKB hH hU heq
  let f : E4 → Matrix2 := fun y => (U y : Matrix2)
  let D : Fin 4 → E4 → Matrix2 := fun j y => H.2.1 j y
  obtain ⟨htop, hf, hD⟩ := gauge_on_ball H U hH hU

  -- The same compact image is used for the L∞ bound and the null set
  -- of the equation. In particular neither step changes the chart.
  have hle : η ≤ μ :=
    Measure.restrict_mono hKB le_rfl
  have hboundK : MemLp f ⊤ η :=
    htop.mono_measure hle
  have hbound : MemLp (fun x => (Z x : Matrix2)) ⊤ ν :=
    (hpull Matrix2).1 ⊤ f hboundK
  have hopen : IsOpen Ball :=
    Metric.isOpen_ball
  have hdiff :
      ∀ i, MemLp (Q i) 2 ν ∧
        overlapWeakDerivative O (fun x => (Z x : Matrix2)) (Q i) i :=
    (hchain Ball f D hopen (Set.Subset.refl Ball) hKB hf hD).2
  refine ⟨hbound, hdiff, ?_⟩

  -- Pull the single event containing all four row identities. This
  -- allows each fixed x in that event to be used for every direction.
  let rowEvent : E4 → Prop := fun y =>
    ∀ j : Fin 4, D j y =
      f y * matrixRead (A j y) - matrixRead (a j y) * f y
  have hμ : ∀ᵐ y ∂μ, rowEvent y :=
    heq
  have hη : ∀ᵐ y ∂η, rowEvent y :=
    ae_mono hle hμ
  have hν : ∀ᵐ x ∂ν, rowEvent (F x) :=
    hnull rowEvent hη
  filter_upwards [hν] with x hx
  intro i
  let c : Fin 4 → ℝ := fun j => P i j x
  let d : Fin 4 → Matrix2 := fun j => D j (F x)
  let original : Fin 4 → V := fun j => A j (F x)
  let transformed : Fin 4 → V := fun j => a j (F x)
  have hpoint (j : Fin 4) :
      d j = (Z x : Matrix2) * matrixRead (original j) -
        matrixRead (transformed j) * (Z x : Matrix2) :=
    hx j
  have hQ : Q i x = ∑ j : Fin 4, c j • d j :=
    rfl
  have hB : B i x = ∑ j : Fin 4, c j • original j :=
    rfl
  have hb : b i x = ∑ j : Fin 4, c j • transformed j :=
    rfl
  rw [hQ, hB, hb]
  exact weighted_equation c (Z x : Matrix2) d original transformed hpoint


end KnotHolonomy.ProofExecution20261113.OriginalOverlappingCoordinatesTransferEveryActualWeakGaugeRow

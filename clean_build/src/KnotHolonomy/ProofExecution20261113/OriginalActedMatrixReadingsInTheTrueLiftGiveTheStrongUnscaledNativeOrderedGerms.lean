import KnotHolonomy.ProofExecution20261113.OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart
import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongActedMatricesDetermineEveryActualThirdOrderSlotOfTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalAllTheStrongMatrixRowsReadTheSameOrderedWeakGermsInEverySmoothFiniteFrame
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors oneReadTwelve)
open private modelActualEquiv from KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 920000000
set_option maxRecDepth 162000
open OriginalTheFullAffineOneFormReadReturnsItsActualStrongOrderedWordsToTheUnscaledChart OriginalLocalStrongActedMatricesDetermineEveryActualThirdOrderSlotOfTheNativeConnection
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)

namespace KnotHolonomy.ProofExecution20261113.OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms

theorem the_same_strong_matrices_in_the_actual_affine_lift_control_every_unscaled_native_word_locally :
  ∀ (k : ℕ) (x center : V) (L : V ≃L[ℝ] V) (U X : Set V),
    let α := fun z => center + L z
    let μ := (volume : Measure V).restrict U
    let E := ASDAdjoint.AdjointModel
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    IsOpen U → α x ∈ U → IsOpen X → x ∈ X → x ∈ Metric.ball (0 : V) 1 →
    ∀ (T : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) E)
      (J : ℕ → List (Fin 4) → Lp (FullRead 1) 2 μ)
      (c : Fin 4 → ℕ → V → Matrix2) (R : Fin 4 → V → E),
      (∀ n, OrderedWeakJets U k (J n)) →
      (∀ n, (fun z => J n [] z) =ᵐ[μ] fun z => fullTensorCoefficients 1 (T n z)) →
      (∀ j, StrongReadAt k x (c j)) → (∀ j, ContDiffOn ℝ ∞ (R j) X) →
      (∀ n, ∀ᵐ z ∂(volume : Measure V).restrict X, ∀ j,
        matrixRead (T n (α z) (fun _ => L (e j)) + R j z) = c j n z) →
      ∃ W : Set V, IsOpen W ∧ α x ∈ W ∧ W ⊆ U ∧
        ∀ l : List (Fin 4), l.length ≤ k → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun z => J m l z - J n l z) 2 (μ.restrict W) < ENNReal.ofReal ε := by
  intro k x center L U X α μ E e hU hx hX hxX hb T J c R hJ hzero hc hR hmat
  refine the_same_affine_one_form_read_and_every_ordered_word_return_from_small_balls_to_the_actual_native_open_set
    k x center L U hU hx T J hJ hzero ?_
  filter_upwards [the_actual_four_matrix_rows_determine_the_same_full_ordered_connection_jets_on_every_small_physical_ball
    k x X hb hX hxX c R hc hR] with r hr
  intro O ν d hd hd0
  let a := fun (j : Fin 4) (n : ℕ) (z : V) => T n (α z) (fun _ => L (e j))
  have hOX : O ⊆ X := Metric.ball_subset_closedBall.trans hr.1
  refine hr.2 a d hd ?_
  intro n
  have hm : ∀ᵐ z ∂ν, ∀ j, matrixRead (a j n z + R j z) = c j n z :=
    ae_mono (Measure.restrict_mono hOX le_rfl) (hmat n)
  filter_upwards [hm, hd0 n] with z hz hread
  intro j
  refine ⟨hz j, ?_⟩
  intro i
  rw [hread]
  have hw : (fun t : Fin 1 => L (e (![j] t))) = (fun _ : Fin 1 => L (e j)) := by
    funext t
    rewrite [Subsingleton.elim t (0 : Fin 1)]
    rfl
  exact congrArg (fun y : Fin 1 → V =>
    (stdOrthonormalBasis ℝ E).repr (T n (α z) y) i) hw

end KnotHolonomy.ProofExecution20261113.OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms

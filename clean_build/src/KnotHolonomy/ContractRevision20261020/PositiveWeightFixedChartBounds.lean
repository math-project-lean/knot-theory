import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorEvaluationBounds
import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric
import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry

/-! Bounds for the literal coefficients in one fixed native chart.  The
moving preferred chart need not be measurable or continuous: only the
original smooth metric in the fixed chart is used. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

def actualChartTensorFactor (q : M) (p : ℕ) (index : Fin p → Fin n)
    (out : Fin r) (z : Model n) : ℝ :=
  ‖(b.coord out).toContinuousLinearMap‖ *
    ∑ _dummy : Fin p → Fin n,
      ∏ j : Fin p, Real.sqrt (chartMetric g q z (index j) (index j))

theorem actualChartTensorFactor_nonneg (q : M) (p : ℕ) (index : Fin p → Fin n)
    (out : Fin r) (z : Model n) :
    0 ≤ actualChartTensorFactor g b q p index out z := by
  exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ =>
    Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))

theorem actualChartTensorFactor_continuousOn (q : M) (p : ℕ)
    (index : Fin p → Fin n) (out : Fin r) :
    ContinuousOn (actualChartTensorFactor g b q p index out)
      (extChartAt (𝓡 n) q).target := by
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro dummy _
  apply continuousOn_finsetProd
  intro j _
  exact (g.coefficients_smooth q (index j) (index j)).continuousOn.sqrt

def actualChartTensorTotalFactor (q : M) (p : ℕ) (z : Model n) : ℝ :=
  ∑ index : Fin p → Fin n, ∑ out : Fin r,
    actualChartTensorFactor g b q p index out z

theorem actualChartTensorTotalFactor_nonneg (q : M) (p : ℕ) (z : Model n) :
    0 ≤ actualChartTensorTotalFactor g b q p z := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    actualChartTensorFactor_nonneg g b q p _ _ z))

theorem actualChartTensorFactor_le_total (q : M) (p : ℕ)
    (index : Fin p → Fin n) (out : Fin r) (z : Model n) :
    actualChartTensorFactor g b q p index out z ≤
      actualChartTensorTotalFactor g b q p z := by
  calc
    _ ≤ ∑ l : Fin r, actualChartTensorFactor g b q p index l z :=
      Finset.single_le_sum (f := fun l : Fin r => actualChartTensorFactor g b q p index l z)
        (fun l _ => actualChartTensorFactor_nonneg g b q p index l z) (Finset.mem_univ out)
    _ ≤ _ := Finset.single_le_sum
      (f := fun i : Fin p → Fin n => ∑ l : Fin r, actualChartTensorFactor g b q p i l z)
      (fun i _ => Finset.sum_nonneg (fun l _ => actualChartTensorFactor_nonneg g b q p i l z))
      (Finset.mem_univ index)

theorem actualChartTensorTotalFactor_continuousOn (q : M) (p : ℕ) :
    ContinuousOn (actualChartTensorTotalFactor g b q p)
      (extChartAt (𝓡 n) q).target := by
  apply continuousOn_finsetSum
  intro index _
  apply continuousOn_finsetSum
  intro out _
  exact actualChartTensorFactor_continuousOn g b q p index out

variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem actualTensorCoefficient_norm_le (q : M) (z : Model n)
    (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
    (hIso : ∀ v : V ((extChartAt (𝓡 n) q).symm z),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖)
    {p : ℕ} (a : Tensor (n := n) (V := V) p) (index : Fin p → Fin n) (out : Fin r) :
    |CovariantWeakSobolev.tensorCoefficient F b a q index out z| ≤
      actualChartTensorFactor g b q p index out z *
        ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
          ((extChartAt (𝓡 n) q).symm z)‖ := by
  rw [← Real.norm_eq_abs]
  change ‖(b.coord out).toContinuousLinearMap
      ((trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2
        (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))))‖ ≤ _
  calc
    _ ≤ ‖(b.coord out).toContinuousLinearMap‖ *
        ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
          ((extChartAt (𝓡 n) q).symm z) hz.2
          (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))‖ :=
      (b.coord out).toContinuousLinearMap.le_opNorm _
    _ = ‖(b.coord out).toContinuousLinearMap‖ *
        ‖a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j))‖ := by
      rw [hIso]
    _ ≤ ‖(b.coord out).toContinuousLinearMap‖ *
        ((∑ _dummy : Fin p → Fin n,
          ∏ j : Fin p, Real.sqrt (g.tensor ((extChartAt (𝓡 n) q).symm z)
            (chartFrame q z (index j)) (chartFrame q z (index j)))) *
          ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
            ((extChartAt (𝓡 n) q).symm z)‖) :=
      mul_le_mul_of_nonneg_left (actualTensor_evaluation_norm_le F g b a _ _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- A single constant controls all coefficients of all tensors on the given
compact chart set.  Its existence is proved from the original smooth metric. -/
theorem actualTensorCoefficient_compact_bound (q : M) (p : ℕ)
    (C : Set (Model n)) (hC : IsCompact C)
    (hsub : C ⊆ CovariantWeakSobolev.chartDomain F (V := V) q)
    (hIso : ∀ z (hz : z ∈ CovariantWeakSobolev.chartDomain F (V := V) q)
      (v : V ((extChartAt (𝓡 n) q).symm z)),
      ‖(trivializationAt F V q).continuousLinearEquivAt ℝ
        ((extChartAt (𝓡 n) q).symm z) hz.2 v‖ = ‖v‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ (a : Tensor (n := n) (V := V) p)
      (index : Fin p → Fin n) (out : Fin r),
      |CovariantWeakSobolev.tensorCoefficient F b a q index out z| ≤
        B * ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a
          ((extChartAt (𝓡 n) q).symm z)‖ := by
  by_cases hn : C.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hC.exists_isMaxOn hn
      ((actualChartTensorTotalFactor_continuousOn g b q p).mono (fun z hz => (hsub hz).1))
    refine ⟨actualChartTensorTotalFactor g b q p z₀,
      actualChartTensorTotalFactor_nonneg g b q p z₀, ?_⟩
    intro z hz a index out
    exact (actualTensorCoefficient_norm_le g b q z (hsub hz) (hIso z (hsub hz)) a index out).trans
      (mul_le_mul_of_nonneg_right
        ((actualChartTensorFactor_le_total g b q p index out z).trans (hmax hz)) (norm_nonneg _))
  · refine ⟨0, le_rfl, ?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors ASDAdjoint

universe u

/-- The compact bound for the original adjoint bundle.  Its chart norm
preservation is proved from J, and is not an additional analytic assumption. -/
theorem actualAdjointTensorCoefficient_compact_bound
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : SmoothMetric (n := 4) (ASDGeometry.Complement G))
    {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber E) q →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ C, ∀ (a : Tensor (n := 4) (V := Fiber E) p)
        (index : Fin p → Fin 4) (out : Fin r),
        |CovariantWeakSobolev.tensorCoefficient AdjointModel b a q index out z| ≤
          B * ‖CovariantWeakSobolev.weightedTensor AdjointModel g b (fun _ => 1) a
            ((extChartAt (𝓡 4) q).symm z)‖ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q p C hC hsub
  exact actualTensorCoefficient_compact_bound g b q p C hC hsub
    (fun z hz v => NativeAdjointChartIsometry.continuousLinearEquivAt_norm E J q _ hz.2 v)

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

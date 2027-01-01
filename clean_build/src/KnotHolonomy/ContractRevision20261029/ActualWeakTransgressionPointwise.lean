import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1

/-!
Pointwise control of the literal relative Chern--Simons polynomial on the
SAME actual canonical perturbation, its first weak jet, and represented
reference curvature.  Traces and brackets are those of the original
endomorphism fibers; all bounds use their original normalized Frobenius
norm and the actual metric tensor norm.

The displayed coefficient is the usual three signed terms of
2 tr(a wedge Fref) + tr(a wedge Alt(Da)) + (2/3) tr(a wedge [a,a]).
No derivative of this weak polynomial, trace theorem, global Stokes formula,
or framed energy identity is assumed or concluded here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPointwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1

universe u

/-- The exact original trace has the sharp product bound in the original
su(2) normalization. -/
theorem abs_realTraceProduct_le_mul
    (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] (A B : AdjointFiber V) :
    |realTraceProduct V A B| ≤ 2 * ‖A‖ * ‖B‖ := by
  calc
    _ = 2 * |⟪A, B⟫_ℝ| := by
      rw [realTraceProduct_eq, abs_mul]
      norm_num
    _ ≤ 2 * (‖A‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm A B) (by norm_num)
    _ = _ := by ring

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G)

/-- Each actual metric-frame component is controlled by the unchanged
intrinsic coefficient norm, without transferring old vector measurability. -/
theorem oneTensor_metric_value_norm_le
    (a : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ‖a q ![CovariantSobolev.metricFrame g q i]‖ ≤
      ‖nativeTensorCoefficient E J g a q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [nativeTensorCoefficient_norm_eq_original]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖a q ![CovariantSobolev.metricFrame g q i]‖ ^ 2 ≤
    ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q‖ ^ 2
  rw [actualWeightedOneTensor_norm_sq]
  exact Finset.single_le_sum
    (f := fun j : Fin 4 => ‖a q ![CovariantSobolev.metricFrame g q j]‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem twoTensor_metric_value_norm_le
    (a : ASDAdjoint.CovariantTensor E 2) (q : ASDGeometry.Complement G)
    (i j : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ‖a q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j]‖ ≤
      ‖nativeTensorCoefficient E J g a q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [nativeTensorCoefficient_norm_eq_original]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖a q ![CovariantSobolev.metricFrame g q i,
      CovariantSobolev.metricFrame g q j]‖ ^ 2 ≤
    ‖CovariantWeakSobolev.weightedTensor AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a q‖ ^ 2
  rw [actualWeightedTwoTensor_norm_sq]
  calc
    _ ≤ ∑ l : Fin 4, ‖a q ![CovariantSobolev.metricFrame g q i,
        CovariantSobolev.metricFrame g q l]‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun l : Fin 4 => ‖a q ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q l]‖ ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum
      (f := fun k : Fin 4 => ∑ l : Fin 4,
        ‖a q ![CovariantSobolev.metricFrame g q k, CovariantSobolev.metricFrame g q l]‖ ^ 2)
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg _)) (Finset.mem_univ i)

/-- One summand of the actual relative transgression. The antisymmetrized
native first jet and the actual endomorphism commutator are retained. -/
def relativeTransgressionTerm (q : ASDGeometry.Complement G)
    (A B C D D' R : Fiber E q) : ℝ :=
  2 * realTraceProduct (E.Fiber q) A R +
    realTraceProduct (E.Fiber q) A (D - D') +
    (2 / 3 : ℝ) * realTraceProduct (E.Fiber q) A
      (actualCommutator (E.Fiber q) B C)

include J in
theorem abs_relativeTransgressionTerm_le
    (q : ASDGeometry.Complement G) (A B C D D' R : Fiber E q)
    (a da fref : ℝ) (ha : 0 ≤ a) (hda : 0 ≤ da) (hfref : 0 ≤ fref)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a) (hC : ‖C‖ ≤ a)
    (hD : ‖D‖ ≤ da) (hD' : ‖D'‖ ≤ da) (hR : ‖R‖ ≤ fref) :
    |relativeTransgressionTerm E q A B C D D' R| ≤
      4 * (a * fref + a * da + a ^ 3) := by
  have hlin : |realTraceProduct (E.Fiber q) A R| ≤ 2 * a * fref := by
    apply (abs_realTraceProduct_le_mul (E.Fiber q) A R).trans
    gcongr
  have hdiff : ‖D - D'‖ ≤ 2 * da := by
    exact (norm_sub_le D D').trans (by linarith)
  have hder : |realTraceProduct (E.Fiber q) A (D - D')| ≤ 4 * a * da := by
    apply (abs_realTraceProduct_le_mul (E.Fiber q) A (D - D')).trans
    calc
      2 * ‖A‖ * ‖D - D'‖ ≤ 2 * a * (2 * da) := by gcongr
      _ = _ := by ring
  have hbr : ‖actualCommutator (E.Fiber q) B C‖ ≤ 2 * a ^ 2 := by
    apply (norm_actualCommutator_fiber_le_two E J q B C).trans
    calc
      2 * ‖B‖ * ‖C‖ ≤ 2 * a * a := by gcongr
      _ = _ := by ring
  have hcub : |realTraceProduct (E.Fiber q) A
      (actualCommutator (E.Fiber q) B C)| ≤ 4 * a ^ 3 := by
    apply (abs_realTraceProduct_le_mul (E.Fiber q) A _).trans
    calc
      2 * ‖A‖ * ‖actualCommutator (E.Fiber q) B C‖ ≤ 2 * a * (2 * a ^ 2) := by
        gcongr
      _ = _ := by ring
  unfold relativeTransgressionTerm
  calc
    _ ≤ |2 * realTraceProduct (E.Fiber q) A R| +
        |realTraceProduct (E.Fiber q) A (D - D')| +
        |(2 / 3 : ℝ) * realTraceProduct (E.Fiber q) A
          (actualCommutator (E.Fiber q) B C)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = 2 * |realTraceProduct (E.Fiber q) A R| +
        |realTraceProduct (E.Fiber q) A (D - D')| +
        (2 / 3 : ℝ) * |realTraceProduct (E.Fiber q) A
          (actualCommutator (E.Fiber q) B C)| := by
      rw [abs_mul, abs_mul]
      norm_num
    _ ≤ 2 * (2 * a * fref) + 4 * a * da + (2 / 3 : ℝ) * (4 * a ^ 3) := by
      gcongr
    _ ≤ _ := by nlinarith only [pow_nonneg ha 3]

/-- Three signed native trace terms on the actual metric frame. This is
a coefficient of the relative Chern--Simons polynomial itself. -/
def relativeTransgressionMetricCoefficient
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) : ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let v := CovariantSobolev.metricFrame g q
  let t (i j k : Fin 4) := relativeTransgressionTerm E q
    (a q ![v i]) (a q ![v j]) (a q ![v k])
    (da q ![v j, v k]) (da q ![v k, v j]) (Fref q ![v j, v k])
  exact t i j k - t j i k + t k i j

theorem abs_relativeTransgressionMetricCoefficient_le
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) :
    |relativeTransgressionMetricCoefficient E g a da Fref q i j k| ≤
      12 * (‖nativeTensorCoefficient E J g a q‖ *
          ‖nativeTensorCoefficient E J g (fun p => (Fref p).toContinuousMultilinearMap) q‖ +
        ‖nativeTensorCoefficient E J g a q‖ * ‖nativeTensorCoefficient E J g da q‖ +
        ‖nativeTensorCoefficient E J g a q‖ ^ 3) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let v := CovariantSobolev.metricFrame g q
  let A := ‖nativeTensorCoefficient E J g a q‖
  let D := ‖nativeTensorCoefficient E J g da q‖
  let R := ‖nativeTensorCoefficient E J g
    (fun p => (Fref p).toContinuousMultilinearMap) q‖
  have ht (i j k : Fin 4) :
      |relativeTransgressionTerm E q (a q ![v i]) (a q ![v j]) (a q ![v k])
        (da q ![v j, v k]) (da q ![v k, v j]) (Fref q ![v j, v k])| ≤
        4 * (A * R + A * D + A ^ 3) := by
    exact abs_relativeTransgressionTerm_le E J q _ _ _ _ _ _ A D R
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (oneTensor_metric_value_norm_le E J g a q i)
      (oneTensor_metric_value_norm_le E J g a q j)
      (oneTensor_metric_value_norm_le E J g a q k)
      (twoTensor_metric_value_norm_le E J g da q j k)
      (twoTensor_metric_value_norm_le E J g da q k j)
      (twoTensor_metric_value_norm_le E J g
        (fun p => (Fref p).toContinuousMultilinearMap) q j k)
  unfold relativeTransgressionMetricCoefficient
  dsimp only
  have htri (x y z : ℝ) : |x - y + z| ≤ |x| + |y| + |z| := by
    apply (abs_add_le (x - y) z).trans
    exact add_le_add (by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)) le_rfl
  calc
    _ ≤ _ := htri _ _ _
    _ ≤ 4 * (A * R + A * D + A ^ 3) +
        4 * (A * R + A * D + A ^ 3) + 4 * (A * R + A * D + A ^ 3) :=
      add_le_add (add_le_add (ht i j k) (ht j i k)) (ht k i j)
    _ = _ := by dsimp [A, D, R]; ring

variable {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- For every original solution, the already proved integrable majorant
controls the actual native relative transgression coefficients pointwise. -/
theorem actualWeakTransgressionMetricCoefficient_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (i j k : Fin 4) :
    |relativeTransgressionMetricCoefficient S.bundle S.metricData.metric
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) q i j k| ≤
        12 * actualWeakTransgressionMajorant S hS u q :=
  abs_relativeTransgressionMetricCoefficient_le S.bundle S.adjoint S.metricData.metric
    (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
    (referenceCurvature S u) q i j k

#print axioms oneTensor_metric_value_norm_le
#print axioms twoTensor_metric_value_norm_le
#print axioms abs_relativeTransgressionTerm_le
#print axioms abs_relativeTransgressionMetricCoefficient_le
#print axioms actualWeakTransgressionMetricCoefficient_bound
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPointwise
end

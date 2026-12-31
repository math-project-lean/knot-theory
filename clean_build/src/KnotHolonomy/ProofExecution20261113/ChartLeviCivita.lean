import KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
import Mathlib.Data.Matrix.Basis

open scoped BigOperators ContDiff
run_cmd Lean.logInfo "CHART_LC:BEGIN_NOT_PASS"
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.L2Operator
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients

namespace KnotHolonomy.ProofExecution20261113.ChartLeviCivita
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem chartMetric_posDef (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) : (chartMetric g a x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simpa using (chartMetric_symmetric g a x j i)
  · intro v hv
    have h := chartMetric_positive g a x hx v hv
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem chartMetric_inverse_mul (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    (chartMetric g a x)⁻¹ * chartMetric g a x = 1 := by
  apply Matrix.nonsing_inv_mul
  exact (Matrix.isUnit_iff_isUnit_det _).mp (chartMetric_posDef g a x hx).isUnit

theorem chartMetric_mul_inverse (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    chartMetric g a x * (chartMetric g a x)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  exact (Matrix.isUnit_iff_isUnit_det _).mp (chartMetric_posDef g a x hx).isUnit

run_cmd Lean.logInfo "CHART_LC:MATRIX_BOUNDARY_NOT_PASS"

theorem christoffel_lower_symmetric (g : SmoothMetric (n := n) M) (a : M)
    (x : Model n) (out i j : Fin n) :
    christoffel g a x out i j = christoffel g a x out j i := by
  have hs (i j : Fin n) :
      (fun y : Model n => chartMetric g a y i j) =
      (fun y : Model n => chartMetric g a y j i) := by
    funext y
    exact chartMetric_symmetric g a y i j
  unfold christoffel
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l hl
  rw [hs i l, hs j l, hs i j]
  ring

private theorem matrix_det_smooth (A : Model n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Model n))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp_rw [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ hσ
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  intro i hi
  exact hA (σ i) i

private theorem chartMetric_inverse_entry_smooth (g : SmoothMetric (n := n) M)
    (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (chartMetric g a x)⁻¹ i j)
      (extChartAt (𝓡 n) a).target := by
  have hd : ContDiffOn ℝ ∞ (fun x => (chartMetric g a x).det)
      (extChartAt (𝓡 n) a).target :=
    matrix_det_smooth (chartMetric g a) _ (chartMetric_smooth g a)
  have hn : ∀ x ∈ (extChartAt (𝓡 n) a).target, (chartMetric g a x).det ≠ 0 := by
    intro x hx
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (chartMetric_posDef g a x hx).isUnit).ne_zero
  have ha : ContDiffOn ℝ ∞ (fun x => (chartMetric g a x).adjugate i j)
      (extChartAt (𝓡 n) a).target := by
    simp_rw [Matrix.adjugate_apply]
    apply matrix_det_smooth (fun x : Model n =>
      (chartMetric g a x).updateRow j (Pi.single i (1 : ℝ)))
    intro p q
    by_cases hp : p = j
    · subst p
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_apply, hp, ite_false] using chartMetric_smooth g a p q
  have h : ContDiffOn ℝ ∞
      (fun x => ((chartMetric g a x).det)⁻¹ * (chartMetric g a x).adjugate i j)
      (extChartAt (𝓡 n) a).target := (hd.inv hn).mul ha
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using h

theorem christoffel_smooth (g : SmoothMetric (n := n) M) (a : M)
    (out i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => christoffel g a x out i j)
      (extChartAt (𝓡 n) a).target := by
  have hd (p q r : Fin n) :
      ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (fun y => chartMetric g a y p q) x
          (EuclideanSpace.basisFun (Fin n) ℝ r))
        (extChartAt (𝓡 n) a).target := by
    have hf : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => chartMetric g a y p q))
        (extChartAt (𝓡 n) a).target :=
      (chartMetric_smooth g a p q).fderiv_of_isOpen
        (isOpen_extChartAt_target a) (by simp)
    exact hf.clm_apply contDiffOn_const
  unfold christoffel
  apply ContDiffOn.mul contDiffOn_const
  apply ContDiffOn.sum
  intro l hl
  exact (chartMetric_inverse_entry_smooth g a out l).mul
    (((hd l j i).add (hd i l j)).sub (hd i j l))

run_cmd Lean.logInfo "CHART_LC:SMOOTH_BOUNDARY_NOT_PASS"

theorem christoffel_metric_compatible (g : SmoothMetric (n := n) M) (a : M)
    (x : Model n) (hx : x ∈ (extChartAt (𝓡 n) a).target) (i j k : Fin n) :
    fderiv ℝ (fun y => chartMetric g a y j k) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      (∑ l : Fin n, christoffel g a x l i j * chartMetric g a x l k) +
      (∑ l : Fin n, christoffel g a x l i k * chartMetric g a x j l) := by
  let D : Fin n → Fin n → Fin n → ℝ := fun p q r =>
    fderiv ℝ (fun y => chartMetric g a y q r) x
      (EuclideanSpace.basisFun (Fin n) ℝ p)
  have hD (p q r : Fin n) : D p q r = D p r q := by
    have hs : (fun y : Model n => chartMetric g a y q r) =
        (fun y : Model n => chartMetric g a y r q) := by
      funext y
      exact chartMetric_symmetric g a y q r
    simp only [D, hs]
  have hc (b l : Fin n) :
      (∑ o : Fin n, (chartMetric g a x)⁻¹ o l * chartMetric g a x o b) =
        if b = l then 1 else 0 := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A b l)
      (chartMetric_mul_inverse g a x hx)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    calc
      _ = ∑ o : Fin n, chartMetric g a x b o * (chartMetric g a x)⁻¹ o l := by
        apply Finset.sum_congr rfl
        intro o ho
        rw [chartMetric_symmetric g a x o b]
        ring
      _ = _ := h
  have hcontract (f : Fin n → ℝ) (b : Fin n) :
      (∑ o : Fin n, (∑ l : Fin n, (chartMetric g a x)⁻¹ o l * f l) *
        chartMetric g a x o b) = f b := by
    calc
      _ = ∑ l : Fin n, (∑ o : Fin n,
            (chartMetric g a x)⁻¹ o l * chartMetric g a x o b) * f l := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro o ho
        ring
      _ = f b := by simp [hc]
  have hGamma (p q b : Fin n) :
      (∑ o : Fin n, christoffel g a x o p q * chartMetric g a x o b) =
        (1 / 2 : ℝ) * (D p b q + D q p b - D b p q) := by
    let f : Fin n → ℝ := fun l => D p l q + D q p l - D l p q
    calc
      _ = (1 / 2 : ℝ) *
          (∑ o : Fin n, (∑ l : Fin n, (chartMetric g a x)⁻¹ o l * f l) *
            chartMetric g a x o b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro o ho
        simp only [christoffel, f, D]
        ring
      _ = (1 / 2 : ℝ) * f b := by rw [hcontract]
      _ = _ := rfl
  have h1 := hGamma i j k
  have h2 := hGamma i k j
  have h2' : (∑ l : Fin n, christoffel g a x l i k * chartMetric g a x j l) =
      (1 / 2 : ℝ) * (D i j k + D k i j - D j i k) := by
    convert h2 using 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [chartMetric_symmetric g a x j l]
  change D i j k = _
  rw [h1, h2']
  rw [hD i k j]
  ring

run_cmd Lean.logInfo "CHART_LC:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.ChartLeviCivita


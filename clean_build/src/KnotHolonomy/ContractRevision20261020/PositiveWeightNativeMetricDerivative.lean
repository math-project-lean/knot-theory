import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeScalarChartCalculus
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeviCivitaCoordinates

/-!
The derivative of the actual metric pairing and the metric-compatibility
identity of the actual coordinate Christoffel coefficients. Every derivative
is of an original coefficient or original vector field in one fixed chart.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeModelScalarCLM_apply_eq_sum (L : Model n →L[ℝ] ℝ) (x : Model n) :
    L x = ∑ i : Fin n, x i * L (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul] using h.symm

variable (g : SmoothMetric (n := n) M)

/-- The literal original Christoffel coefficients satisfy their actual
metric-compatibility equation, proved from their inverse-metric formula. -/
theorem nativeChristoffel_metricCompatibility (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j k : Fin n) :
    (∑ out : Fin n, chartMetric g a z k out * christoffel g a z out i j) +
      (∑ out : Fin n, chartMetric g a z j out * christoffel g a z out i k) =
        fderiv ℝ (fun w => chartMetric g a w j k) z
          (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [nativeChristoffel_lower g a z hz, nativeChristoffel_lower g a z hz]
  have hs : (fun w => chartMetric g a w k j) = (fun w => chartMetric g a w j k) :=
    funext (fun w => chartMetric_symmetric g a w k j)
  rw [hs]
  ring

theorem nativeMetricPair_at_center (q : M)
    (X Y : VectorField (n := n) (M := M)) :
    g.tensor q (X q) (Y q) =
      ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g q ((extChartAt (𝓡 n) q) q) i j *
          tangentCoordinates q (X q) i * tangentCoordinates q (Y q) j := by
  have he := nativeMetricPair_chartExpression g q X Y ((extChartAt (𝓡 n) q) q)
    (mem_extChartAt_target q)
  have hq : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q) = q :=
    extChartAt_to_inv q
  rw [hq] at he
  simpa only [chartVector_at_center] using he

theorem nativeLeviCivita_coordinate_component (q : M)
    (Y X : VectorField (n := n) (M := M)) (out : Fin n) :
    tangentCoordinates q (leviCivitaFormula g Y X q) out =
      (fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
        (chartVector q X ((extChartAt (𝓡 n) q) q))) out +
      ∑ i : Fin n, ∑ j : Fin n,
        christoffel g q ((extChartAt (𝓡 n) q) q) out i j *
          chartVector q X ((extChartAt (𝓡 n) q) q) i *
          chartVector q Y ((extChartAt (𝓡 n) q) q) j := by
  classical
  have h := congrArg (fun v : Model n => v out) (nativeLeviCivita_coordinates g q Y X)
  simpa [WithLp.ofLp_sum, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    Pi.single_apply] using h

/-- Full product rule for the actual coordinate expression of the metric
pairing. The two vector-derivative terms are retained explicitly. -/
theorem nativeMetricPair_coordinate_fderiv (a : M)
    (X Y : VectorField (n := n) (M := M)) (z ξ : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) :
    fderiv ℝ (fun w => ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g a w i j * chartVector a X w i * chartVector a Y w j) z ξ =
      ∑ i : Fin n, ∑ j : Fin n,
        ((fderiv ℝ (fun w => chartMetric g a w i j) z ξ) *
            chartVector a X z i * chartVector a Y z j +
        chartMetric g a z i j * (fderiv ℝ (chartVector a X) z ξ) i *
            chartVector a Y z j +
        chartMetric g a z i j * chartVector a X z i *
            (fderiv ℝ (chartVector a Y) z ξ) j) := by
  have hg (i j : Fin n) : DifferentiableAt ℝ (fun w => chartMetric g a w i j) z :=
    ((g.coefficients_smooth a i j).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  have hx (i : Fin n) : DifferentiableAt ℝ (fun w => chartVector a X w i) z :=
    (chartVector_component_contDiffAt a X z hz hX i).differentiableAt (by simp)
  have hy (j : Fin n) : DifferentiableAt ℝ (fun w => chartVector a Y w j) z :=
    (chartVector_component_contDiffAt a Y z hz hY j).differentiableAt (by simp)
  have ht (i j : Fin n) : DifferentiableAt ℝ
      (fun w => chartMetric g a w i j * chartVector a X w i * chartVector a Y w j) z :=
    ((hg i j).mul (hx i)).mul (hy j)
  have hs (i : Fin n) : DifferentiableAt ℝ
      (fun w => ∑ j : Fin n, chartMetric g a w i j * chartVector a X w i *
        chartVector a Y w j) z :=
    DifferentiableAt.fun_sum (fun j _ => ht i j)
  rw [fderiv_fun_sum (u := Finset.univ) (fun i _ => hs i), ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => ht i j),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : DifferentiableAt ℝ (fun w => chartMetric g a w i j * chartVector a X w i) z :=
    (hg i j).mul (hx i)
  rw [fderiv_fun_mul hp (hy j),
    fderiv_fun_mul (hg i j) (hx i)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [chartVector_component_fderiv a X z ξ hz hX i,
    chartVector_component_fderiv a Y z ξ hz hY j]
  ring

theorem nativeMetricPair_directionalDerivative (q : M)
    (X Y Z : VectorField (n := n) (M := M))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    mvfderiv (𝓡 n) (fun x => g.tensor x (Y x) (Z x)) q (X q) =
      fderiv ℝ (fun w => ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g q w i j * chartVector q Y w i * chartVector q Z w j)
        ((extChartAt (𝓡 n) q) q) (chartVector q X ((extChartAt (𝓡 n) q) q)) := by
  have hY' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    simpa only [extChartAt_to_inv] using hY
  have hZ' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Z x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    simpa only [extChartAt_to_inv] using hZ
  apply nativeScalar_mvfderiv_of_chart_germ q q (mem_extChartAt_source q)
  · exact (nativeMetricPair_coordinate_contDiffAt g q Y Z _
      (mem_extChartAt_target q) hY' hZ').differentiableAt (by simp)
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) q] with x hx
    have he := nativeMetricPair_chartExpression g q Y Z ((extChartAt (𝓡 n) q) x)
      ((extChartAt (𝓡 n) q).map_source hx)
    have hiq : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) x) = x :=
      (extChartAt (𝓡 n) q).left_inv hx
    rw [hiq] at he
    exact he

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

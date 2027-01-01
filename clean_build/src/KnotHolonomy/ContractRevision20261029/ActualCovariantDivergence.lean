import KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
import KnotHolonomy.ContractRevision20261020.NativeInverseMetricDerivative
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates

/-! The scalar trace of the original covariant first tensor is the ordinary
metric-volume divergence of the same one-tensor. Every density, inverse
metric, Christoffel symbol, fiber connection and derivative below is the
original one. This supplies the scalar block needed in the actual product-end
operator comparison; no operator equation or regularity of a rough unknown is
assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualCovariantDivergence
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorTraceLast NativeTensorTraceCoordinates
open KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative

private theorem densityInverseMetric_cancellation {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → Fin n → Fin n → ℝ)
    (hC : ∀ k i j, C k i j = C k j i) (a : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      ((∑ k : Fin n, C k i k) * H i j -
        (∑ k : Fin n, C i i k * H k j) -
        ∑ k : Fin n, H i k * C j i k) * a j) =
      -(∑ i : Fin n, ∑ j : Fin n, H i j * ∑ k : Fin n, C k i j * a k) := by
  have hfirst :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C k i k * H i j * a j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i i k * H k j * a j := by
    calc
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, C k i k * H i j * a j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, C i i k * H k j * a j := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [hC i k i]
      _ = _ := Finset.sum_comm
  have hlast :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H i k * C j i k * a j) =
        ∑ i : Fin n, ∑ j : Fin n, H i j * ∑ k : Fin n, C k i j * a k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [hfirst,hlast]
  ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (g : SmoothMetric (n := n) M)

/-- Original coordinate density times the original raised one-form coefficient. -/
def actualChartRaisedFlux (T : Tensor (n := n) (V := V) 1) (a : M)
    (i : Fin n) (out : Fin r) (z : Model n) : ℝ :=
  Real.sqrt (chartMetric g a z).det * ∑ j : Fin n,
    (chartMetric g a z)⁻¹ i j * tensorCoefficient F b T a (fun _ => j) out z

/-- The density and inverse-Gram derivatives supply precisely the original
Levi-Civita contraction. No divergence identity is an input. -/
theorem actualChartRaisedFlux_divergence
    (T : Tensor (n := n) (V := V) 1) (hT : SmoothTensor F T)
    (a : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) a)
    (out : Fin r) :
    (Real.sqrt (chartMetric g a z).det)⁻¹ *
      ∑ i : Fin n, fderiv ℝ (actualChartRaisedFlux F b g T a i out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j *
        (fderiv ℝ (tensorCoefficient F b T a (fun _ => j) out) z
          (EuclideanSpace.basisFun (Fin n) ℝ i) -
          ∑ k : Fin n, christoffel g a z k i j *
            tensorCoefficient F b T a (fun _ => k) out z) := by
  let rho : Model n → ℝ := fun w => Real.sqrt (chartMetric g a w).det
  let H : Model n → Matrix (Fin n) (Fin n) ℝ := fun w => (chartMetric g a w)⁻¹
  let c : Fin n → Model n → ℝ := fun j => tensorCoefficient F b T a (fun _ => j) out
  let C : Fin n → Fin n → Fin n → ℝ := fun k i j => christoffel g a z k i j
  let dc : Fin n → Fin n → ℝ := fun i j =>
    fderiv ℝ (c j) z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hr : DifferentiableAt ℝ rho z :=
    (((nativeChartMetricDet_contDiffOn g a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)).differentiableAt (by simp)).sqrt
      (actualChartMetric_det_pos g a z hz.1).ne'
  have hrnz : rho z ≠ 0 := (Real.sqrt_pos.mpr (actualChartMetric_det_pos g a z hz.1)).ne'
  have hh (i j : Fin n) : DifferentiableAt ℝ (fun w => H w i j) z :=
    ((nativeInverseChartMetricCoefficient_contDiffOn g a i j).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)).differentiableAt (by simp)
  have hc (j : Fin n) : DifferentiableAt ℝ (c j) z :=
    ((nativeSmoothTensorCoefficient_contDiffOn F b T hT a (fun _ => j) out).contDiffAt
      ((nativeWeakChartDomain_isOpen (n := n) F (V := V) a).mem_nhds hz)).differentiableAt (by simp)
  have hflux (i : Fin n) :
      fderiv ℝ (actualChartRaisedFlux F b g T a i out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      rho z * ∑ j : Fin n,
        (((∑ k : Fin n, C k i k) * H z i j -
          (∑ k : Fin n, C i i k * H z k j) -
          ∑ k : Fin n, H z i k * C j i k) * c j z + H z i j * dc i j) := by
    have hsum : DifferentiableAt ℝ (fun w => ∑ j : Fin n, H w i j * c j w) z :=
      DifferentiableAt.fun_sum (fun j _ => (hh i j).fun_mul (hc j))
    unfold actualChartRaisedFlux
    rw [fderiv_fun_mul hr hsum]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => (hh i j).fun_mul (hc j)),
      ContinuousLinearMap.sum_apply]
    have hdrho : fderiv ℝ rho z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        rho z * ∑ k : Fin n, C k i k :=
      actualChartDensity_directionalDerivative g a z hz.1 i
    rw [hdrho,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hh i j) (hc j)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hdH : fderiv ℝ (fun w => H w i j) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        -(∑ k : Fin n, C i i k * H z k j) - ∑ k : Fin n, H z i k * C j i k :=
      nativeInverseChartMetric_coordinate_derivative g a z hz.1 i i j
    rw [hdH]
    dsimp only [dc]
    ring
  have hcancel := densityInverseMetric_cancellation (H z) C
    (fun k i j => christoffel_symmetric g a z k i j) (fun j => c j z)
  change (rho z)⁻¹ * (∑ i : Fin n,
    fderiv ℝ (actualChartRaisedFlux F b g T a i out) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
  simp only [hflux,← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ hrnz,one_mul]
  simp only [Finset.sum_add_distrib] at *
  rw [hcancel]
  change -(∑ i : Fin n, ∑ j : Fin n, H z i j * ∑ k : Fin n, C k i j * c k z) +
      (∑ i : Fin n, ∑ j : Fin n, H z i j * dc i j) =
    ∑ i : Fin n, ∑ j : Fin n, H z i j * (dc i j - ∑ k : Fin n, C k i j * c k z)
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring


variable (A : CovariantDerivative (𝓡 n) F V)

/-- The SAME original scalar trace has exactly the original covariant
volume-divergence expression, with every actual fiber-connection term. -/
theorem actualCovariantTrace_coordinateDivergence
    (T : Tensor (n := n) (V := V) 1) (hT : SmoothTensor F T)
    (a : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) a)
    (out : Fin r) :
    tensorCoefficient F b (nativeTensorTraceLast g (nativeCovariantTensor F g A T hT))
      a Fin.elim0 out z =
    (Real.sqrt (chartMetric g a z).det)⁻¹ * ∑ i : Fin n,
      (fderiv ℝ (actualChartRaisedFlux F b g T a i out) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) +
        ∑ input : Fin r, connectionCoefficient F A b a i out input z *
          actualChartRaisedFlux F b g T a i input z) := by
  let rho := Real.sqrt (chartMetric g a z).det
  let H := (chartMetric g a z)⁻¹
  let c : Fin n → Fin r → ℝ := fun j input => tensorCoefficient F b T a (fun _ => j) input z
  let dc : Fin n → Fin n → ℝ := fun i j =>
    fderiv ℝ (tensorCoefficient F b T a (fun _ => j) out) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)
  let C : Fin n → Fin n → Fin n → ℝ := fun k i j => christoffel g a z k i j
  let B : Fin n → Fin r → ℝ := fun i input => connectionCoefficient F A b a i out input z
  have hr : rho ≠ 0 := (Real.sqrt_pos.mpr (actualChartMetric_det_pos g a z hz.1)).ne'
  have hind (i j : Fin n) :
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin n) i) j : Fin 2 → Fin n) =
        Fin.cases i (fun _ => j) := by
    funext l
    fin_cases l <;> rfl
  have hupdate (j k : Fin n) :
      Function.update (fun _ : Fin 1 => j) 0 k = (fun _ => k) := by
    funext l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    simp
  have hco (i j : Fin n) :
      tensorCoefficient F b (nativeCovariantTensor F g A T hT)
        a (Fin.snoc (Fin.snoc Fin.elim0 i) j) out z =
      dc i j + (∑ input : Fin r, B i input * c j input) -
        ∑ k : Fin n, C k i j * c k out := by
    rw [hind,nativeCovariantTensor_coefficient_formula F b g A T hT a z hz i (fun _ => j) out]
    simp only [Fin.sum_univ_one,hupdate]
    rfl
  have hconn :
      (rho)⁻¹ * (∑ i : Fin n, ∑ input : Fin r,
        B i input * actualChartRaisedFlux F b g T a i input z) =
      ∑ i : Fin n, ∑ j : Fin n, H i j * ∑ input : Fin r, B i input * c j input := by
    have hf (i : Fin n) (input : Fin r) :
        actualChartRaisedFlux F b g T a i input z = rho * ∑ j : Fin n, H i j * c j input := rfl
    simp only [hf,Finset.mul_sum]
    calc
      _ = ∑ i : Fin n, ∑ input : Fin r, ∑ j : Fin n,
          H i j * (B i input * c j input) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro input _
        apply Finset.sum_congr rfl
        intro j _
        field_simp [hr]
        <;> ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  have hdiv := actualChartRaisedFlux_divergence F b g T hT a z hz out
  rw [nativeTensorTraceLast_coefficient g F b _ a z hz Fin.elim0 out]
  simp only [hco]
  calc
    _ = (∑ i : Fin n, ∑ j : Fin n, H i j * (dc i j - ∑ k : Fin n, C k i j * c k out)) +
        ∑ i : Fin n, ∑ j : Fin n, H i j * ∑ input : Fin r, B i input * c j input := by
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
    _ = rho⁻¹ * (∑ i : Fin n, fderiv ℝ (actualChartRaisedFlux F b g T a i out) z
          (EuclideanSpace.basisFun (Fin n) ℝ i)) +
        rho⁻¹ * (∑ i : Fin n, ∑ input : Fin r,
          B i input * actualChartRaisedFlux F b g T a i input z) := by
      rw [hconn]
      exact congrArg (fun q : ℝ => q +
        ∑ i : Fin n, ∑ j : Fin n, H i j * ∑ input : Fin r, B i input * c j input) hdiv.symm
    _ = _ := by
      rw [← mul_add,← Finset.sum_add_distrib]

#print axioms actualCovariantTrace_coordinateDivergence
#print axioms actualChartRaisedFlux_divergence
end KnotHolonomy.ContractRevision20261029.ActualCovariantDivergence
end

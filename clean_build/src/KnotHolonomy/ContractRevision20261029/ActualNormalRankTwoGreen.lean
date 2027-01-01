import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra

/-! Pointwise rank-two Green identity in the original normal metric.
The inverse metric, its determinant density, and all covariant corrections
are literal original quantities. No rough field is differentiated here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def modelVolumeDensity (g : SmoothMetric (n := n) (Model n)) (z : Model n) : ℝ :=
  Real.sqrt (chartMetric g (0 : Model n) z).det

def modelInverseMetric (g : SmoothMetric (n := n) (Model n)) (z : Model n) :
    Matrix (Fin n) (Fin n) ℝ := (chartMetric g (0 : Model n) z)⁻¹

def modelOneDerivative (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (a b : Fin n) (z : Model n) : W :=
  fderiv ℝ (u b) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (u b z) -
      ∑ e : Fin n, christoffel g (0 : Model n) z e a b • u e z

def modelTwoDerivative (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (v : Fin n → Fin n → Model n → W) (a c d : Fin n) (z : Model n) : W :=
  fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d z) -
      (∑ e : Fin n, christoffel g (0 : Model n) z e a c • v e d z) -
        ∑ e : Fin n, christoffel g (0 : Model n) z e a d • v c e z

def modelRankTwoContraction (g : SmoothMetric (n := n) (Model n))
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (c : Fin n) (z : Model n) : ℝ :=
  ∑ b : Fin n, ∑ d : Fin n, modelInverseMetric g z b d * inner ℝ (u b z) (v c d z)

def modelRaisedFlux (g : SmoothMetric (n := n) (Model n))
    (f : Fin n → Model n → ℝ) (i : Fin n) (z : Model n) : ℝ :=
  modelVolumeDensity g z * ∑ c : Fin n, modelInverseMetric g z i c * f c z

private theorem model_domain (z : Model n) :
    z ∈ (extChartAt (𝓡 n) (0 : Model n)).target := by
  simp only [extChartAt_model_space_eq_id,PartialEquiv.refl_target,mem_univ]

theorem modelInverseMetric_differentiableAt
    (g : SmoothMetric (n := n) (Model n)) (z : Model n) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => modelInverseMetric g y i j) z :=
  ((nativeInverseChartMetricCoefficient_contDiffOn g (0 : Model n) i j).contDiffAt
    ((isOpen_extChartAt_target (0 : Model n)).mem_nhds (model_domain z))).differentiableAt (by simp)

theorem modelVolumeDensity_differentiableAt
    (g : SmoothMetric (n := n) (Model n)) (z : Model n) :
    DifferentiableAt ℝ (modelVolumeDensity g) z :=
  (((nativeChartMetricDet_contDiffOn g (0 : Model n)).contDiffAt
    ((isOpen_extChartAt_target (0 : Model n)).mem_nhds (model_domain z))).differentiableAt (by simp)).sqrt
      (actualChartMetric_det_pos g (0 : Model n) z (model_domain z)).ne'

theorem modelRankTwoContraction_differentiableAt
    (g : SmoothMetric (n := n) (Model n))
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z) (c : Fin n) :
    DifferentiableAt ℝ (modelRankTwoContraction g u v c) z := by
  apply DifferentiableAt.fun_sum
  intro b _
  apply DifferentiableAt.fun_sum
  intro d _
  exact (modelInverseMetric_differentiableAt g z b d).fun_mul ((hu b).inner ℝ (hv c d))

theorem modelRankTwoContraction_covariantDerivative
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z)
    (hB : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (a c : Fin n) :
    fderiv ℝ (modelRankTwoContraction g u v c) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
      (∑ e : Fin n, christoffel g (0 : Model n) z e a c * modelRankTwoContraction g u v e z) =
    ∑ b : Fin n, ∑ d : Fin n, modelInverseMetric g z b d *
      (inner ℝ (modelOneDerivative g B u a b z) (v c d z) +
        inner ℝ (u b z) (modelTwoDerivative g B v a c d z)) := by
  have hf (b d : Fin n) :=
    (modelInverseMetric_differentiableAt g z b d).fun_mul ((hu b).inner ℝ (hv c d))
  have hd : fderiv ℝ (modelRankTwoContraction g u v c) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ b : Fin n, ∑ d : Fin n,
        (((-(∑ e : Fin n, christoffel g (0 : Model n) z b a e * modelInverseMetric g z e d) -
          ∑ e : Fin n, modelInverseMetric g z b e * christoffel g (0 : Model n) z d a e) *
          inner ℝ (u b z) (v c d z)) +
        modelInverseMetric g z b d *
          (inner ℝ (fderiv ℝ (u b) z (EuclideanSpace.basisFun (Fin n) ℝ a)) (v c d z) +
            inner ℝ (u b z) (fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a)))) := by
    unfold modelRankTwoContraction
    rw [fderiv_fun_sum (u := Finset.univ)
      (fun b _ => DifferentiableAt.fun_sum (fun d _ => hf b d)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [fderiv_fun_sum (u := Finset.univ) (fun d _ => hf b d),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [fderiv_fun_mul (modelInverseMetric_differentiableAt g z b d) ((hu b).inner ℝ (hv c d))]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [fderiv_inner_apply ℝ (hu b) (hv c d)]
    have hH := nativeInverseChartMetric_coordinate_derivative g (0 : Model n) z
      (model_domain z) a b d
    change fderiv ℝ (fun y => modelInverseMetric g y b d) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) = _ at hH
    rw [hH]
    dsimp only [modelInverseMetric]
    ring
  rw [hd]
  exact actualRankTwo_contracted_derivative (modelInverseMetric g z)
    (fun e b => christoffel g (0 : Model n) z e a b)
    (B z (EuclideanSpace.basisFun (Fin n) ℝ a))
    (fun x y => hB x y (EuclideanSpace.basisFun (Fin n) ℝ a))
    (fun b => u b z) (fun b => fderiv ℝ (u b) z (EuclideanSpace.basisFun (Fin n) ℝ a))
    (fun c d => v c d z) (fun c d => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a)) c

private theorem metricDensity_contraction
    (H : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → Fin n → Fin n → ℝ)
    (hC : ∀ k i j, C k i j = C k j i) (f : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      ((∑ k : Fin n, C k i k) * H i j -
        (∑ k : Fin n, C i i k * H k j) -
          ∑ k : Fin n, H i k * C j i k) * f j) =
      -(∑ i : Fin n, ∑ j : Fin n, H i j * ∑ k : Fin n, C k i j * f k) := by
  have hfirst :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C k i k * H i j * f j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i i k * H k j * f j := by
    rw [sum_three_reverse]
    simp only [hC]
  have hlast :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, H i k * C j i k * f j) =
        ∑ i : Fin n, ∑ j : Fin n, H i j * ∑ k : Fin n, C k i j * f k := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [hfirst,hlast]
  ring

theorem modelRaisedFlux_divergence
    (g : SmoothMetric (n := n) (Model n))
    (f : Fin n → Model n → ℝ) (z : Model n)
    (hf : ∀ c, DifferentiableAt ℝ (f c) z) :
    (∑ i : Fin n, fderiv ℝ (modelRaisedFlux g f i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      modelVolumeDensity g z * ∑ a : Fin n, ∑ c : Fin n, modelInverseMetric g z a c *
        (fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
          ∑ e : Fin n, christoffel g (0 : Model n) z e a c * f e z) := by
  let rho := modelVolumeDensity g z
  let H := modelInverseMetric g z
  let C := fun k i j => christoffel g (0 : Model n) z k i j
  let df := fun i j => fderiv ℝ (f j) z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hflux (i : Fin n) : fderiv ℝ (modelRaisedFlux g f i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      rho * ∑ j : Fin n,
        (((∑ k : Fin n, C k i k) * H i j -
          (∑ k : Fin n, C i i k * H k j) - ∑ k : Fin n, H i k * C j i k) * f j z +
          H i j * df i j) := by
    have hprod (j : Fin n) := (modelInverseMetric_differentiableAt g z i j).fun_mul (hf j)
    have hsum : DifferentiableAt ℝ (fun y => ∑ j : Fin n, modelInverseMetric g y i j * f j y) z :=
      DifferentiableAt.fun_sum (fun j _ => hprod j)
    unfold modelRaisedFlux
    rw [fderiv_fun_mul (modelVolumeDensity_differentiableAt g z) hsum]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hprod j),ContinuousLinearMap.sum_apply]
    have hrho : fderiv ℝ (modelVolumeDensity g) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        rho * ∑ k : Fin n, C k i k :=
      actualChartDensity_directionalDerivative g (0 : Model n) z (model_domain z) i
    rw [hrho,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (modelInverseMetric_differentiableAt g z i j) (hf j)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hdH : fderiv ℝ (fun y => modelInverseMetric g y i j) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
        -(∑ k : Fin n, C i i k * H k j) - ∑ k : Fin n, H i k * C j i k :=
      nativeInverseChartMetric_coordinate_derivative g (0 : Model n) z (model_domain z) i i j
    rw [hdH]
    change _ = rho * _
    dsimp only [rho,H,df]
    ring
  have hcancel := metricDensity_contraction H C
    (fun k i j => christoffel_symmetric g (0 : Model n) z k i j) (fun j => f j z)
  simp only [hflux,← Finset.mul_sum]
  change rho * _ = rho * _
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [hcancel]
  simp only [mul_sub,Finset.sum_sub_distrib]
  dsimp only [df,H,C]
  ring

/-- Full metric density rank-two Green flux. The SAME connection acts
on both fields and its original skew law cancels its two fiber terms. -/
theorem modelRankTwoGreen_pointwise
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z)
    (hB : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0) :
    (∑ i : Fin n, fderiv ℝ (modelRaisedFlux g (modelRankTwoContraction g u v) i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
    modelVolumeDensity g z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (modelInverseMetric g z a c * modelInverseMetric g z b d) *
        (inner ℝ (modelOneDerivative g B u a b z) (v c d z) +
          inner ℝ (u b z) (modelTwoDerivative g B v a c d z)) := by
  rw [modelRaisedFlux_divergence g _ z (modelRankTwoContraction_differentiableAt g u v z hu hv)]
  simp_rw [modelRankTwoContraction_covariantDerivative g B u v z hu hv hB]
  simp only [Finset.mul_sum,mul_assoc]

#print axioms modelRankTwoContraction_covariantDerivative
#print axioms modelRaisedFlux_divergence
#print axioms modelRankTwoGreen_pointwise
end KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreen
end

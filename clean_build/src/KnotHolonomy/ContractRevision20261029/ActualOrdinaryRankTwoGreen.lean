import KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra

/-! Pointwise rank-two Green identity in an arbitrary ORIGINAL ordinary
chart. All calculations use the original chart metric, determinant density
and Levi-Civita coefficients at a genuine chart point. The connection skew
law is explicit; only the smooth comparison fields are differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoGreen
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualSignedDensityDerivative
open KnotHolonomy.ContractRevision20261029.ActualNormalRankTwoGreenAlgebra

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def ordinaryVolumeDensity (g : SmoothMetric (n := n) M) (q : M) (z : Model n) : ℝ :=
  Real.sqrt (chartMetric g q z).det

def ordinaryInverseMetric (g : SmoothMetric (n := n) M) (q : M) (z : Model n) :
    Matrix (Fin n) (Fin n) ℝ := (chartMetric g q z)⁻¹

def ordinaryOneDerivative (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (a b : Fin n) (z : Model n) : W :=
  fderiv ℝ (u b) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (u b z) -
      ∑ e : Fin n, christoffel g q z e a b • u e z

def ordinaryTwoDerivative (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (v : Fin n → Fin n → Model n → W) (a c d : Fin n) (z : Model n) : W :=
  fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d z) -
      (∑ e : Fin n, christoffel g q z e a c • v e d z) -
        ∑ e : Fin n, christoffel g q z e a d • v c e z

def ordinaryRankTwoContraction (g : SmoothMetric (n := n) M) (q : M)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W)
    (c : Fin n) (z : Model n) : ℝ :=
  ∑ b : Fin n, ∑ d : Fin n, ordinaryInverseMetric g q z b d * inner ℝ (u b z) (v c d z)

def ordinaryRaisedFlux (g : SmoothMetric (n := n) M) (q : M)
    (f : Fin n → Model n → ℝ) (i : Fin n) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z * ∑ c : Fin n, ordinaryInverseMetric g q z i c * f c z

theorem ordinaryInverseMetric_differentiableAt
    (g : SmoothMetric (n := n) M) (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => ordinaryInverseMetric g q y i j) z :=
  ((nativeInverseChartMetricCoefficient_contDiffOn g q i j).contDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).differentiableAt (by simp)

theorem ordinaryVolumeDensity_differentiableAt
    (g : SmoothMetric (n := n) M) (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    DifferentiableAt ℝ (ordinaryVolumeDensity g q) z :=
  (((nativeChartMetricDet_contDiffOn g q).contDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).differentiableAt (by simp)).sqrt
      (actualChartMetric_det_pos g q z hz).ne'

theorem ordinaryRankTwoContraction_differentiableAt
    (g : SmoothMetric (n := n) M) (q : M)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z) (c : Fin n) :
    DifferentiableAt ℝ (ordinaryRankTwoContraction g q u v c) z := by
  apply DifferentiableAt.fun_sum
  intro b _
  apply DifferentiableAt.fun_sum
  intro d _
  exact (ordinaryInverseMetric_differentiableAt g q z hz b d).fun_mul ((hu b).inner ℝ (hv c d))

theorem ordinaryRankTwoContraction_covariantDerivative
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z)
    (hB : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0)
    (a c : Fin n) :
    fderiv ℝ (ordinaryRankTwoContraction g q u v c) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
      (∑ e : Fin n, christoffel g q z e a c * ordinaryRankTwoContraction g q u v e z) =
    ∑ b : Fin n, ∑ d : Fin n, ordinaryInverseMetric g q z b d *
      (inner ℝ (ordinaryOneDerivative g q B u a b z) (v c d z) +
        inner ℝ (u b z) (ordinaryTwoDerivative g q B v a c d z)) := by
  have hf (b d : Fin n) :=
    (ordinaryInverseMetric_differentiableAt g q z hz b d).fun_mul ((hu b).inner ℝ (hv c d))
  have hd : fderiv ℝ (ordinaryRankTwoContraction g q u v c) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ b : Fin n, ∑ d : Fin n,
        (((-(∑ e : Fin n, christoffel g q z b a e * ordinaryInverseMetric g q z e d) -
          ∑ e : Fin n, ordinaryInverseMetric g q z b e * christoffel g q z d a e) *
          inner ℝ (u b z) (v c d z)) +
        ordinaryInverseMetric g q z b d *
          (inner ℝ (fderiv ℝ (u b) z (EuclideanSpace.basisFun (Fin n) ℝ a)) (v c d z) +
            inner ℝ (u b z) (fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin n) ℝ a)))) := by
    unfold ordinaryRankTwoContraction
    rw [fderiv_fun_sum (u := Finset.univ)
      (fun b _ => DifferentiableAt.fun_sum (fun d _ => hf b d)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [fderiv_fun_sum (u := Finset.univ) (fun d _ => hf b d),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [fderiv_fun_mul (ordinaryInverseMetric_differentiableAt g q z hz b d) ((hu b).inner ℝ (hv c d))]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [fderiv_inner_apply ℝ (hu b) (hv c d)]
    have hH := nativeInverseChartMetric_coordinate_derivative g q z
      hz a b d
    change fderiv ℝ (fun y => ordinaryInverseMetric g q y b d) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) = _ at hH
    rw [hH]
    dsimp only [ordinaryInverseMetric]
    ring
  rw [hd]
  exact actualRankTwo_contracted_derivative (ordinaryInverseMetric g q z)
    (fun e b => christoffel g q z e a b)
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

theorem ordinaryRaisedFlux_divergence
    (g : SmoothMetric (n := n) M) (q : M)
    (f : Fin n → Model n → ℝ) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hf : ∀ c, DifferentiableAt ℝ (f c) z) :
    (∑ i : Fin n, fderiv ℝ (ordinaryRaisedFlux g q f i) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ c : Fin n, ordinaryInverseMetric g q z a c *
        (fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin n) ℝ a) -
          ∑ e : Fin n, christoffel g q z e a c * f e z) := by
  let rho := ordinaryVolumeDensity g q z
  let H := ordinaryInverseMetric g q z
  let C := fun k i j => christoffel g q z k i j
  let df := fun i j => fderiv ℝ (f j) z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hflux (i : Fin n) : fderiv ℝ (ordinaryRaisedFlux g q f i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      rho * ∑ j : Fin n,
        (((∑ k : Fin n, C k i k) * H i j -
          (∑ k : Fin n, C i i k * H k j) - ∑ k : Fin n, H i k * C j i k) * f j z +
          H i j * df i j) := by
    have hprod (j : Fin n) := (ordinaryInverseMetric_differentiableAt g q z hz i j).fun_mul (hf j)
    have hsum : DifferentiableAt ℝ (fun y => ∑ j : Fin n, ordinaryInverseMetric g q y i j * f j y) z :=
      DifferentiableAt.fun_sum (fun j _ => hprod j)
    unfold ordinaryRaisedFlux
    rw [fderiv_fun_mul (ordinaryVolumeDensity_differentiableAt g q z hz) hsum]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hprod j),ContinuousLinearMap.sum_apply]
    have hrho : fderiv ℝ (ordinaryVolumeDensity g q) z (EuclideanSpace.basisFun (Fin n) ℝ i) =
        rho * ∑ k : Fin n, C k i k :=
      actualChartDensity_directionalDerivative g q z hz i
    rw [hrho,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (ordinaryInverseMetric_differentiableAt g q z hz i j) (hf j)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have hdH : fderiv ℝ (fun y => ordinaryInverseMetric g q y i j) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
        -(∑ k : Fin n, C i i k * H k j) - ∑ k : Fin n, H i k * C j i k :=
      nativeInverseChartMetric_coordinate_derivative g q z hz i i j
    rw [hdH]
    change _ = rho * _
    dsimp only [rho,H,df]
    ring
  have hcancel := metricDensity_contraction H C
    (fun k i j => christoffel_symmetric g q z k i j) (fun j => f j z)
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
theorem ordinaryRankTwoGreen_pointwise
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (v : Fin n → Fin n → Model n → W) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hu : ∀ b, DifferentiableAt ℝ (u b) z)
    (hv : ∀ c d, DifferentiableAt ℝ (v c d) z)
    (hB : ∀ x y w, inner ℝ (B z w x) y + inner ℝ x (B z w y) = 0) :
    (∑ i : Fin n, fderiv ℝ (ordinaryRaisedFlux g q (ordinaryRankTwoContraction g q u v) i) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
    ordinaryVolumeDensity g q z * ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (ordinaryInverseMetric g q z a c * ordinaryInverseMetric g q z b d) *
        (inner ℝ (ordinaryOneDerivative g q B u a b z) (v c d z) +
          inner ℝ (u b z) (ordinaryTwoDerivative g q B v a c d z)) := by
  rw [ordinaryRaisedFlux_divergence g q _ z hz (ordinaryRankTwoContraction_differentiableAt g q u v z hz hu hv)]
  simp_rw [ordinaryRankTwoContraction_covariantDerivative g q B u v z hz hu hv hB]
  simp only [Finset.mul_sum,mul_assoc]

#print axioms ordinaryRankTwoContraction_covariantDerivative
#print axioms ordinaryRaisedFlux_divergence
#print axioms ordinaryRankTwoGreen_pointwise
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoGreen
end

import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRankTwoIntegration

/-! The original ordinary-chart metric density cancellation, read directly
from its established smooth Green identity on constant fields. These
finite identities retain the original connection and all LC terms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryGreenLowerCoefficients
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def ordinaryScalarGreenWeight (g : SmoothMetric (n := n) M) (q : M)
    (b d : Fin n) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z*ordinaryInverseMetric g q z b d

def ordinaryRankTwoGreenWeight (g : SmoothMetric (n := n) M) (q : M)
    (a c b d : Fin n) (z : Model n) : ℝ :=
  ordinaryVolumeDensity g q z*ordinaryInverseMetric g q z a c*ordinaryInverseMetric g q z b d

def ordinaryOneLower (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (u : Fin n → W)
    (a b : Fin n) (z : Model n) : W :=
  B z (EuclideanSpace.basisFun (Fin n) ℝ a) (u b)-
    ∑ e : Fin n, christoffel g q z e a b • u e

def ordinaryTwoLower (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (v : Fin n → Fin n → W)
    (a c d : Fin n) (z : Model n) : W :=
  B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d)-
    (∑ e : Fin n, christoffel g q z e a c • v e d)-
      ∑ e : Fin n, christoffel g q z e a d • v c e

theorem ordinaryScalarGreenWeight_contDiffOn
    (g : SmoothMetric (n := n) M) (q : M) (b d : Fin n) :
    ContDiffOn ℝ ∞ (ordinaryScalarGreenWeight g q b d) (extChartAt (𝓡 n) q).target :=
  (ordinaryVolumeDensity_contDiffOn g q).mul (ordinaryInverseMetric_contDiffOn g q b d)

theorem ordinaryRankTwoGreenWeight_contDiffOn
    (g : SmoothMetric (n := n) M) (q : M) (a c b d : Fin n) :
    ContDiffOn ℝ ∞ (ordinaryRankTwoGreenWeight g q a c b d) (extChartAt (𝓡 n) q).target :=
  ((ordinaryVolumeDensity_contDiffOn g q).mul (ordinaryInverseMetric_contDiffOn g q a c)).mul
    (ordinaryInverseMetric_contDiffOn g q b d)

theorem ordinaryRankTwoGreenWeight_lower
    (g : SmoothMetric (n := n) M) (q : M)
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → W) (v : Fin n → Fin n → W) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target)
    (hskew : ∀ x y w, inner ℝ (B z w x) y+inner ℝ x (B z w y)=0) :
    (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      fderiv ℝ (ordinaryRankTwoGreenWeight g q a c b d) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b) (v c d)) =
      ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        ordinaryRankTwoGreenWeight g q a c b d z*
          (inner ℝ (ordinaryOneLower g q B u a b z) (v c d)+
            inner ℝ (u b) (ordinaryTwoLower g q B v a c d z)) := by
  have he (a : Fin n) : ordinaryRaisedFlux g q
      (ordinaryRankTwoContraction g q (fun b (_ : Model n) => u b) (fun c d (_ : Model n) => v c d)) a =
      fun y => ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        ordinaryRankTwoGreenWeight g q a c b d y*inner ℝ (u b) (v c d) := by
    funext y
    simp only [ordinaryRaisedFlux,ordinaryRankTwoContraction,ordinaryRankTwoGreenWeight,Finset.mul_sum,mul_assoc]
  have hf (a c b d : Fin n) : DifferentiableAt ℝ
      (fun y => ordinaryRankTwoGreenWeight g q a c b d y*inner ℝ (u b) (v c d)) z :=
    (((ordinaryRankTwoGreenWeight_contDiffOn g q a c b d).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).differentiableAt (by simp)).mul_const _
  have hd (a : Fin n) : fderiv ℝ (ordinaryRaisedFlux g q
      (ordinaryRankTwoContraction g q (fun b (_ : Model n) => u b) (fun c d (_ : Model n) => v c d)) a) z
        (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        fderiv ℝ (ordinaryRankTwoGreenWeight g q a c b d) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
          inner ℝ (u b) (v c d) := by
    rw [he,fderiv_fun_sum (u := Finset.univ) (fun c _ => DifferentiableAt.fun_sum
      (fun b _ => DifferentiableAt.fun_sum (fun d _ => hf a c b d))),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [fderiv_fun_sum (u := Finset.univ) (fun b _ => DifferentiableAt.fun_sum
      (fun d _ => hf a c b d)),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [fderiv_fun_sum (u := Finset.univ) (fun d _ => hf a c b d),ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [fderiv_mul_const (((ordinaryRankTwoGreenWeight_contDiffOn g q a c b d).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).differentiableAt (by simp))]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h := ordinaryRankTwoGreen_pointwise g q B (fun b (_ : Model n) => u b)
    (fun c d (_ : Model n) => v c d) z hz (fun _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _) hskew
  simp only [hd,ordinaryOneDerivative,ordinaryTwoDerivative,fderiv_const_apply,
    ContinuousLinearMap.zero_apply,zero_add] at h
  rw [h]
  simp only [ordinaryRankTwoGreenWeight,ordinaryOneLower,ordinaryTwoLower,Finset.mul_sum,mul_assoc]

#print axioms ordinaryRankTwoGreenWeight_lower
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryGreenLowerCoefficients
end

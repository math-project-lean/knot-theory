import KnotHolonomy.ContractRevision20261029.ActualNormalScalarGreenIntegral

/-! Read the metric-density lower cancellation from the ALREADY proved
smooth Green identity, applied only to constant fields. No new geometric
or fiber compatibility hypothesis is introduced. These finite identities
can then be used with genuine rough weak partials. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualMetricGreenLowerCoefficients
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open ActualNormalRankTwoGreen ActualNormalRankTwoIntegration ActualNormalScalarGreenIntegral

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def modelScalarGreenWeight (g : SmoothMetric (n := n) (Model n)) (a b : Fin n) (z : Model n) : ℝ :=
  modelVolumeDensity g z*modelInverseMetric g z a b

def modelRankTwoGreenWeight (g : SmoothMetric (n := n) (Model n))
    (a c b d : Fin n) (z : Model n) : ℝ :=
  modelVolumeDensity g z*modelInverseMetric g z a c*modelInverseMetric g z b d

def modelOneLower (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (u : Fin n → W) (a b : Fin n) (z : Model n) : W :=
  B z (EuclideanSpace.basisFun (Fin n) ℝ a) (u b)-
    ∑ e : Fin n, christoffel g (0 : Model n) z e a b • u e

def modelTwoLower (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (v : Fin n → Fin n → W)
    (a c d : Fin n) (z : Model n) : W :=
  B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v c d)-
    (∑ e : Fin n, christoffel g (0 : Model n) z e a c • v e d)-
      ∑ e : Fin n, christoffel g (0 : Model n) z e a d • v c e

theorem modelScalarGreenWeight_contDiff (g : SmoothMetric (n := n) (Model n)) (a b : Fin n) :
    ContDiff ℝ ∞ (modelScalarGreenWeight g a b) :=
  (modelVolumeDensity_contDiff g).mul (modelInverseMetric_contDiff g a b)

theorem modelRankTwoGreenWeight_contDiff (g : SmoothMetric (n := n) (Model n)) (a c b d : Fin n) :
    ContDiff ℝ ∞ (modelRankTwoGreenWeight g a c b d) :=
  ((modelVolumeDensity_contDiff g).mul (modelInverseMetric_contDiff g a c)).mul
    (modelInverseMetric_contDiff g b d)

theorem modelScalarGreenWeight_lower
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W) (u : Fin n → W) (v : W) (z : Model n)
    (hskew : ∀ x y w, inner ℝ (B z w x) y+inner ℝ x (B z w y)=0) :
    (∑ a : Fin n, ∑ b : Fin n,
      fderiv ℝ (modelScalarGreenWeight g a b) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b) v) =
      ∑ a : Fin n, ∑ b : Fin n, modelScalarGreenWeight g a b z*
        (inner ℝ (modelOneLower g B u a b z) v+
          inner ℝ (u b) (B z (EuclideanSpace.basisFun (Fin n) ℝ a) v)) := by
  have he (a : Fin n) : modelRaisedFlux g (fun b (_ : Model n) => inner ℝ (u b) v) a =
      fun y => ∑ b : Fin n, modelScalarGreenWeight g a b y*inner ℝ (u b) v := by
    funext y
    simp only [modelRaisedFlux,modelScalarGreenWeight,Finset.mul_sum,mul_assoc]
  have hd (a : Fin n) : fderiv ℝ (modelRaisedFlux g (fun b (_ : Model n) => inner ℝ (u b) v) a) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ b : Fin n, fderiv ℝ (modelScalarGreenWeight g a b) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b) v := by
    rw [he,fderiv_fun_sum (u := Finset.univ) (fun b _ =>
      ((modelScalarGreenWeight_contDiff g a b).differentiable (by simp) z).mul_const _),
      ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [fderiv_mul_const ((modelScalarGreenWeight_contDiff g a b).differentiable (by simp) z)]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h := modelScalarGreen_pointwise g B (fun b (_ : Model n) => u b) (fun _ => v) z
    (fun _ => differentiableAt_const _) (differentiableAt_const _) hskew
  simp only [hd,modelScalarFirstPairing,modelScalarSecondPairing,modelOneDerivative,
    modelScalarDerivative,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_add] at h
  rw [h]
  simp only [modelScalarGreenWeight,modelOneLower,Finset.mul_sum,mul_add,Finset.sum_add_distrib,mul_assoc]

theorem modelRankTwoGreenWeight_lower
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → W) (v : Fin n → Fin n → W) (z : Model n)
    (hskew : ∀ x y w, inner ℝ (B z w x) y+inner ℝ x (B z w y)=0) :
    (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      fderiv ℝ (modelRankTwoGreenWeight g a c b d) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b) (v c d)) =
      ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        modelRankTwoGreenWeight g a c b d z*
          (inner ℝ (modelOneLower g B u a b z) (v c d)+
            inner ℝ (u b) (modelTwoLower g B v a c d z)) := by
  have he (a : Fin n) : modelRaisedFlux g
      (modelRankTwoContraction g (fun b (_ : Model n) => u b) (fun c d (_ : Model n) => v c d)) a =
      fun y => ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        modelRankTwoGreenWeight g a c b d y*inner ℝ (u b) (v c d) := by
    funext y
    simp only [modelRaisedFlux,modelRankTwoContraction,modelRankTwoGreenWeight,Finset.mul_sum,mul_assoc]
  have hf (a c b d : Fin n) : DifferentiableAt ℝ
      (fun y => modelRankTwoGreenWeight g a c b d y*inner ℝ (u b) (v c d)) z :=
    ((modelRankTwoGreenWeight_contDiff g a c b d).differentiable (by simp) z).mul_const _
  have hd (a : Fin n) : fderiv ℝ (modelRaisedFlux g
      (modelRankTwoContraction g (fun b (_ : Model n) => u b) (fun c d (_ : Model n) => v c d)) a) z
        (EuclideanSpace.basisFun (Fin n) ℝ a) =
      ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        fderiv ℝ (modelRankTwoGreenWeight g a c b d) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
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
    rw [fderiv_mul_const ((modelRankTwoGreenWeight_contDiff g a c b d).differentiable (by simp) z)]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h := modelRankTwoGreen_pointwise g B (fun b (_ : Model n) => u b)
    (fun c d (_ : Model n) => v c d) z (fun _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _) hskew
  simp only [hd,modelOneDerivative,modelTwoDerivative,fderiv_const_apply,
    ContinuousLinearMap.zero_apply,zero_add] at h
  rw [h]
  simp only [modelRankTwoGreenWeight,modelOneLower,modelTwoLower,Finset.mul_sum,mul_assoc]

#print axioms modelScalarGreenWeight_lower
#print axioms modelRankTwoGreenWeight_lower
end KnotHolonomy.ContractRevision20261029.ActualMetricGreenLowerCoefficients
end

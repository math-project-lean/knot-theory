import KnotHolonomy.ContractRevision20261029.ActualWeightedWeakInnerProduct
import KnotHolonomy.ContractRevision20261029.ActualMetricGreenLowerCoefficients

/-! Genuine local metric Green identities for two rough fields. All
derivatives below are the prescribed weak partials, never fderiv of a
rough representative. The original full fiber/LC lower terms and the
literal metric density remain, including the spatial cutoff flux. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeakMetricGreen
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open ActualWeightedWeakInnerProduct ActualMetricGreenLowerCoefficients

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def modelWeakOneDerivative (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (u : Fin n → Model n → W) (du : Fin n → Fin n → Model n → W)
    (a b : Fin n) (z : Model n) : W := du a b z+modelOneLower g B (fun b => u b z) a b z

def modelWeakTwoDerivative (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (v : Fin n → Fin n → Model n → W) (dv : Fin n → Fin n → Fin n → Model n → W)
    (a c d : Fin n) (z : Model n) : W := dv a c d z+modelTwoLower g B (fun c d => v c d z) a c d z

def modelWeakScalarDerivative (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (v : Model n → W) (dv : Fin n → Model n → W) (a : Fin n) (z : Model n) : W :=
  dv a z+B z (EuclideanSpace.basisFun (Fin n) ℝ a) (v z)

theorem actualWeakMetricScalarGreen
    (U : Set (Model n)) (hU : IsOpen U) (frame : Module.Basis (Fin r) ℝ W)
    (g : SmoothMetric (n := n) (Model n)) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (hB : ∀ z ∈ U, ∀ x y w, inner ℝ (B z w x) y+inner ℝ x (B z w y)=0)
    (u : Fin n → Model n → W) (du : Fin n → Fin n → Model n → W)
    (v : Model n → W) (dv : Fin n → Model n → W)
    (hu : ∀ b out, LocallyL2 U (fun z => frame.repr (u b z) out))
    (hdu : ∀ a b out, LocallyL2 U (fun z => frame.repr (du a b z) out))
    (hv : ∀ out, LocallyL2 U (fun z => frame.repr (v z) out))
    (hdv : ∀ a out, LocallyL2 U (fun z => frame.repr (dv a z) out))
    (hwu : ∀ a b out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, frame.repr (du a b z) out*test z) =
        -(∫ z, frame.repr (u b z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ a)))
    (hwv : ∀ a out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, frame.repr (dv a z) out*test z) =
        -(∫ z, frame.repr (v z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ a)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*∑ a : Fin n, ∑ b : Fin n, modelScalarGreenWeight g a b z*
      (inner ℝ (modelWeakOneDerivative g B u du a b z) (v z)+
        inner ℝ (u b z) (modelWeakScalarDerivative B v dv a z))) ∧
      Integrable (fun z => ∑ a : Fin n, ∑ b : Fin n,
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelScalarGreenWeight g a b z*
          inner ℝ (u b z) (v z)) ∧
      (∫ z, chi z*∑ a : Fin n, ∑ b : Fin n, modelScalarGreenWeight g a b z*
        (inner ℝ (modelWeakOneDerivative g B u du a b z) (v z)+
          inner ℝ (u b z) (modelWeakScalarDerivative B v dv a z))) =
        -(∫ z, ∑ a : Fin n, ∑ b : Fin n,
          fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelScalarGreenWeight g a b z*
            inner ℝ (u b z) (v z)) := by
  let L := fun (a b : Fin n) (z : Model n) => chi z*
    (modelScalarGreenWeight g a b z*(inner ℝ (du a b z) (v z)+inner ℝ (u b z) (dv a z))+
      fderiv ℝ (modelScalarGreenWeight g a b) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b z) (v z))
  let R := fun (a b : Fin n) (z : Model n) =>
    fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelScalarGreenWeight g a b z*
      inner ℝ (u b z) (v z)
  have h (a b : Fin n) : Integrable (L a b) ∧ Integrable (R a b) ∧
      (∫ z, L a b z) = -(∫ z, R a b z) :=
    actualWeightedWeak_inner_product_rule U hU frame (u b) (du a b) v dv a
      (hu b) (hdu a b) hv hdv (hwu a b) hwv (modelScalarGreenWeight g a b)
      (modelScalarGreenWeight_contDiff g a b) chi hchi hc hs
  have he (z : Model n) : (∑ a : Fin n, ∑ b : Fin n, L a b z) =
      chi z*∑ a : Fin n, ∑ b : Fin n, modelScalarGreenWeight g a b z*
        (inner ℝ (modelWeakOneDerivative g B u du a b z) (v z)+
          inner ℝ (u b z) (modelWeakScalarDerivative B v dv a z)) := by
    by_cases hz : chi z=0
    · simp only [L,hz,zero_mul,Finset.sum_const_zero]
    have hlow := modelScalarGreenWeight_lower g B (fun b => u b z) (v z) z
      (hB z (hs (subset_tsupport chi hz)))
    simp only [L,← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    rw [hlow]
    simp only [modelWeakOneDerivative,modelWeakScalarDerivative,inner_add_left,inner_add_right,
      mul_add,Finset.sum_add_distrib]
    ring
  have hleft : (fun z => ∑ a : Fin n, ∑ b : Fin n, L a b z) = _ := funext he
  rw [← hleft]
  change Integrable (fun z => ∑ a : Fin n, ∑ b : Fin n, L a b z) ∧
    Integrable (fun z => ∑ a : Fin n, ∑ b : Fin n, R a b z) ∧ _
  refine ⟨integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (h a b).1)),
    integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (h a b).2.1)),?_⟩
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (h a b).1)),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (h a b).2.1))]
  simp_rw [integral_finsetSum _ (fun b _ => (h _ b).1),
    integral_finsetSum _ (fun b _ => (h _ b).2.1),(h _ _).2.2,Finset.sum_neg_distrib]

theorem actualWeakMetricRankTwoGreen
    (U : Set (Model n)) (hU : IsOpen U) (frame : Module.Basis (Fin r) ℝ W)
    (g : SmoothMetric (n := n) (Model n)) (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (hB : ∀ z ∈ U, ∀ x y w, inner ℝ (B z w x) y+inner ℝ x (B z w y)=0)
    (u : Fin n → Model n → W) (du : Fin n → Fin n → Model n → W)
    (v : Fin n → Fin n → Model n → W) (dv : Fin n → Fin n → Fin n → Model n → W)
    (hu : ∀ b out, LocallyL2 U (fun z => frame.repr (u b z) out))
    (hdu : ∀ a b out, LocallyL2 U (fun z => frame.repr (du a b z) out))
    (hv : ∀ c d out, LocallyL2 U (fun z => frame.repr (v c d z) out))
    (hdv : ∀ a c d out, LocallyL2 U (fun z => frame.repr (dv a c d z) out))
    (hwu : ∀ a b out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, frame.repr (du a b z) out*test z) =
        -(∫ z, frame.repr (u b z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ a)))
    (hwv : ∀ a c d out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, frame.repr (dv a c d z) out*test z) =
        -(∫ z, frame.repr (v c d z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ a)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      modelRankTwoGreenWeight g a c b d z*
        (inner ℝ (modelWeakOneDerivative g B u du a b z) (v c d z)+
          inner ℝ (u b z) (modelWeakTwoDerivative g B v dv a c d z))) ∧
      Integrable (fun z => ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelRankTwoGreenWeight g a c b d z*
          inner ℝ (u b z) (v c d z)) ∧
      (∫ z, chi z*∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        modelRankTwoGreenWeight g a c b d z*
          (inner ℝ (modelWeakOneDerivative g B u du a b z) (v c d z)+
            inner ℝ (u b z) (modelWeakTwoDerivative g B v dv a c d z))) =
        -(∫ z, ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelRankTwoGreenWeight g a c b d z*
            inner ℝ (u b z) (v c d z)) := by
  let L := fun (a c b d : Fin n) (z : Model n) => chi z*
    (modelRankTwoGreenWeight g a c b d z*(inner ℝ (du a b z) (v c d z)+inner ℝ (u b z) (dv a c d z))+
      fderiv ℝ (modelRankTwoGreenWeight g a c b d) z (EuclideanSpace.basisFun (Fin n) ℝ a)*
        inner ℝ (u b z) (v c d z))
  let R := fun (a c b d : Fin n) (z : Model n) =>
    fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ a)*modelRankTwoGreenWeight g a c b d z*
      inner ℝ (u b z) (v c d z)
  have h (a c b d : Fin n) : Integrable (L a c b d) ∧ Integrable (R a c b d) ∧
      (∫ z, L a c b d z) = -(∫ z, R a c b d z) :=
    actualWeightedWeak_inner_product_rule U hU frame (u b) (du a b) (v c d) (fun a => dv a c d) a
      (hu b) (hdu a b) (hv c d) (fun a => hdv a c d) (hwu a b) (fun a => hwv a c d)
      (modelRankTwoGreenWeight g a c b d) (modelRankTwoGreenWeight_contDiff g a c b d) chi hchi hc hs
  have he (z : Model n) : (∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, L a c b d z) =
      chi z*∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        modelRankTwoGreenWeight g a c b d z*
          (inner ℝ (modelWeakOneDerivative g B u du a b z) (v c d z)+
            inner ℝ (u b z) (modelWeakTwoDerivative g B v dv a c d z)) := by
    by_cases hz : chi z=0
    · simp only [L,hz,zero_mul,Finset.sum_const_zero]
    have hlow := modelRankTwoGreenWeight_lower g B (fun b => u b z) (fun c d => v c d z) z
      (hB z (hs (subset_tsupport chi hz)))
    simp only [L,← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    rw [hlow]
    simp only [modelWeakOneDerivative,modelWeakTwoDerivative,inner_add_left,inner_add_right,
      mul_add,Finset.sum_add_distrib]
    ring
  have hleft : (fun z => ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, L a c b d z) = _ := funext he
  rw [← hleft]
  change Integrable (fun z => ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, L a c b d z) ∧
    Integrable (fun z => ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, R a c b d z) ∧ _
  have hLI (a c b : Fin n) := integrable_finsetSum Finset.univ (fun d _ => (h a c b d).1)
  have hRI (a c b : Fin n) := integrable_finsetSum Finset.univ (fun d _ => (h a c b d).2.1)
  have hLII (a c : Fin n) := integrable_finsetSum Finset.univ (fun b _ => hLI a c b)
  have hRII (a c : Fin n) := integrable_finsetSum Finset.univ (fun b _ => hRI a c b)
  have hLIII (a : Fin n) := integrable_finsetSum Finset.univ (fun c _ => hLII a c)
  have hRIII (a : Fin n) := integrable_finsetSum Finset.univ (fun c _ => hRII a c)
  refine ⟨integrable_finsetSum _ (fun a _ => hLIII a),integrable_finsetSum _ (fun a _ => hRIII a),?_⟩
  rw [integral_finsetSum _ (fun a _ => hLIII a),integral_finsetSum _ (fun a _ => hRIII a)]
  simp_rw [integral_finsetSum _ (fun c _ => hLII _ c),integral_finsetSum _ (fun c _ => hRII _ c),
    integral_finsetSum _ (fun b _ => hLI _ _ b),integral_finsetSum _ (fun b _ => hRI _ _ b),
    integral_finsetSum _ (fun d _ => (h _ _ _ d).1),integral_finsetSum _ (fun d _ => (h _ _ _ d).2.1),
    (h _ _ _ _).2.2,Finset.sum_neg_distrib]

#print axioms actualWeakMetricScalarGreen
#print axioms actualWeakMetricRankTwoGreen
end KnotHolonomy.ContractRevision20261029.ActualWeakMetricGreen
end

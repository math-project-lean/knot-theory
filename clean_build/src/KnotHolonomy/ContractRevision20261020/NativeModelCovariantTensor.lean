import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeKoszul

/-! The explicit covering covariant tensor. Its coefficients are the
literal derivative of the SAME lift, the SAME reference cover coefficient
B, and the Christoffel symbols of the SAME covering metric. Smoothness
is proved on the whole actual open cover, including the axis. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev NativeCovariantCalculus
open NativeModelTensorCoefficients

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualModel_chartVector (a z : Model n)
    (X : VectorField (n := n) (M := Model n)) : chartVector a X z = X z := by
  simp [chartVector,extChartAt_model_space_eq_id,mfderiv_id]
  rfl

theorem actualModel_tangentCoordinates (z : Model n) (v : TangentSpace (𝓡 n) z) :
    tangentCoordinates z v = v := by
  rw [tangentCoordinates_apply_eq_mfderiv]
  simp [extChartAt_model_space_eq_id,mfderiv_id]

theorem actualModel_chartMetric (g : SmoothMetric (n := n) (Model n)) (a b z : Model n) :
    chartMetric g a z = chartMetric g b z := by
  ext i j
  simp [chartMetric,chartFrame,extChartAt_model_space_eq_id,mfderiv_id]

theorem actualModel_christoffel (g : SmoothMetric (n := n) (Model n))
    (a b z : Model n) (out i j : Fin n) :
    christoffel g a z out i j = christoffel g b z out i j := by
  simp only [christoffel,actualModel_chartMetric g a b]

theorem actualModel_leviCivita (g : SmoothMetric (n := n) (Model n)) (z : Model n)
    (Y X : VectorField (n := n) (M := Model n)) :
    leviCivitaFormula g Y X z = fderiv ℝ Y z (X z) +
      nativeChartChristoffelVector g (0 : Model n) z (X z) (Y z) := by
  have h := nativeLeviCivita_coordinate_vector g z Y X
  have hY : chartVector z Y = Y := funext (fun y => actualModel_chartVector z y Y)
  have hX : chartVector z X = X := funext (fun y => actualModel_chartVector z y X)
  rw [actualModel_tangentCoordinates,hY,hX] at h
  simp only [extChartAt_model_space_eq_id] at h
  change leviCivitaFormula g Y X z = fderiv ℝ Y z (X z) +
    nativeChartChristoffelVector g z z (X z) (Y z) at h
  simpa only [nativeChartChristoffelVector,actualModel_christoffel g z 0] using h

def actualModelCovariantCoefficient (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (index : Fin (p+1) → Fin n) : W :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
      (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ)) +
    B z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))
      (f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ))) -
    ∑ slot : Fin p, ∑ l : Fin n,
      christoffel g (0 : Model n) z l (index 0) (index slot.succ) •
        f z (fun j => EuclideanSpace.basisFun (Fin n) ℝ
          (Function.update (fun k : Fin p => index k.succ) slot l j))

def actualModelCovariantTensor (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model n) W :=
  actualModelTensorFromCoefficients (actualModelCovariantCoefficient g B f z)

theorem actualModelCovariantTensor_basis (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (z : Model n) (index : Fin (p+1) → Fin n) :
    actualModelCovariantTensor g B f z
      (fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j)) =
        actualModelCovariantCoefficient g B f z index :=
  actualModelTensorFromCoefficients_basis _ index

theorem actualModelCovariantCoefficient_contDiffOn (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (U : Set (Model n)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hf : ContDiffOn ℝ ∞ f U) (index : Fin (p+1) → Fin n) :
    ContDiffOn ℝ ∞ (fun z => actualModelCovariantCoefficient g B f z index) U := by
  let v : Fin p → Model n := fun j => EuclideanSpace.basisFun (Fin n) ℝ (index j.succ)
  have hfv : ContDiffOn ℝ ∞ (fun z => f z v) U :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W v).contDiff.comp_contDiffOn hf
  have hDf : ContDiffOn ℝ ∞ (fun z =>
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ (index 0))) U :=
    (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hDfv : ContDiffOn ℝ ∞ (fun z =>
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin n) ℝ (index 0)) v) U :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W v).contDiff.comp_contDiffOn hDf
  apply (hDfv.add ((hB.clm_apply contDiffOn_const).clm_apply hfv)).sub
  apply ContDiffOn.sum
  intro slot hs
  apply ContDiffOn.sum
  intro l hl
  have hΓ : ContDiffOn ℝ ∞ (fun z => christoffel g (0 : Model n) z
      l (index 0) (index slot.succ)) U := by
    have h := nativeChristoffel_contDiffOn g (0 : Model n) l (index 0) (index slot.succ)
    have hu : ContDiffOn ℝ ∞ (fun z => christoffel g (0 : Model n) z
        l (index 0) (index slot.succ)) univ := by
      simpa only [extChartAt_model_space_eq_id,PartialEquiv.refl_target] using h
    exact hu.mono (subset_univ U)
  exact hΓ.smul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W
    (fun j => EuclideanSpace.basisFun (Fin n) ℝ
      (Function.update (fun k : Fin p => index k.succ) slot l j))).contDiff.comp_contDiffOn hf)

theorem actualModelCovariantTensor_contDiffOn (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (U : Set (Model n)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (actualModelCovariantTensor g B f) U :=
  actualModelTensorFromCoefficients_contDiffOn U _
    (actualModelCovariantCoefficient_contDiffOn g B f U hU hB hf)

#print axioms actualModel_leviCivita
#print axioms actualModelCovariantTensor_basis
#print axioms actualModelCovariantTensor_contDiffOn

end KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor

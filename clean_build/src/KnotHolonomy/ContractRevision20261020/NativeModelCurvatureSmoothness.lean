import KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial

/-! Smoothness of the same literal full-cover curvature polynomial in
its actual continuous multilinear topology. The finite reconstruction
recovers that very tensor from its own vector coefficients. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCovariantCalculus NativeModelTensorCoefficients NativeModelCovariantPartials
open NativeWeakCurvatureConstruction

local instance nativePolynomialTensorNormedGroup {n p : ℕ} :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance nativePolynomialTensorNormedSpace {n p : ℕ} :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

private theorem nativeModelTensor_eval_contDiffOn {n p : ℕ}
    (U : Set (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f U) (v : Fin p → Model n) :
    ContDiffOn ℝ ∞ (fun z => f z v) U := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel →L[ℝ] AdjointModel :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) AdjointModel v
  change ContDiffOn ℝ ∞ (fun z => L (f z)) U
  exact L.contDiff.comp_contDiffOn hf

/-- Finite smooth coefficient reconstruction of the identical tensor. -/
theorem nativeModelTensor_contDiffOn_of_vectorCoefficients {n p : ℕ}
    (U : Set (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (hf : ∀ index : Fin p → Fin n, ContDiffOn ℝ ∞ (actualModelTensorCoefficient f index) U) :
    ContDiffOn ℝ ∞ f U := by
  have h := actualModelTensorFromCoefficients_contDiffOn U
    (fun z index => actualModelTensorCoefficient f index z) hf
  simpa only [actualModelTensorCoefficient,actualModelTensorFromCoefficients_reconstruct] using h

theorem nativeModelTensorCommutator_contDiffOn {n p r : ℕ}
    (U : Set (Model n))
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (nativeModelTensorCommutator f h) U := by
  apply nativeModelTensor_contDiffOn_of_vectorCoefficients
  intro index
  have hleft : ContDiffOn ℝ ∞
      (fun z => f z (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.castAdd r i)))) U :=
    nativeModelTensor_eval_contDiffOn U f hf
      (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.castAdd r i)))
  have hright : ContDiffOn ℝ ∞
      (fun z => h z (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.natAdd p i)))) U :=
    nativeModelTensor_eval_contDiffOn U h hh
      (fun i => EuclideanSpace.basisFun (Fin n) ℝ (index (Fin.natAdd p i)))
  exact ((commutatorContinuous SU2Model).contDiff.comp_contDiffOn hleft).clm_apply hright

theorem nativeModelWeakCurvature_contDiffOn
    (U : Set (Model 4))
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (ha : ContDiffOn ℝ ∞ a U) (hda : ContDiffOn ℝ ∞ da U) (hFref : ContDiffOn ℝ ∞ Fref U) :
    ContDiffOn ℝ ∞ (nativeModelWeakCurvature a da Fref) U := by
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Model 4) AdjointModel
      (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hperm : ContDiffOn ℝ ∞ (fun z =>
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) (da z)) U := by
    change ContDiffOn ℝ ∞ (fun z => P (da z)) U
    exact P.contDiff.comp_contDiffOn hda
  exact (hFref.add (hda.sub hperm)).add (nativeModelTensorCommutator_contDiffOn U a a ha ha)

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial

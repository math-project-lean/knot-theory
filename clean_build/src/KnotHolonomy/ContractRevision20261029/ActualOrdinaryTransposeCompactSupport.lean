import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeScalarKernel

/-! Compact support of the actual differentiated ordinary tests removes
all off-chart integrals, even when the one-form value is only rough. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeCompactSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryReferenceCoefficients ActualOrdinaryReferenceGreen
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryWeightedTranspose_zero
    (q : ASDGeometry.Complement S.completion)
    (v : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (P : Set (Model 4)) (hfs : tsupport f ⊆ P) (hFs : ∀ c d, tsupport (F c d) ⊆ P)
    (z : Model 4) (hz : z ∉ P) :
    actualOrdinaryWeightedTranspose S q v f F z = 0 := by
  have hfnot : z ∉ tsupport f := fun h => hz (hfs h)
  have hFnot (c d : Fin 4) : z ∉ tsupport (F c d) := fun h => hz (hFs c d h)
  have hf0 := image_eq_zero_of_notMem_tsupport hfnot
  have hF0 (c d : Fin 4) := image_eq_zero_of_notMem_tsupport (hFnot c d)
  have hdf : fderiv ℝ f z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hfnot).fderiv_eq]
    exact fderiv_const_apply _
  have hdF (c d : Fin 4) : fderiv ℝ (F c d) z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp (hFnot c d)).fderiv_eq]
    exact fderiv_const_apply _
  simp only [actualOrdinaryWeightedTranspose,ordinaryScalarSecondPairing,ordinaryRankTwoSecondPairing,
    ordinaryScalarDerivative,ordinaryTwoDerivative,hf0,hF0,hdf,hdF,ContinuousLinearMap.zero_apply,
    map_zero,smul_zero,Finset.sum_const_zero,zero_add,sub_zero,inner_zero_right,mul_zero,add_zero,neg_zero]

theorem actualOrdinaryWeightedTranspose_integral
    (q : ASDGeometry.Complement S.completion)
    (v : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (P : Set (Model 4)) (hfs : tsupport f ⊆ P) (hFs : ∀ c d, tsupport (F c d) ⊆ P)
    (hi : IntegrableOn (actualOrdinaryWeightedTranspose S q v f F) P) :
    Integrable (actualOrdinaryWeightedTranspose S q v f F) ∧
      (∫ z in P, actualOrdinaryWeightedTranspose S q v f F z) =
        ∫ z, actualOrdinaryWeightedTranspose S q v f F z := by
  have hs : Function.support (actualOrdinaryWeightedTranspose S q v f F) ⊆ P := by
    intro z hz
    by_contra hp
    exact hz (actualOrdinaryWeightedTranspose_zero S q v f F P hfs hFs z hp)
  exact ⟨(integrableOn_iff_integrable_of_support_subset hs).mp hi,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (actualOrdinaryWeightedTranspose_zero S q v f F P hfs hFs)⟩

#print axioms actualOrdinaryWeightedTranspose_zero
#print axioms actualOrdinaryWeightedTranspose_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeCompactSupport
end

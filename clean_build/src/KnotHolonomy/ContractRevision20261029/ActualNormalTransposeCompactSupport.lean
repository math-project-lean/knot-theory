import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestLocalization
import KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing

/-! Covariant differentiation of a compact normal TEST preserves its
closed support. Thus the literal weighted intrinsic transpose pairing
has compact support even for an arbitrary rough one-tensor value. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeModelCovariantTensor NativeModelTensorCoefficients
open ActualNormalPhysicalTestJets ActualNormalCompactTestPullback
open ActualNormalIntrinsicReadout ActualNormalRowTestModels

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualReferenceCoverCovariantTensor_zero (s : Completion.Surface disk) (p : ℕ)
    (z : Model 4) :
    actualReferenceCoverCovariantTensor S hS s
      (fun _ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)) z = 0 := by
  apply actualModelTensor_ext_basis
  intro index
  change actualModelCovariantTensor _ _ _ z _ = _
  rw [actualModelCovariantTensor_basis]
  simp only [actualModelCovariantCoefficient,fderiv_const_apply,ContinuousLinearMap.zero_apply,
    ContinuousMultilinearMap.zero_apply,map_zero,smul_zero,Finset.sum_const_zero,add_zero,sub_zero]

theorem actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport {p : ℕ}
    (s : Completion.Surface disk)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∉ tsupport T) :
    actualReferenceCoverCovariantTensor S hS s T z = 0 := by
  rw [actualReferenceCoverCovariantTensor_congr_germ S hS s T (fun _ => 0) z
    (notMem_tsupport_iff_eventuallyEq.mp hz),actualReferenceCoverCovariantTensor_zero]

def actualNormalWeightedTransposePairing (s : Completion.Surface disk)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  actualNormalFullDensity S s z * actualNormalIntrinsicTransposePairing S hS s A f F z

theorem actualNormalWeightedTransposePairing_zero
    (s : Completion.Surface disk)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hfs : tsupport f ⊆ P) (hFs : tsupport F ⊆ P)
    (z : Model 4) (hz : z ∉ P) :
    actualNormalWeightedTransposePairing S hS s A f F z = 0 := by
  have hf := actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s f z
    (fun hh => hz (hfs hh))
  have hF := actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s F z
    (fun hh => hz (hFs hh))
  simp only [actualNormalWeightedTransposePairing,actualNormalIntrinsicTransposePairing,
    hf,hF,ContinuousMultilinearMap.zero_apply,inner_zero_right,mul_zero,
    Finset.sum_const_zero,add_zero,neg_zero]

theorem actualNormalWeightedTransposePairing_support
    (s : Completion.Surface disk)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hfs : tsupport f ⊆ P) (hFs : tsupport F ⊆ P) :
    Function.support (actualNormalWeightedTransposePairing S hS s A f F) ⊆ P := by
  intro z hz
  by_contra hzP
  exact hz (actualNormalWeightedTransposePairing_zero S hS s A f F P hfs hFs z hzP)

theorem actualNormalWeightedTransposePairing_integral
    (s : Completion.Surface disk)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hfs : tsupport f ⊆ P) (hFs : tsupport F ⊆ P)
    (hi : IntegrableOn (actualNormalWeightedTransposePairing S hS s A f F) P) :
    Integrable (actualNormalWeightedTransposePairing S hS s A f F) ∧
      (∫ z in P, actualNormalWeightedTransposePairing S hS s A f F z) =
        ∫ z, actualNormalWeightedTransposePairing S hS s A f F z :=
  ⟨(integrableOn_iff_integrable_of_support_subset
      (actualNormalWeightedTransposePairing_support S hS s A f F P hfs hFs)).mp hi,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (actualNormalWeightedTransposePairing_zero S hS s A f F P hfs hFs)⟩

#print axioms actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport
#print axioms actualNormalWeightedTransposePairing_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport
end

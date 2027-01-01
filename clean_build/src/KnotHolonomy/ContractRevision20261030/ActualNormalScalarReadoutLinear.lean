import KnotHolonomy.ContractRevision20261029.ActualNormalScalarUnitComparison

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Constant bounded readouts of the same normal one-form and genuine
scalar plus self-dual target, in the original frozen frame and original
coefficient basis. The frame is fixed at z0; no derivative of a moving
frame, orthonormality of coefficientBasis, or new regularity input is
introduced. These maps also give the literal classical derivative of
the scalarized normal value.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalScalarReadoutLinear
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalOneFormJetExpansion ActualNormalCoulombValueL2
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests ActualNormalFourSourceL2

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalFrozenValueMap (s : Completion.Surface disk) (z0 : Model 4) (j : Fin 4) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] AdjointModel :=
  ∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z0 l j •
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)

theorem actualNormalFrozenValueMap_apply
    (s : Completion.Surface disk) (z0 : Model 4) (j : Fin 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalFrozenValueMap S s z0 j (T z) =
      actualNormalOneFormFrozenComponent S s z0 T j z := by
  simp only [actualNormalFrozenValueMap,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,actualNormalOneFormFrozenComponent]
  rfl

def actualNormalFrozenScalarMap (s : Completion.Surface disk) (z0 : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ :=
  (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
    (actualNormalFrozenValueMap S s z0 j)

theorem actualNormalFrozenScalarMap_apply
    (s : Completion.Surface disk) (z0 : Model 4) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalFrozenScalarMap S s z0 j out (T z) =
      actualNormalFrozenScalarCoefficient S s z0 j out T z := by
  simp only [actualNormalFrozenScalarMap,ContinuousLinearMap.comp_apply,
    actualNormalFrozenValueMap_apply,actualNormalFrozenScalarCoefficient]
  rfl

theorem actualNormalFrozenScalarCoefficient_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (U : Set (Model 4)) (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (actualNormalFrozenScalarCoefficient S s z0 j out T) U := by
  simpa only [Function.comp_def,actualNormalFrozenScalarMap_apply] using
    (actualNormalFrozenScalarMap S s z0 j out).contDiff.comp_contDiffOn hT

theorem actualNormalFrozenScalarCoefficient_fderiv
    (s : Completion.Surface disk) (z0 : Model 4) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z v : Model 4) (hT : DifferentiableAt ℝ T z) :
    fderiv ℝ (actualNormalFrozenScalarCoefficient S s z0 j out T) z v =
      ASDDomains.coefficientBasis.repr
        (fderiv ℝ (actualNormalOneFormFrozenComponent S s z0 T j) z v) out := by
  have hf : DifferentiableAt ℝ (actualNormalOneFormFrozenComponent S s z0 T j) z := by
    simpa only [Function.comp_def,actualNormalFrozenValueMap_apply] using
      (actualNormalFrozenValueMap S s z0 j).differentiableAt.comp z hT
  have h := congrArg (fun L : Model 4 →L[ℝ] ℝ => L v)
    ((ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.hasFDerivAt.comp z
      hf.hasFDerivAt).fderiv
  change fderiv ℝ ((ASDDomains.coefficientBasis.coord out).toContinuousLinearMap ∘
    actualNormalOneFormFrozenComponent S s z0 T j) z v = _
  simpa only [actualNormalFrozenScalarCoefficient,ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply] using h

def actualNormalScalarSourceZeroMap (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel) →L[ℝ] ℝ :=
  Fin.cases (-(ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Model 4) AdjointModel ![]))
      (fun _ => 0) r

def actualNormalScalarSourceTwoMap (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) →L[ℝ] ℝ :=
  Fin.cases 0 (fun k => (2 : ℝ) •
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
        ![normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k)),
          normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))])) r

theorem actualNormalScalarSourceMaps_apply
    (s : Completion.Surface disk) (z0 : Model 4)
    (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (b : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalScalarSourceZeroMap r out (b z) +
      actualNormalScalarSourceTwoMap S s z0 r out (B z) =
      ASDDomains.coefficientBasis.repr (actualNormalTensorSourceRows S s z0 b B r z) out := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalScalarSourceZeroMap,actualNormalScalarSourceTwoMap,
      actualNormalTensorSourceRows,Fin.cases_zero,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.comp_apply,add_zero,map_neg,
      Finsupp.neg_apply]
    rfl
  · simp only [actualNormalScalarSourceZeroMap,actualNormalScalarSourceTwoMap,
      actualNormalTensorSourceRows,Fin.cases_succ,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,zero_add,map_smul,
      Finsupp.smul_apply]
    rfl

#print axioms actualNormalFrozenValueMap_apply
#print axioms actualNormalFrozenScalarMap_apply
#print axioms actualNormalFrozenScalarCoefficient_contDiffOn
#print axioms actualNormalFrozenScalarCoefficient_fderiv
#print axioms actualNormalScalarSourceMaps_apply
end KnotHolonomy.ContractRevision20261030.ActualNormalScalarReadoutLinear
end

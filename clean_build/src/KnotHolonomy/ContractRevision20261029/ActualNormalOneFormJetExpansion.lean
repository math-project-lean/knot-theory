import KnotHolonomy.ContractRevision20261029.ActualNormalReadoutLinearity

/-! The actual covariant first jet in the original normal chart is the
same variable principal matrix acting on the derivatives of the frozen
one-form components, plus the full reference-connection and Levi--Civita
remainder. Differentiability is used only for the smooth test one-form.
No regularity of a rough maximal-domain element is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open NativeCanonicalNormalTensor NativeFirstJetCurvature
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.ContractRevision20261029.ActualNormalFirstJetCoordinates
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
open KnotHolonomy.ContractRevision20261029.ActualNormalReadoutLinearity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualNormalOneFormFrozenComponent (s : Completion.Surface disk) (z₀ : Model 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (j : Fin 4) (z : Model 4) : W :=
  ∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ l j •
    T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)

def actualOneFormCoordinateRemainder (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (z : Model 4) (d l : Fin 4) : W :=
  B z (EuclideanSpace.basisFun (Fin 4) ℝ d)
      (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) -
    ∑ q : Fin 4, christoffel g (0 : Model 4) z q d l •
      T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ q)

def actualNormalOneFormFrozenRemainder (s : Completion.Surface disk) (z₀ : Model 4)
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (z : Model 4) (i j : Fin 4) : W :=
  ∑ d : Fin 4, ∑ l : Fin 4,
    (nativeNormalFrozenFrameMatrix S s z₀ d i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
      actualOneFormCoordinateRemainder g B T z d l

theorem actualModelCovariantCoefficient_oneForm
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (z : Model 4) (d l : Fin 4) :
    actualModelCovariantCoefficient g B T z ![d,l] =
      fderiv ℝ T z (EuclideanSpace.basisFun (Fin 4) ℝ d)
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l) +
      actualOneFormCoordinateRemainder g B T z d l := by
  simp only [actualModelCovariantCoefficient,actualOneFormCoordinateRemainder,
    Fin.sum_univ_one,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hindex : (fun j : Fin 1 => ![d,l] j.succ) = fun _ => l := by
    funext j
    fin_cases j
    rfl
  have hup (q : Fin 4) : Function.update (fun _ : Fin 1 => l) 0 q = (fun _ => q) := by
    funext j
    fin_cases j
    simp
  have htail (j : Fin 1) : ![d,l] j.succ = l := congrFun hindex j
  simp only [hindex,hup,htail]
  abel

theorem actualNormalOneFormFrozenComponent_fderiv
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (hT : DifferentiableAt ℝ T z) (j d : Fin 4) :
    fderiv ℝ (actualNormalOneFormFrozenComponent S s z₀ T j) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d) =
      ∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ l j •
        fderiv ℝ T z (EuclideanSpace.basisFun (Fin 4) ℝ d)
          (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l) := by
  let ev (l : Fin 4) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) W
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)
  have hev (l : Fin 4) := (ev l).hasFDerivAt.comp z hT.hasFDerivAt
  have hh := HasFDerivAt.fun_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) =>
    (hev l).const_smul (nativeNormalFrozenFrameMatrix S s z₀ l j))
  have heq := congrArg (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ d)) hh.fderiv
  unfold actualNormalOneFormFrozenComponent
  simpa [ev,ContinuousLinearMap.comp_apply] using heq

theorem actualNormalOneForm_covariant_array_split
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (hT : DifferentiableAt ℝ T z) :
    (fun i j => ∑ d : Fin 4, ∑ l : Fin 4,
      (nativeNormalFrozenFrameMatrix S s z₀ d i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
        actualModelCovariantCoefficient g B T z ![d,l]) =
    (fun i j => ∑ d : Fin 4, nativeNormalFrozenFrameMatrix S s z₀ d i •
      fderiv ℝ (actualNormalOneFormFrozenComponent S s z₀ T j) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
    actualNormalOneFormFrozenRemainder S s z₀ g B T z := by
  funext i j
  simp_rw [actualModelCovariantCoefficient_oneForm,
    actualNormalOneFormFrozenComponent_fderiv S s z₀ z T hT]
  simp only [Pi.add_apply,actualNormalOneFormFrozenRemainder,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

theorem actualNormalOneForm_fourRows_expansion
    (s : Completion.Surface disk) (z₀ z : Model 4)
    (g : SmoothMetric (n := 4) (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] W →L[ℝ] W)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) W)
    (hT : DifferentiableAt ℝ T z) (r : Fin 4) :
    actualCoulombTargetSign r • normalFourJetReadout S s z₀ z
      (fun i j => ∑ d : Fin 4, ∑ l : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z₀ d i * nativeNormalFrozenFrameMatrix S s z₀ l j) •
          actualModelCovariantCoefficient g B T z ![d,l]) r =
    (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z₀ r j d z •
      fderiv ℝ (actualNormalOneFormFrozenComponent S s z₀ T j) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
    actualCoulombTargetSign r • normalFourJetReadout S s z₀ z
      (actualNormalOneFormFrozenRemainder S s z₀ g B T z) r := by
  rw [actualNormalOneForm_covariant_array_split S s z₀ z g B T hT,
    normalFourJetReadout_add]
  simp only [Pi.add_apply,smul_add]
  rw [actualNormalCoulomb_principal_array_expansion]

/-- Literal physical caller: the original smooth test first jet, original
reference connection and original covering metric supply the complete
expansion. There is no new premise on the rough field or the geometry. -/
theorem actualSmoothFirstJet_coulomb_principal_lower
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z₀ : Model 4)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualCoulombTargetSign r • normalFourJetReadout S s z₀ z.val
      (normalFrozenTensorArray S s z₀
        (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis a) z.val) r =
    (∑ j : Fin 4, ∑ d : Fin 4, actualNormalCoulombCoefficient S s z₀ r j d z.val •
      fderiv ℝ (actualNormalOneFormFrozenComponent S s z₀
        (nativeNormalTensorPullback S s a) j) z.val (EuclideanSpace.basisFun (Fin 4) ℝ d)) +
    actualCoulombTargetSign r • normalFourJetReadout S s z₀ z.val
      (actualNormalOneFormFrozenRemainder S s z₀ (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) (nativeNormalTensorPullback S s a) z.val) r := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hT : DifferentiableAt ℝ (nativeNormalTensorPullback S s a) z.val :=
    ((nativeNormalTensorPullback_contDiffOn_offAxis S s a ha).contDiffAt
      ((S.atlas.charts s).offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  have hM := funext (fun i => funext (fun j =>
    actualFirstJet_normal_frozen_coefficients S hS s z₀ a ha z i j))
  rw [hM]
  exact actualNormalOneForm_fourRows_expansion S s z₀ z.val
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
    (nativeNormalTensorPullback S s a) hT r

#print axioms actualModelCovariantCoefficient_oneForm
#print axioms actualNormalOneFormFrozenComponent_fderiv
#print axioms actualNormalOneForm_covariant_array_split
#print axioms actualNormalOneForm_fourRows_expansion
#print axioms actualSmoothFirstJet_coulomb_principal_lower
end KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion
end

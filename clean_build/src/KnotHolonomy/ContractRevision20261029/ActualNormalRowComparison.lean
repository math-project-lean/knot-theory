import KnotHolonomy.ContractRevision20261029.ActualNormalRowPrimalPairing
import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarKernel
import KnotHolonomy.ContractRevision20261029.ActualNormalScalarUnitComparison

/-! Exact comparison readback on the SAME normal sheet. A realized
smooth physical comparison and its model germ have the same covariant
first tensor. The normalized physical row tests therefore read the full
actual model Coulomb row, including the original B/LC lower terms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalRowComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeEndParameterGeometry
open ActualNormalPhysicalTestJets ActualScalarTestCovariantReadout
open ActualNormalRowTestModels ActualNormalDualRowTests ActualNormalIntrinsicGreen
open ActualNormalRowPrimalPairing ActualNormalOneFormJetExpansion
open ActualNormalLowerCoefficientOperators ActualNormalScalarUnitComparison
open ActualNormalTransposeCompactSupport ActualNormalTransposeScalarKernel
open ActualNormalFrozenScalarUnits

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalModelCoulombRow_congr_germ
    (s : Completion.Surface disk) (z0 z : Model 4) (r : Fin 4)
    (A T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hAT : A =ᶠ[𝓝 z] T) :
    actualNormalModelCoulombRow S hS s z0 r A z = actualNormalModelCoulombRow S hS s z0 r T z := by
  have hcomp (j : Fin 4) : actualNormalOneFormFrozenComponent S s z0 A j =ᶠ[𝓝 z]
      actualNormalOneFormFrozenComponent S s z0 T j := by
    filter_upwards [hAT] with y hy
    simp only [actualNormalOneFormFrozenComponent,hy]
  unfold actualNormalModelCoulombRow
  rw [hAT.eq_of_nhds]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  rw [(hcomp j).fderiv_eq]

include hS circle0 anchor in
theorem actualNormalPrimal_modelRow
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (eta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (Theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ ActualSupportedEndSuspension.actualPhysicalTailSet S side)
    (hA : nativeNormalTensorPullback S s a =ᶠ[𝓝 z.val] A)
    (heta : eta z.val = nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f) z.val)
    (hTheta : Theta z.val = nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hf : f (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowScalarTest S s z r (actualNormalDensityNormalizedTest S s psi z.val))
    (hF : F (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalRowTwoTest S s z0 z r (actualNormalDensityNormalizedTest S s psi z.val)) :
    actualNormalFullDensity S s z.val * actualNormalIntrinsicPrimalPairing S hS s A eta Theta z.val =
      inner ℝ (actualNormalModelCoulombRow S hS s z0 r A z.val) (psi z.val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hp := actualNormalIntrinsicPrimalPairing_normalized_row S hS circle0 side anchor
    s z0 hz0 a ha f F z hztail r psi hf hF
  rw [actualSmoothFirstJet_coulomb_principal_lower S hS s z0 a ha z r,
    ← actualNormalOneFormLowerOperator_apply S hS s z0 z.val r (nativeNormalTensorPullback S s a)] at hp
  change actualNormalFullDensity S s z.val * actualNormalIntrinsicPrimalPairing S hS s
      (nativeNormalTensorPullback S s a)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
    inner ℝ (actualNormalModelCoulombRow S hS s z0 r (nativeNormalTensorPullback S s a) z.val) (psi z.val) at hp
  have hprimal : actualNormalIntrinsicPrimalPairing S hS s (nativeNormalTensorPullback S s a)
      (nativeNormalTensorPullback S s (actualSectionZeroTensor S.bundle f))
      (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap)) z.val =
      actualNormalIntrinsicPrimalPairing S hS s A eta Theta z.val := by
    unfold actualNormalIntrinsicPrimalPairing
    rw [actualReferenceCoverCovariantTensor_congr_germ S hS s _ A z.val hA,← heta,← hTheta]
  rw [hprimal,actualNormalModelCoulombRow_congr_germ S hS s z0 z.val r _ A hA] at hp
  exact hp

theorem actualNormalWeightedTranspose_scalarUnit
    (s : Completion.Surface disk) (z0 : Model 4)
    (eta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (Theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (j : Fin 4) (input : Fin ASDDomains.coefficientDimension)
    (phi : Model 4 → ℝ) (z : Model 4) :
    actualNormalWeightedTransposePairing S hS s
      (fun y => phi y • actualNormalFrozenOneUnit S s z0 j input) eta Theta z =
      phi z * actualNormalTransposeScalarKernel S hS s z0 eta Theta j input z := by
  rw [← actualNormalTransposeLinear_apply]
  rw [map_smul,smul_eq_mul]
  exact congrArg (fun x => phi z*x)
    (actualNormalTransposeLinear_apply S hS s eta Theta
      (fun _ => actualNormalFrozenOneUnit S s z0 j input) z)

#print axioms actualNormalPrimal_modelRow
#print axioms actualNormalWeightedTranspose_scalarUnit
end KnotHolonomy.ContractRevision20261029.ActualNormalRowComparison
end

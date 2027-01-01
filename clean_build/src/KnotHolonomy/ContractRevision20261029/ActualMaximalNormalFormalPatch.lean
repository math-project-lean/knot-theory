import KnotHolonomy.ContractRevision20261029.ActualNormalRowFormalIdentification

/-! An actual local formal-transpose equation of the ORIGINAL maximal
graph. The normal sheet and smooth physical comparison/test realizers
are chosen from geometry BEFORE the maximal pair and all tests. Every
coefficient, source, density, sign and lower term is the original one. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverCovariantTensor
open NativeFredholm NativeOrbifoldBaseDifferential NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualScalarTestCovariantReadout
open ActualNormalCoulombValueL2 ActualNormalFourSourceL2 ActualSignedNormalCoulombData
open ActualCompactNormalRowTests ActualNormalRowTestLocalization ActualNormalCompactTestPullback
open ActualNormalTransposeCompactSupport ActualNormalTransposeScalarKernel
open ActualNormalFrozenScalarUnits ActualNormalScalarUnitComparison
open ActualNormalRowFormalIdentification ActualNormalRowWeakIntegral
open ActualFiniteFormalAdjointIdentification ActualCoefficientDualTests

theorem finiteFormalTranspose_zero_of_notMem_tsupport {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Model n → ℝ) (b psi : Model n → ℝ) (v : ι → Model n)
    (z : Model n) (hz : z ∉ tsupport psi) : finiteFormalTranspose a b psi v z = 0 := by
  have hD (d : ι) : fderiv ℝ (fun x => a d x*psi x) z = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hh => hz (tsupport_mul_subset_right hh))
  simp only [finiteFormalTranspose,image_eq_zero_of_notMem_tsupport hz,hD,
    ContinuousLinearMap.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero]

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

theorem exists_actualMaximalNormalFormalPatch
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      (∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        y.val ∈ U → coverPoint nu (S.atlas.charts s).chart y ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (psi : Model 4 → ℝ), ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
          (∫ x, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
            actualSignedNormalValue S s z0 (if side then 1 else -1) circle0 side anchor u chi i.2 i.1 x *
              finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
                (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2) psi
                (EuclideanSpace.basisFun (Fin 4) ℝ) x) =
            ∫ x, ASDDomains.coefficientBasis.repr
              (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
                circle0 side anchor u w chi chiTime r x) out * psi x := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let q0 := coverPoint nu (S.atlas.charts s).chart z
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q0
  obtain ⟨Z,hZ,U,hU,hzU,hUoff,hinj,hUtail,hZgerm,hcomparison,hrow⟩ :=
    exists_actualCompactNormalRowTests S hS s z0 circle0 side anchor z hztail
  have htail : ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      y.val ∈ U → coverPoint nu (S.atlas.charts s).chart y ∈ actualPhysicalTailSet S side := by
    intro y hy
    rw [← coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 y]
    exact hUtail y.val hy
  have hcomp : ∀ A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContDiff ℝ ∞ A → HasCompactSupport A → tsupport A ⊆ U →
      ∃ (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a),
        ∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart, y.val ∈ U →
          nativeNormalTensorPullback S s a y.val = A y.val := by
    intro A hA hAc hAs
    obtain ⟨a,ha,hread⟩ := hcomparison A hA hAc hAs
    exact ⟨a,ha,fun y hy => (hread y hy).1⟩
  refine ⟨U,hU,hzU,hUoff,htail,?_⟩
  intro u w chi chiTime hchi hchiTime hcchi huw hschi r out psi hpsi hpc hps
  let vpsi := actualScalarCoefficientTest out psi
  have hvpsi : ContDiff ℝ ∞ vpsi := actualScalarCoefficientTest_contDiff out psi hpsi
  have hvpsic : HasCompactSupport vpsi := actualScalarCoefficientTest_compact out psi hpc
  have hvps : tsupport vpsi ⊆ tsupport psi := actualScalarCoefficientTest_support out psi
  obtain ⟨f,hf,F,hF,hself,C,hC,hCtail,hfC,hFC,himage,hread⟩ :=
    hrow r vpsi hvpsi hvpsic (hvps.trans hps)
  let eta := actualNormalSheetTensorTest S s U (actualSectionZeroTensor S.bundle f)
  let Theta := actualNormalSheetTensorTest S s U (fun q => (F q).toContinuousMultilinearMap)
  have htests := actualNormalRowTests_sheet_contDiff S s z0 U hU hUoff r vpsi hvpsic
    (hvps.trans hps) f hf F hF hread
  have hetas : tsupport eta ⊆ tsupport psi := htests.1.2.2.trans hvps
  have hThetas : tsupport Theta ⊆ tsupport psi := htests.2.2.2.trans hvps
  have hformal (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :=
    actualNormalRowKernel_formalTranspose S hS circle0 side anchor s z0 hz0 U hU hUoff htail hcomp
      r out psi hpsi hpc hps f F eta Theta htests.1.1 htests.2.1 hetas hThetas
      (fun x hx => actualNormalSheetTensorTest_value S s U _ x hx)
      (fun x hx => actualNormalSheetTensorTest_value S s U _ x hx) hread j input
  have hformalAll (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) (x : Model 4) :
      actualNormalTransposeScalarKernel S hS s z0 eta Theta j input x =
        finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out j input)
          (actualNormalLowerScalarMatrix S hS s z0 r out j input) psi
          (EuclideanSpace.basisFun (Fin 4) ℝ) x := by
    by_cases hx : x ∈ U
    · exact hformal j input hx
    · have hxpsi : x ∉ tsupport psi := fun hh => hx (hps hh)
      rw [actualNormalTransposeScalarKernel,
        actualNormalWeightedTransposePairing_zero S hS s _ eta Theta (tsupport psi) hetas hThetas x hxpsi,
        finiteFormalTranspose_zero_of_notMem_tsupport _ _ psi _ x hxpsi]
  have hw := actualMaximalGraph_normalRow_integral S hS circle0 side anchor s z0 q0 U hU hUoff
    hinj hUtail Z hZ hZgerm r vpsi hvpsic (hvps.trans hps) f hf F hF hself C hC hfC hFC himage hread
    u w chi chiTime hchi hchiTime hcchi huw hschi
  let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  calc
    _ = ∫ x, actualNormalWeightedTransposePairing S hS s A eta Theta x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Fintype.sum_prod_type,actualNormalWeightedTransposePairing_frozen_expansion S hS s z0 hz0]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro input _
      exact congrArg (fun y => actualSignedNormalValue S s z0 (if side then 1 else -1)
        circle0 side anchor u chi input j x * y) (hformalAll j input x).symm
    _ = ∫ x, inner ℝ (actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
        circle0 side anchor u w chi chiTime r x) (vpsi x) := hw.2.2
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact actualCoefficientDual_smul_pairing out _ (psi x)

#print axioms exists_actualMaximalNormalFormalPatch
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch
end

import KnotHolonomy.ContractRevision20261029.ActualNormalScalarUnitComparison
import KnotHolonomy.ContractRevision20261029.ActualFormalTransposeFiniteFlux

/-! Collapse the finite coefficient-basis index in the SAME actual
normal operator. Its principal coefficient is diagonal in that index;
the original full reference/LC lower matrix is not discarded. The
corrected source has the original positive divergence correction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualSignedNormalFiniteFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open ActualNormalFourSourceL2 ActualNormalCoulombCoefficients ActualNormalCoulombDivergenceCorrection
open ActualNormalScalarUnitComparison ActualNormalFrozenScalarUnits ActualSignedNormalCoulombData
open ActualFormalTransposeFiniteFlux ActualFiniteFormalAdjointIdentification ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem actualNormalScalarPrincipal_fderiv
    (s : Completion.Surface disk) (z0 : Model 4) (r j d : Fin 4)
    (out input : Fin ASDDomains.coefficientDimension) (z v : Model 4) :
    fderiv ℝ (actualNormalScalarPrincipalCoefficient S s z0 r out j input d) z v =
      if input=out then fderiv ℝ (actualNormalCoulombCoefficient S s z0 r j d) z v else 0 := by
  change fderiv ℝ (fun y => if input=out then actualNormalCoulombCoefficient S s z0 r j d y else 0) z v = _
  by_cases h : input=out
  · simp only [actualNormalScalarPrincipalCoefficient,if_pos h]
  · simp only [actualNormalScalarPrincipalCoefficient,if_neg h,fderiv_const_apply,
      ContinuousLinearMap.zero_apply]

theorem actualNormalScalarPrincipal_divergence_sum
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (value : Fin 4 → Fin ASDDomains.coefficientDimension → Model 4 → ℝ) (z : Model 4) :
    (∑ i : Fin 4 × Fin ASDDomains.coefficientDimension, ∑ d : Fin 4,
      fderiv ℝ (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2 d) z
        (EuclideanSpace.basisFun (Fin 4) ℝ d) * value i.1 i.2 z) =
      actualNormalCoulombDivergenceCorrection S s z0 r (fun j => value j out) z := by
  classical
  rw [Fintype.sum_prod_type]
  unfold actualNormalCoulombDivergenceCorrection actualNormalCoulombCoefficientPartial
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single out]
  · simp only [actualNormalScalarPrincipal_fderiv,if_true]
  · intro input _ hi
    simp only [actualNormalScalarPrincipal_fderiv,if_neg hi,zero_mul,Finset.sum_const_zero]
  · simp

theorem actualNormalScalarPrincipal_flux_sum
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (value : Fin 4 → Fin ASDDomains.coefficientDimension → Model 4 → ℝ)
    (psi : Model 4 → ℝ) :
    (∑ i : Fin 4 × Fin ASDDomains.coefficientDimension, ∑ d : Fin 4,
      ∫ z, (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2 d z * value i.1 i.2 z) *
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) =
      ∑ j : Fin 4, ∑ d : Fin 4, ∫ z,
        (actualNormalCoulombCoefficient S s z0 r j d z * value j out z) *
          fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single out]
  · simp only [actualNormalScalarPrincipalCoefficient,if_true]
  · intro input _ hi
    simp only [actualNormalScalarPrincipalCoefficient,if_neg hi,zero_mul,
      integral_zero,Finset.sum_const_zero]
  · simp

theorem actualSignedNormalLower_scalar_sum (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) :
    (∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
      actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2 z *
        actualSignedNormalValue S s z0 c circle0 side anchor u chi i.2 i.1 z) =
      actualSignedNormalLower S hS s z0 c circle0 side anchor u chi out r z := by
  simpa only [Fintype.sum_prod_type,actualSignedNormalValue,actualSignedNormalLower] using
    (actualNormalLowerScalarMatrix_expansion S hS s z0 hz0 r out
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S c circle0 side anchor u chi)) z).symm

theorem actualSignedNormalFiniteCorrectedSource (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) :
    finiteCorrectedSource
      (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
        actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
      (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
      (fun i => actualSignedNormalValue S s z0 c circle0 side anchor u chi i.2 i.1)
      (fun y => ASDDomains.coefficientBasis.repr
        (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r y) out)
      (EuclideanSpace.basisFun (Fin 4) ℝ) z =
      actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r z := by
  unfold finiteCorrectedSource
  rw [actualSignedNormalLower_scalar_sum S hS s z0 hz0]
  rw [actualNormalScalarPrincipal_divergence_sum S s z0 r out
    (fun j input => actualSignedNormalValue S s z0 c circle0 side anchor u chi input j)]
  rfl

/-- This final finite-index reduction receives the actual formal weak
equation. All coefficient, value, source and integrability hypotheses of
the analytic flux receiver are supplied from the original geometry and
boundary Hilbert carriers; no rough field is differentiated. -/
theorem actualSignedNormalFormal_weak_flux (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (c : ℝ) (hc : c*c=1) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcompact : HasCompactSupport chi)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi)
    (hpsiU : tsupport psi ⊆ U)
    (hweak : (∫ z, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
        actualSignedNormalValue S s z0 c circle0 side anchor u chi i.2 i.1 z *
          finiteFormalTranspose (actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
            (actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2) psi
            (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, ASDDomains.coefficientBasis.repr
        (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r z) out * psi z) :
    (∫ z, actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r z * psi z) =
      -(∑ j : Fin 4, ∑ d : Fin 4, ∫ z,
        (actualNormalCoulombCoefficient S s z0 r j d z *
          actualSignedNormalValue S s z0 c circle0 side anchor u chi out j z) *
            fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have h := finiteFormalTranspose_weak_flux U hU
    (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualNormalScalarPrincipalCoefficient S s z0 r out i.1 i.2)
    (fun i d => (actualNormalScalarPrincipalCoefficient_contDiffOn S hS s z0 r out i.1 i.2 d).mono hUcover)
    (fun i => actualNormalLowerScalarMatrix S hS s z0 r out i.1 i.2)
    (fun i => actualSignedNormalValue S s z0 c circle0 side anchor u chi i.2 i.1)
    (fun i => (actualNormalLowerScalarMatrix_contDiffOn S hS s z0 r out i.1 i.2).continuousOn.mono hUcover)
    (fun i => actualSignedNormalValue_locallyL2 S hS s z0 c hc circle0 side anchor u chi hchiC hcompact U hUcover i.2 i.1)
    (fun y => ASDDomains.coefficientBasis.repr
      (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r y) out)
    (actualSignedEndNormalFourSource_scalar_locallyL2 S hS s z0 c hc circle0 side anchor
      u w chi chiTime hchi hchiTime hcompact U hUcover r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hpsiU hweak
  simpa only [actualSignedNormalFiniteCorrectedSource S hS s z0 hz0,
    actualNormalScalarPrincipal_flux_sum S s z0 r out
      (fun j input => actualSignedNormalValue S s z0 c circle0 side anchor u chi input j) psi] using h

#print axioms actualNormalScalarPrincipal_divergence_sum
#print axioms actualNormalScalarPrincipal_flux_sum
#print axioms actualSignedNormalFiniteCorrectedSource
#print axioms actualSignedNormalFormal_weak_flux
end KnotHolonomy.ContractRevision20261029.ActualSignedNormalFiniteFlux
end

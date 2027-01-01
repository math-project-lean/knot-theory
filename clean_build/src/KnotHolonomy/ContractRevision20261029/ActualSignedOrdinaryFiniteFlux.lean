import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFormalPatch
import KnotHolonomy.ContractRevision20261029.ActualFormalTransposeFiniteFlux

/-! The exact ordinary finite-flux source is the original full source
minus every lower term plus the positive coefficient-divergence term.
Its local L2 is supplied by the original boundary Hilbert carriers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualSignedOrdinaryFiniteFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryRowFormalIdentification ActualFormalTransposeFiniteFlux ActualFiniteFormalAdjointIdentification
open ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualSignedOrdinaryValue (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) : Model 4 → ℝ :=
  actualOrdinaryFrozenScalarValue S q z0 (actualSignedBoundarySuspension S c circle0 side anchor u chi) j out

def actualSignedOrdinaryCoulombSource (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) : Model 4 → ℝ :=
  finiteCorrectedSource
    (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
    (fun i => actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi i.2 i.1)
    (actualOrdinaryScalarSourceRows S q z0
      (actualSignedEndScalarSource S c side anchor u w chi chiTime)
      (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime) r out)
    (EuclideanSpace.basisFun (Fin 4) ℝ)

theorem actualSignedOrdinaryCoulomb_value_source_locallyL2 (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (hc : c*c=1) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcompact : HasCompactSupport chi)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (out : Fin ASDDomains.coefficientDimension) :
    (∀ j, LocallyL2 U (actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi out j)) ∧
      (∀ r, LocallyL2 U (actualSignedOrdinaryCoulombSource S q z0 c circle0 side anchor u w chi chiTime out r)) := by
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hv (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :
      LocallyL2 U (actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi input j) := by
    intro P hP hPU
    exact actualSignedBoundarySuspension_ordinary_locallyL2 S hS q z0 c hc circle0 side anchor
      u chi hchiC hcompact j input P hP (hPU.trans hUQ)
  refine ⟨fun j => hv j out,?_⟩
  intro r
  apply finiteCorrectedSource_locallyL2 U hU
    (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
    (fun i d => (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d).mono hUQ)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
    (fun i => actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi i.2 i.1)
    (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn.mono hUQ)
    (fun i => hv i.1 i.2)
  intro P hP hPU
  exact actualSignedEndSource_ordinary_rows_locallyL2 S hS q z0 c hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact r out P hP (hPU.trans hUQ)

theorem actualOrdinaryScalarPrincipal_flux_sum
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (value : Fin 4 → Fin ASDDomains.coefficientDimension → Model 4 → ℝ) (psi : Model 4 → ℝ) :
    (∑ i : Fin 4 × Fin ASDDomains.coefficientDimension, ∑ d : Fin 4,
      ∫ z, (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2 d z * value i.1 i.2 z) *
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) =
      ∑ j : Fin 4, ∑ d : Fin 4, ∫ z,
        (actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z * value j out z) *
          fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single out]
  · simp only [actualOrdinaryScalarPrincipalCoefficient,if_true]
  · intro input _ hi
    simp only [actualOrdinaryScalarPrincipalCoefficient,if_neg hi,zero_mul,integral_zero,Finset.sum_const_zero]
  · simp

theorem actualSignedOrdinaryFormal_weak_flux (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (c : ℝ) (hc : c*c=1) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcompact : HasCompactSupport chi)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ U)
    (hweak : (∫ z, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
        actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi i.2 i.1 z *
          finiteFormalTranspose (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
            (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2) psi (EuclideanSpace.basisFun (Fin 4) ℝ) z) =
      ∫ z, actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S c side anchor u w chi chiTime)
        (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime) r out z * psi z) :
    (∫ z, actualSignedOrdinaryCoulombSource S q z0 c circle0 side anchor u w chi chiTime out r z * psi z) =
      -(∑ j : Fin 4, ∑ d : Fin 4, ∫ z,
        (actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
          actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi out j z) *
            fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hv (i : Fin 4 × Fin ASDDomains.coefficientDimension) :
      LocallyL2 U (actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi i.2 i.1) := by
    intro P hP hPU
    exact actualSignedBoundarySuspension_ordinary_locallyL2 S hS q z0 c hc circle0 side anchor
      u chi hchiC hcompact i.1 i.2 P hP (hPU.trans hUQ)
  have hg : LocallyL2 U (actualOrdinaryScalarSourceRows S q z0
      (actualSignedEndScalarSource S c side anchor u w chi chiTime)
      (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime) r out) := by
    intro P hP hPU
    exact actualSignedEndSource_ordinary_rows_locallyL2 S hS q z0 c hc circle0 side anchor
      u w chi chiTime hchi hchiTime hcompact r out P hP (hPU.trans hUQ)
  have h := finiteFormalTranspose_weak_flux U hU
    (fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
    (fun i d => (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d).mono hUQ)
    (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
    (fun i => actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi i.2 i.1)
    (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn.mono hUQ)
    hv _ hg (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps hweak
  simpa only [actualSignedOrdinaryCoulombSource,actualOrdinaryScalarPrincipal_flux_sum S q z0 r out
    (fun j input => actualSignedOrdinaryValue S q z0 c circle0 side anchor u chi input j) psi] using h

#print axioms actualSignedOrdinaryCoulomb_value_source_locallyL2
#print axioms actualOrdinaryScalarPrincipal_flux_sum
#print axioms actualSignedOrdinaryFormal_weak_flux
end KnotHolonomy.ContractRevision20261029.ActualSignedOrdinaryFiniteFlux
end

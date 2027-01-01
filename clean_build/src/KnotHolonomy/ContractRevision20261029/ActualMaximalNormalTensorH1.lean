import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalLocalH1

set_option synthInstance.maxHeartbeats 1000000

/-! Recover the literal normal tensor coefficients from the one fixed
inverse-Gram Coulomb coordinates. Every constant scalar linear readout
of the SAME rough tensor is locally H1. This is a finite identity in the
original coefficient basis, with no orthonormality or field derivative
assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTensorH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open ActualSupportedEndSuspension ActualSignedNormalCoulombData ActualNormalCoulombValueL2
open ActualNormalFrozenScalarUnits ActualMaximalNormalLocalH1

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalTensor_linearReadout_frozen
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ)
    (z : Model 4) :
    L (T z) = ∑ j : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      L (actualNormalFrozenOneUnit S s z0 j out) * actualNormalFrozenScalarCoefficient S s z0 j out T z := by
  conv_lhs => rw [actualNormalTensor_frozen_expansion S s z0 hz0 (T z)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro out _
  exact mul_comm _ _

theorem actualNormalTensor_linearReadout_localSobolev
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4)) (hU : IsOpen U) (order : ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hT : ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U (actualNormalFrozenScalarCoefficient S s z0 j out T) order)
    (L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ) :
    nativeLocalFourierSobolev U (fun z => L (T z)) order := by
  have he := funext (actualNormalTensor_linearReadout_frozen S s z0 hz0 T L)
  rw [he]
  apply nativeLocalFourierSobolev_finsetSum Finset.univ U order
  intro j
  apply nativeLocalFourierSobolev_finsetSum Finset.univ U order
  intro out
  exact nativeLocalFourierSobolev_mul_contDiffOn hU (hT j out) contDiffOn_const

theorem actualMaximalNormalTail_tensor_readouts_H1 (hS : S.GeometryConditions)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ,
          nativeLocalFourierSobolev Q (fun z => L
            (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
              circle0 side anchor u chi) z)) 1 := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualMaximalNormalTail_local_H1 S hS circle0 side anchor s z0
    U hU hUcover hz0 hUtail
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi L
  exact actualNormalTensor_linearReadout_localSobolev S s z0 (hUcover hz0) Q hQ 1 _
    (fun j out => hgain u w chi chiTime hchi hchiTime hcompact huw hschi out j) L

/-- In particular the original coefficient-basis coordinate of each
actual tensor slot has H1 regularity on that same axis-inclusive Q. -/
theorem actualNormalTensor_coordinate_localSobolev
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (U : Set (Model 4)) (hU : IsOpen U) (order : ℝ)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hT : ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U (actualNormalFrozenScalarCoefficient S s z0 j out T) order)
    (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev U (fun z => ASDDomains.coefficientBasis.repr
      (T z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out) order := by
  let L := (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))
  exact actualNormalTensor_linearReadout_localSobolev S s z0 hz0 U hU order T hT L

#print axioms actualNormalTensor_linearReadout_frozen
#print axioms actualNormalTensor_linearReadout_localSobolev
#print axioms actualMaximalNormalTail_tensor_readouts_H1
#print axioms actualNormalTensor_coordinate_localSobolev
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTensorH1
end

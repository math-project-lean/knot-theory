import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryLocalH1

/-! The exact frozen inverse returns H1 to the literal ORIGINAL ordinary
tensorCoefficient. This identity holds for every coordinate point; no
off-chart vanishing and no orthonormal coefficient basis are assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryTensorH1
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFredholm NativeEndParameterGeometry NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryMaximalL2 ActualSignedOrdinaryFiniteFlux ActualMaximalOrdinaryLocalH1
open ActualFrozenTwoTensorTrace ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryScalarCoefficient_from_frozen
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1) (i : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => i) out z =
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j i *
        actualOrdinaryFrozenScalarValue S q z0 T j out z := by
  have h := fixedMatrixFrame_inverse
    (fun b => tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => b) out z)
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrame_matrix_inverse S.completion S.metricData.metric q z0 hz0).1 i
  simpa only [fixedMatrixFrame,smul_eq_mul,actualOrdinaryFrozenScalarValue] using h.symm

theorem actualOrdinaryCoefficient_localSobolev_of_frozen
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (U : Set (Model 4)) (hU : IsOpen U) (order : ℝ)
    (T : CovariantTensor S.bundle 1)
    (hT : ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev U (actualOrdinaryFrozenScalarValue S q z0 T j out) order)
    (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    nativeLocalFourierSobolev U
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q index out) order := by
  have hi : index = (fun _ => index 0) := by
    funext k
    exact congrArg index (Subsingleton.elim _ _)
  rw [hi]
  have he := funext (actualOrdinaryScalarCoefficient_from_frozen S q z0 hz0 T (index 0) out)
  rw [he]
  apply nativeLocalFourierSobolev_finsetSum Finset.univ U order
  intro j
  exact nativeLocalFourierSobolev_mul_contDiffOn hU (hT j out) contDiffOn_const

theorem actualMaximalOrdinaryTail_original_coordinates_H1
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ extChartAt (𝓡 4) q q ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ Q, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
          nativeLocalFourierSobolev Q
            (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
              (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
              q index out) 1 := by
  obtain ⟨Q,hQ,hqQ,hQQ,hQtail,hgain⟩ :=
    actualMaximalOrdinaryTail_local_H1 S hS circle0 side anchor q hqtail
  refine ⟨Q,hQ,hqQ,hQQ,hQtail,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs index out
  exact actualOrdinaryCoefficient_localSobolev_of_frozen S q (extChartAt (𝓡 4) q q)
    (hQQ hqQ).1 Q hQ 1 _
    (fun j out => hgain u w chi chiTime hchi hchiTime hc huw hs out j) index out

#print axioms actualOrdinaryScalarCoefficient_from_frozen
#print axioms actualOrdinaryCoefficient_localSobolev_of_frozen
#print axioms actualMaximalOrdinaryTail_original_coordinates_H1
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryTensorH1
end

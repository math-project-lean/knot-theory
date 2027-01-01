import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalCovariantRows
import KnotHolonomy.ContractRevision20261029.ActualWeakMetricGreen

/-! Supply the weak-partial data of the actual metric Green theorem from
the SAME original maximal field and the SAME covariant tensor whose rows
are the actual source. The full reference/LC correction is subtracted
only to read a weak ordinary partial and is added back exactly. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalWeakGreenData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualNormalFourSourceL2
open ActualNormalCoulombCoefficients ActualNormalFrozenWeakTensor ActualMaximalNormalCovariantRows
open ActualNormalLowerCoefficientOperators ActualNormalLowerL2 ActualNormalOneFormJetExpansion
open ActualMetricGreenLowerCoefficients ActualWeakMetricGreen
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
local instance modelTensorOperatorNormedAddCommGroup :
    NormedAddCommGroup ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedAddCommGroup
local instance modelTensorOperatorNormedSpace :
    NormedSpace ℝ ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedSpace

def actualNormalOneValue
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (b : Fin 4) (z : Model 4) : AdjointModel := T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)

def actualNormalWeakPartialVector
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (z : Model 4) : AdjointModel :=
  D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]-
    actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) a b z (T z)

theorem actualNormalWeakPartialVector_covariant
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (z : Model 4) :
    modelWeakOneDerivative (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s)
      (actualNormalOneValue T) (actualNormalWeakPartialVector S hS s T D) a b z =
        D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
  unfold modelWeakOneDerivative actualNormalWeakPartialVector
  rw [actualOneFormCoordinateRemainderOperator_apply]
  simp only [actualOneFormCoordinateRemainder,modelOneLower,actualNormalOneValue,sub_add_cancel]

theorem actualNormalWeakPartialVector_coefficient
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    ASDDomains.coefficientBasis.repr (actualNormalWeakPartialVector S hS s T D a b z) out =
      ASDDomains.coefficientBasis.repr (D z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out-
      ASDDomains.coefficientBasis.repr
        (actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) a b z (T z)) out := by
  simp only [actualNormalWeakPartialVector,map_sub,Finsupp.sub_apply]

def actualNormalOneWeakGreenData (U : Set (Model 4))
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
  (∀ b out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out)) ∧
  (∀ a b out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr
    (actualNormalWeakPartialVector S hS s T D a b z) out)) ∧
  ∀ a b out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
    (∫ z, ASDDomains.coefficientBasis.repr (actualNormalWeakPartialVector S hS s T D a b z) out*test z) =
      -(∫ z, ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))

theorem actualNormalOneWeakGreenData_of_covariant
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hT : ∀ P, IsCompact P → P ⊆ U → MemLp T 2 (volume.restrict P))
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hw : ∀ a b out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, (ASDDomains.coefficientBasis.repr (D z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out-
        ASDDomains.coefficientBasis.repr
          (actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) a b z (T z)) out)*test z) =
        -(∫ z, ASDDomains.coefficientBasis.repr (actualNormalOneValue T b z) out*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))) :
    actualNormalOneWeakGreenData S hS s U T D := by
  refine ⟨?_,?_,?_⟩
  · intro b out P hP hPU
    exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).comp_memLp' (hT P hP hPU))
  · intro a b out P hP hPU
    apply (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    apply MemLp.sub
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]).comp_memLp' (hD P hP hPU)
    · exact actualCompactContinuous_clm_memLp P hP _ T
        ((actualOneFormCoordinateRemainderOperator_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) _ (referenceCoverCoefficients_condition S hS s).1 a b).continuousOn.mono
            (hPU.trans hUc)) (hT P hP hPU)
  · intro a b out test ht hc hs
    simpa only [actualNormalWeakPartialVector_coefficient] using hw a b out test ht hc hs

/-- Direct original maximal-domain supplier. The new Green-data predicate
is a proved conclusion about the SAME tensor, never a domain hypothesis. -/
theorem actualMaximalNormalFullCover_weak_Green_data
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalOneWeakGreenData S hS s V T D ∧
          ∀ row, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
              circle0 side anchor u w chi chiTime row z =
              actualCoulombTargetSign row • normalFourJetReadout S s z0 z
                (actualNormalTensorFrozenArray S s z0 (D z)) row := by
  obtain ⟨V,hV,hzV,hVU,hrows⟩ := actualMaximalNormalFullCover_covariant_rows S hS circle0 side anchor
    s z0 U hU hUc hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hs
  dsimp only
  obtain ⟨D,hD,hw,hsource⟩ := hrows u w chi chiTime hchi hchiTime hcompact huw hs
  refine ⟨D,hD,?_,hsource⟩
  apply actualNormalOneWeakGreenData_of_covariant S hS s V (hVU.trans hUc) _ D ?_ hD
    (fun a b out => hw b out a)
  intro P hP hPV
  have hc : (if side then (1 : ℝ) else -1)*(if side then (1 : ℝ) else -1)=1 := by cases side <;> norm_num
  exact actualSignedBoundarySuspension_normal_compact_memLp S hS s _ hc circle0 side anchor u chi
    (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hcompact P hP
      (hPV.trans (hVU.trans hUc))

#print axioms actualNormalWeakPartialVector_covariant
#print axioms actualNormalOneWeakGreenData_of_covariant
#print axioms actualMaximalNormalFullCover_weak_Green_data
end KnotHolonomy.ContractRevision20261029.ActualNormalWeakGreenData
end

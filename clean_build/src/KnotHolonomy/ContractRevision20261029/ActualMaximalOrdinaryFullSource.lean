import KnotHolonomy.ContractRevision20261029.ActualOrdinaryFourRowsFullSource
import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryCovariantRows

/-! The SAME genuine ordinary covariant weak tensor of every original
maximal boundary field has the full physical scalar/selfdual source.
The geometry patch precedes all pairs and cutoffs. No source equation,
regularity, or equality of maximal and minimal domains is a new input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFullSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFredholm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryPhysicalTensorInverse ActualOrdinaryFourRowsFullSource
open ActualOrdinaryRowSourcePairing ActualOrdinaryMaximalL2 ActualOrdinaryFourRowReadout ActualOrdinaryLowerRows
open ActualMaximalOrdinaryCovariantRows ActualNormalFourRowsFullSource
open ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualSignedOrdinaryFullSourceAt
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
    (∑ i : Fin 4, actualOrdinaryPointTensor S q z D
      ![metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i,
        metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i]) =
      actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
        ((extChartAt (𝓡 4) q).symm z) ![] ∧
    (actualOrdinaryPointSelfDual S q z D).toContinuousMultilinearMap =
      actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime
        ((extChartAt (𝓡 4) q).symm z)

include hS in
theorem actualSignedOrdinaryFullSourceAt_of_rows
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hrows : ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
        (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime) r out z =
      ASDDomains.coefficientBasis.repr
        (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
          (fun a b => D ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) r) out) :
    actualSignedOrdinaryFullSourceAt S circle0 side anchor q u w chi chiTime z D := by
  obtain ⟨B,hBT,hB⟩ := actualSignedEndTwoSource_selfDualAt_all S hS circle0 side anchor
    u w chi chiTime ((extChartAt (𝓡 4) q).symm z)
  have h := actualOrdinary_full_source_of_rows S q z0 hz0 z hz D
    (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
      ((extChartAt (𝓡 4) q).symm z) Fin.elim0) B hB (fun r => ?_)
  · exact ⟨h.1,(congrArg ContinuousAlternatingMap.toContinuousMultilinearMap h.2).trans hBT⟩
  · apply ASDDomains.coefficientBasis.repr.injective
    ext out
    rw [actualOrdinarySourceFourRows_repr S q z0 z hz _ _ B hBT]
    exact hrows r out

theorem actualMaximalOrdinaryTail_full_source
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ extChartAt (𝓡 4) q q ∈ V ∧
      V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ V, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          (∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, (ASDDomains.coefficientBasis.repr (D z
                ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
                ASDDomains.coefficientBasis.repr (actualOrdinaryRemainderLinear S q z d j
                  (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) out) * test z) =
                -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out z *
                  fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d))) ∧
          ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedOrdinaryFullSourceAt S circle0 side anchor q u w chi chiTime z (D z) := by
  obtain ⟨V,hV,hqV,hVQ,hVtail,hdata⟩ :=
    actualMaximalOrdinaryTail_covariant_rows S hS circle0 side anchor q hqtail
  refine ⟨V,hV,hqV,hVQ,hVtail,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨D,hD,hweak,hrows⟩ := hdata u w chi chiTime hchi hchiTime hc huw hs
  refine ⟨D,hD,hweak,?_⟩
  filter_upwards [hrows (extChartAt (𝓡 4) q q) (hVQ hqV).1] with z hz
  intro hzV
  exact actualSignedOrdinaryFullSourceAt_of_rows S hS circle0 side anchor q
    (extChartAt (𝓡 4) q q) (hVQ hqV).1 u w chi chiTime z (hVQ hzV) (D z) (hz hzV)

#print axioms actualSignedOrdinaryFullSourceAt_of_rows
#print axioms actualMaximalOrdinaryTail_full_source
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFullSource
end

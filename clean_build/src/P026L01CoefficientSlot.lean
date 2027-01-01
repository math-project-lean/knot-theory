import P026FoundationGG31

/-! The L01 port consumes the original connection coefficient expression.
Only its actual local first derivative slot is constructed here; no formal
adjoint or new analytic domain hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026L01
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint ASDGeometry FloerObjects ASDConfiguration EndpointIndexContracts
open CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryConnectionOperator
open P026Connection
open NativeCoverCoordinateDifferential NativeOrbifoldBaseDifferential

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle

/-- Literal native local coefficient expression, retaining the original
chosen ordinary chart, original bundle trivialization and original basis. -/
def ordinaryCoefficientSlot (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (z : Model 4) (i : Fin 4) (out : Fin coefficientDimension) : ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fderiv ℝ (fun w => nativeSectionCoefficient AdjointModel coefficientBasis a T out
      ((extChartAt (𝓡 4) a).symm w)) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
    ∑ input, connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis a
      i out input z * nativeSectionCoefficient AdjointModel coefficientBasis a T input
        ((extChartAt (𝓡 4) a).symm z)

def ordinaryCoordinateSection (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (z : Model 4) : AdjointModel := by
  letI := S.completion.ambientCharts
  exact (trivializationAt AdjointModel (Fiber S.bundle) a
    ⟨(extChartAt (𝓡 4) a).symm z, T ((extChartAt (𝓡 4) a).symm z)⟩).2

/-- Actual application of the original coefficient formula to S.nativeAdjoint.
The source condition is the original local coordinate domain, not a new
global-frame or connection hypothesis. -/
theorem ordinaryCoefficientSlot_actual (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (z : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (_hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) a)
      (i : Fin 4) (out : Fin coefficientDimension),
    ordinaryCoefficientSlot x d S a T z i out =
      coefficientBasis.repr
        (trivializationAt AdjointModel (Fiber S.bundle) a
          ⟨(extChartAt (𝓡 4) a).symm z,
            S.nativeAdjoint.val T ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i)⟩).2 out := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.smoothBundle
  intro hz i out
  exact (nativeConnection_sectionCoefficient_formula AdjointModel S.nativeAdjoint.val
    coefficientBasis a z hz T hT.contMDiffAt i out).symm

/-- The zero-order term is exactly the retained ordinaryReferenceOperator,
with the same coefficientBasis and original native connection. -/
theorem ordinaryCoefficientSlot_operator (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (z : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) a)
      (i : Fin 4) (out : Fin coefficientDimension),
    ordinaryCoefficientSlot x d S a T z i out =
      fderiv ℝ (fun w => nativeSectionCoefficient AdjointModel coefficientBasis a T out
          ((extChartAt (𝓡 4) a).symm w)) z (EuclideanSpace.basisFun (Fin 4) ℝ i) +
        coefficientBasis.repr
          (ordinaryReferenceOperator S a z hz i (ordinaryCoordinateSection x d S a T z)) out := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hz i out
  rw [ordinaryReferenceOperator_repr]
  rfl

/-- Actual retained d+A, read in the same original ordinary coefficient
expression along the true physical coordinate arrow. Each coefficient of
the actual arrow derivative multiplies its original native tangent slot. -/
theorem retainedCoefficientSlot_actual (hS : S.GeometryConditions)
    (p : Completion.Surface d.disk) (a : Complement S.completion)
    (T : ASDAdjoint.Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (ha : coverPoint n (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) a).source)
      (hb : coverPoint n (S.atlas.charts p).chart z ∈
        (trivializationAt AdjointModel (Fiber S.bundle) a).baseSet)
      (v : Model 4) (out : Fin coefficientDimension),
    coefficientBasis.repr
      ((trivializationAt AdjointModel (Fiber S.bundle) a).continuousLinearEquivAt ℝ
        (coverPoint n (S.atlas.charts p).chart z) hb
        (((S.atlas.charts p).fiberIsometry z).symm
          (localDerivative (retainedCoefficients x d S hS p)
            (localLift S.bundle (S.atlas.charts p) T) z.val v))) out =
      ∑ i : Fin 4,
        (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts p) a) z.val v) i *
          ordinaryCoefficientSlot x d S a T
            (coverCoordinates S.bundle (S.atlas.charts p) a z.val) i out := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro ha hb v out
  let y := coverCoordinates S.bundle (S.atlas.charts p) a z.val
  have hyvalue : y = (extChartAt (𝓡 4) a) (coverPoint n (S.atlas.charts p).chart z) := by
    dsimp [y, coverCoordinates]
    rw [coverBaseExtension_apply]
  have hbase : (extChartAt (𝓡 4) a).symm y = coverPoint n (S.atlas.charts p).chart z := by
    rw [hyvalue]
    exact (extChartAt (𝓡 4) a).left_inv ha
  have hy : y ∈ chartDomain AdjointModel (V := Fiber S.bundle) a := by
    refine ⟨?_, ?_⟩
    · rw [hyvalue]
      exact (extChartAt (𝓡 4) a).map_source ha
    · change (extChartAt (𝓡 4) a).symm y ∈
        (trivializationAt AdjointModel (Fiber S.bundle) a).baseSet
      rw [hbase]
      exact hb
  let L := (coefficientBasis.coord out).comp
    ((trivializationAt AdjointModel (Fiber S.bundle) a).continuousLinearEquivAt ℝ
      (coverPoint n (S.atlas.charts p).chart z) hb).toLinearMap
  rw [retainedDerivative_actual x d S hS p T hT z v, LinearIsometryEquiv.symm_apply_apply]
  change L (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts p).chart z)
    (coverTangent n (S.atlas.charts p).chart z v)) = _
  rw [coverTangent_eq_coordinate_sum S.bundle (S.atlas.charts p) a z ha v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := ordinaryCoefficientSlot_actual x d S a T hT y hy i out
  rw [← nativeFixedChartField_on_chart a y hy.1 i, hbase] at h
  exact h.symm

/-- Material L01 caller through an actual original retained atlas arrow.
Its target d+A slot is expressed with the source's true physical coordinate
differential and the same ordinary native coefficient expression. -/
theorem retainedArrowCoefficientSlot_actual (hS : S.GeometryConditions)
    (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let w := P026ReferenceArrow.transitionPoint S p q F z hz
    ∀ (ha : coverPoint n (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) a).source)
      (hb : coverPoint n (S.atlas.charts q).chart w ∈
        (trivializationAt AdjointModel (Fiber S.bundle) a).baseSet)
      (v : Model 4) (out : Fin coefficientDimension),
    coefficientBasis.repr
      ((trivializationAt AdjointModel (Fiber S.bundle) a).continuousLinearEquivAt ℝ
        (coverPoint n (S.atlas.charts q).chart w) hb
        (((S.atlas.charts q).fiberIsometry w).symm
          (localDerivative (retainedCoefficients x d S hS q)
            (localLift S.bundle (S.atlas.charts q) T) (F.change z.val)
            (fderiv ℝ F.change z.val v)))) out =
      ∑ i : Fin 4,
        (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts p) a) z.val v) i *
          ordinaryCoefficientSlot x d S a T
            (coverCoordinates S.bundle (S.atlas.charts p) a z.val) i out := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro w ha hb v out
  have hqa : coverPoint n (S.atlas.charts q).chart w ∈ (extChartAt (𝓡 4) a).source := by
    rw [P026ReferenceArrow.transitionPoint_base]
    exact ha
  have h := retainedCoefficientSlot_actual x d S hS q a T hT w hqa hb
    (fderiv ℝ F.change z.val v) out
  have hc : coverCoordinates S.bundle (S.atlas.charts q) a (F.change z.val) =
      coverCoordinates S.bundle (S.atlas.charts p) a z.val :=
    P026ReferenceArrow.coverCoordinates_transition S p q F a z hz
  have hd : fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts q) a) (F.change z.val)
        (fderiv ℝ F.change z.val v) =
      fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts p) a) z.val v :=
    P026ReferenceArrow.coverCoordinates_transition_derivative S p q F a z hz ha v
  dsimp only [w, P026ReferenceArrow.transitionPoint] at h
  rw [hc, hd] at h
  exact h

open Geometry.GG26CanonicalFibre

/-- On the actual same initial cap fibre, the L01 coefficient slot is
literally the ordinary derivative of the original fibre-coordinate scalar. -/
theorem capCoefficientSlot_actual (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
    (anchor : Circle) (s : Model 4 → V S hS hAb anchor) (z v : Model 4)
    (hs : DifferentiableAt ℝ s z) (out : Fin coefficientDimension) :
    coefficientBasis.repr ((initialFrame S hS hAb anchor).symm
      (localDerivative (capCoefficients x d S hS hAb anchor) s z v)) out =
      fderiv ℝ (fun y => coefficientBasis.repr ((initialFrame S hS hAb anchor).symm (s y)) out)
        z v := by
  let C : V S hS hAb anchor →L[ℝ] ℝ :=
    (coefficientBasis.coord out).toContinuousLinearMap.comp
      (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change C (localDerivative (capCoefficients x d S hS hAb anchor) s z v) =
    fderiv ℝ (C ∘ s) z v
  rw [capDerivative_actual]
  exact (congrArg (fun D : Model 4 →L[ℝ] ℝ => D v)
    (C.hasFDerivAt.comp z hs.hasFDerivAt).fderiv).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026L01

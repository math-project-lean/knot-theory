import P026GG28GG30Data
import P026L01CoefficientSlot
import P026SelectedDerivativePieces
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

open GG28Construction Geometry.GG06.Rescue809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.OriginalFrame809 Geometry.GG02.NormalizedFamily809
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7

def selectedRetainedSection (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (T : ASDAdjoint.Section S.bundle) (y : E4) : F i :=
  (e i).symm (localLift S.bundle (S.atlas.charts p) T
    ((retained950NativeGauge (retained984Weight x d n S p bp.val)).symm y))

/-- The actual prescribed selected derivative in a retained chart reads
exactly the original reference derivative under its unchanged 950 gauge. -/
theorem selectedRetainedDerivative (M : GG28Construction.ModelBundle x d S anchor hn D7)
    (D30 : GG30Data x d n S hS hAb anchor hn D7 M)
    (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (T : ASDAdjoint.Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z w : E4) :
    let Q := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    ∀ hz : Q z ∈ OffAxisSource (G := S.completion) n (S.atlas.charts p).chart,
    e i (localDerivative (D30.coefficients i)
      (selectedRetainedSection x d S hS hAb anchor hn D7 i p bp T) z w) =
    localDerivative (retainedCoefficients x d S hS p)
      (localLift S.bundle (S.atlas.charts p) T) (Q z) (Q w) := by
  intro Q hz
  have hl : DifferentiableAt ℝ (localLift S.bundle (S.atlas.charts p) T) (Q z) :=
    (Geometry.GG13CoverLift.actual_localLift_smoothAt S p T hT ⟨Q z,hz⟩).differentiableAt (by simp)
  have hlQ : DifferentiableAt ℝ (fun y => localLift S.bundle (S.atlas.charts p) T (Q y)) z :=
    hl.comp z Q.differentiableAt
  have hs : DifferentiableAt ℝ (selectedRetainedSection x d S hS hAb anchor hn D7 i p bp T) z :=
    (e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp z
      hlQ
  rw [D30.prescribed]
  change e i (localDerivative (conjugateCoefficients (e i)
    (selectedModelCoefficients x d S hS hn D7 i)) _ z w) = _
  rw [localDerivative_conjugate _ _ _ z w hs]
  have he : e i ∘ selectedRetainedSection x d S hS hAb anchor hn D7 i p bp T =
      localLift S.bundle (S.atlas.charts p) T ∘ Q := by
    funext y
    exact (e i).apply_symm_apply _
  rw [he]
  have hc : selectedModelCoefficients x d S hS hn D7 i = retained809Coefficients x d S hS p bp := by
    simp only [selectedModelCoefficients, hi, modelCoefficients]
  rw [hc]
  exact localDerivative_pullback _ Q _ z w hl

/-- Material L01 coefficient expression for the constructed GG30 output.
The original chart, trivialization, coefficient basis and both actual gauge
slots remain unchanged. -/
theorem selectedRetainedCoefficientSlot
    (M : GG28Construction.ModelBundle x d S anchor hn D7)
    (D30 : GG30Data x d n S hS hAb anchor hn D7 M)
    (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (a : Complement S.completion) (T : ASDAdjoint.Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (z w : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Q := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
    ∀ (hz : Q z ∈ OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
      (ha : coverPoint n (S.atlas.charts p).chart ⟨Q z,hz⟩ ∈ (extChartAt (𝓡 4) a).source)
      (hb : coverPoint n (S.atlas.charts p).chart ⟨Q z,hz⟩ ∈
        (trivializationAt AdjointModel (Fiber S.bundle) a).baseSet) (out : Fin coefficientDimension),
    coefficientBasis.repr
      ((trivializationAt AdjointModel (Fiber S.bundle) a).continuousLinearEquivAt ℝ
        (coverPoint n (S.atlas.charts p).chart ⟨Q z,hz⟩) hb
        (((S.atlas.charts p).fiberIsometry ⟨Q z,hz⟩).symm
          (e i (localDerivative (D30.coefficients i)
            (selectedRetainedSection x d S hS hAb anchor hn D7 i p bp T) z w)))) out =
      ∑ j : Fin 4, (fderiv ℝ (coverCoordinates S.bundle (S.atlas.charts p) a) (Q z) (Q w)) j *
        ordinaryCoefficientSlot x d S a T (coverCoordinates S.bundle (S.atlas.charts p) a (Q z)) j out := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro Q hz ha hb out
  rw [selectedRetainedDerivative x d S hS hAb anchor hn D7 M D30 i p bp hi T hT z w hz]
  exact retainedCoefficientSlot_actual x d S hS p a T hT ⟨Q z,hz⟩ ha hb (Q w) out

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026L01

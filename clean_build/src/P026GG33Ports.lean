import P026GG33Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped Topology ContDiff Matrix BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG13Physical GG28Construction GG29Construction
open P026Connection P026Curvature P026ArrowCurvature P026Hodge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (ν : Measure ClosedBall4) (β : ℝ)
  (μ : Measure (ActualTwoCapAttachment x d S.completion))
  (D11 : GG11Data x d n S hn gcap ν β μ D7 D8)
  (M : GG28Construction.ModelBundle x d S anchor hn D7)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7
local notation "B" => M.native hS hAb


open KnotHolonomy.ContractRevision20261109
open SourceCliffordTrace SourceIdentityHeatCurvature SourceActualDeckCharacter SourceActualDeckCurvature
open Geometry.GG33Coordinates P026AxisCurvature

namespace GG33Data
variable {x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M}
  {D32 : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M}
  (D33 : GG33Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M D32)
include D33

/-- PH03 receives the actual TT value of the same constructed curvature. -/
theorem actual_PH03_TT (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (k : ℤ) (z : E4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z false)
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex A) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k) (-modelMatrix A 0 0) :=
  D33.axisCharacter i p a hi false k z hz haxis

/-- The oriented NN pair uses the same positive2ell and inherited minus. -/
theorem actual_PH03_NN (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (k : ℤ) (z : E4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z true)
    Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex A) =
      virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k) (-modelMatrix A 0 0) :=
  D33.axisCharacter i p a hi true k z hz haxis

theorem actual_TT_similarity (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z false)
    complexRootFrame * adjointComplex A * complexRootInverse = rootScaledCurvature (-modelMatrix A 0 0) :=
  D33.rootSimilarity i p a hi false z hz haxis

theorem actual_NN_similarity (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z true)
    complexRootFrame * adjointComplex A * complexRootInverse = rootScaledCurvature (-modelMatrix A 0 0) :=
  D33.rootSimilarity i p a hi true z hz haxis

end GG33Data
#print axioms GG33Data.actual_PH03_TT
#print axioms GG33Data.actual_PH03_NN
#print axioms GG33Data.actual_TT_similarity
#print axioms GG33Data.actual_NN_similarity
end KnotHolonomy.ContractRevision20261117.SourceForward0306

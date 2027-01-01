import P026GG32Whole
import P026SelectedAxisCurvature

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

namespace GG32Data
variable {x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M}
variable (D32 : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M)

/-- The literal actual tangent/tangent or oriented normal/normal value.
The original normalization differential is applied independently to both slots. -/
def axisPair (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) (normal : Bool) : F i :=
  D32.curvature i z
    ![retained950NativeGauge (retained984Weight x d n S p a.val)
        (coordinateBasis (if normal then 2 else 0)),
      retained950NativeGauge (retained984Weight x d n S p a.val)
        (coordinateBasis (if normal then 3 else 1))]

/-- Six actual original-coordinate values of the same alternating tensor. -/
def retainedSix (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) (j : Fin 6) : F i :=
  D32.curvature i z
    ![retained950NativeGauge (retained984Weight x d n S p a.val) (coordinateBasis (pairFirst j)),
      retained950NativeGauge (retained984Weight x d n S p a.val) (coordinateBasis (pairSecond j))]

theorem axisPair_eq_six (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4) (normal : Bool) :
    D32.axisPair i p a z normal = D32.retainedSix i p a z (if normal then 3 else 0) := by
  cases normal <;> rfl

/-- Fixedness is derived for the actual GG32 value. The inherited full
reference-curvature equivariance proves the same two-slot identity under
its exact retained readback; no arbitrary fixed coefficient is supplied. -/
theorem axisPair_fixed (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (normal : Bool) (k : ℤ) (z : E4) (hz : z ∈ D7.native.domain i)
    (haxis : normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0) :
    (S.atlas.charts p).isotropy k
      (selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal)) =
    selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal) := by
  cases normal
  · unfold axisPair
    rw [D32.prescribed]
    exact selectedTT_fixed x d S hS hAb anchor hn D7 i p a hi k z hz haxis
  · unfold axisPair
    rw [D32.prescribed]
    exact selectedNN_fixed x d S hS hAb anchor hn D7 i p a hi k z hz haxis
end GG32Data

/-- Only storage for proved assertions about one concrete input curvature. -/
structure OriginalAxisCurvatureOutputShape (Pfixed Psimilarity Pcharacter Pcap : Prop) where
  axisFixed : Pfixed
  rootSimilarity : Psimilarity
  axisCharacter : Pcharacter
  capFixed : Pcap

/-- Full actual GG33. Its only curvature input is the completed original
GG32 Data, including the same true slots, fibre, metric and measure. -/
abbrev GG33Data (D32 : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M) :=
  OriginalAxisCurvatureOutputShape
    (∀ (i : D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)) →
      ∀ (normal : Bool) (k : ℤ) (z : E4), z ∈ D7.native.domain i →
      normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0 →
      (S.atlas.charts p).isotropy k
        (selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal)) =
      selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal))
    (∀ (i : D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)) →
      ∀ (normal : Bool) (z : E4), z ∈ D7.native.domain i →
      normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0 →
      let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal)
      complexRootFrame * adjointComplex A * complexRootInverse = rootScaledCurvature (-modelMatrix A 0 0))
    (∀ (i : D7.native.Chart) (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)) →
      ∀ (normal : Bool) (k : ℤ) (z : E4), z ∈ D7.native.domain i →
      normalProjection ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = 0 →
      let A := selectedCoordinates x d n S hS hAb anchor hn D7 i (D32.axisPair i p a z normal)
      Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) k * adjointComplex A) =
        virtualCurvatureCharacter (2 * (S.atlas.charts p).ell) (angle n k) (-modelMatrix A 0 0))
    (∀ i, isCapIndex x d S (D7.charts.finite.index i) →
      ∀ (k : ZMod (D7.native.order i)) (z : E4) (v : Fin 2 → E4),
        (B).deck i k (D32.curvature i z v) = D32.curvature i z v)

namespace GG33Data
variable (D32 : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M)

/-- The original DeckCurvature heads receive actual same-R fixedness,
with their original minus sign and positive 2ell character unchanged. -/
def ofGG32 : GG33Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M D32 where
  axisFixed := D32.axisPair_fixed
  rootSimilarity := by
    intro i p a hi normal z hz haxis
    exact actual_axis_curvature_similarity S.bundle (S.atlas.charts p)
      x.omega.property.1 x.omega.property.2 _
      (D32.axisPair_fixed i p a hi normal 1 z hz haxis)
  axisCharacter := by
    intro i p a hi normal k z hz haxis
    exact actual_axis_curvature_character S.bundle (S.atlas.charts p)
      x.omega.property.1 x.omega.property.2 k _
      (D32.axisPair_fixed i p a hi normal 1 z hz haxis)
  capFixed := by
    intro i hi k z v
    rw [D32.capZero i hi z]
    simp

end GG33Data
#print axioms GG32Data.axisPair_fixed
#print axioms GG33Data.ofGG32
end KnotHolonomy.ContractRevision20261117.SourceForward0306

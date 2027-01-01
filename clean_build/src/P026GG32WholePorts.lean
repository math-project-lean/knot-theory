import P026GG32Whole
import P026GG31Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000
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


namespace GG32Data
variable {x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M}
variable (D : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M)


/-- The actual six evaluations, in native order (01,02,03,23,31,12). -/
def six (i : D7.native.Chart) (z : E4) : Fin 6 → F i :=
  actualTwoFormFrameCoefficient (D.curvature i z) (EuclideanSpace.basisFun (Fin 4) ℝ)


theorem six_actual (i : D7.native.Chart) (z : E4) (j : Fin 6) :
    D.six i z j = D.curvature i z
      ![EuclideanSpace.basisFun (Fin 4) ℝ (pairFirst j),
        EuclideanSpace.basisFun (Fin 4) ℝ (pairSecond j)] := rfl


theorem six_prescribed (i : D7.native.Chart) (z : E4) :
    D.six i z = selectedSix x d S hS hAb anchor hn D7 i z := by
  unfold six
  rw [D.prescribed]
  rfl


/-- Literal dC+C∧C, acting by the actual original fibre bracket. -/
theorem dA_wedge_A (i : D7.native.Chart) (z : E4)
    (hz : z ∈ D7.native.domain i) (v w : E4) (b : F i) :
    (B).bracket i (D.curvature i z ![v,w]) b =
      fderiv ℝ (C i) z v w b - fderiv ℝ (C i) z w v b +
        (C i z v (C i z w b) - C i z w (C i z v b)) := by
  rw [← D.cartan i z hz v w b]
  rfl


/-- The GG31 rank-zero operator is literally the derivative in D.commutator. -/
theorem GG31_rankZero (D31 : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
    (i : D7.native.Chart) (s : E4 → F i) (z v : E4)
    (hs : DifferentiableAt ℝ s z) :
    D31.ordered i
      (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) z ![v] =
      localDerivative (C i) s z v :=
  D31.ordered_rankZero i s z v hs


/-- Retained readback uses the inverse TRUE normalization differential in
both tangent slots, and the same original reference curvature. -/
theorem retained_true_slots (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : E4) (hz : z ∈ D7.native.domain i) (v w : E4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i (D.curvature i z ![v,w]) =
      retainedCurvature x d S hS p
        ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z)
        ![(retained950NativeGauge (retained984Weight x d n S p a.val)).symm v,
          (retained950NativeGauge (retained984Weight x d n S p a.val)).symm w] := by
  rw [D.retained i p a hi]
  apply retained809Curvature_readback x d S hS hn D7.charts.beta p a z _ v w
  change z ∈ (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain at hz
  simpa only [hi, normalized809Family] using hz


/-- The six-vector is sent through the exact inverse Gram matrix of D8. -/
def hodgeSix (i : D7.native.Chart) (z : E4) : Fin 6 → F i :=
  tensorHodgeCoefficients (selectedBasis x d n S hn D7) (D8.metric.tensor i z) (D.curvature i z)


theorem hodgeSix_actual (i : D7.native.Chart) (z : E4) :
    D.hodgeSix i z = inverseGramHodge
      (metricGram (selectedBasis x d n S hn D7) (D8.metric.tensor i z)) (D.six i z) := rfl


/-- Direct actual GG34 call on this Data's curvature, using its proved
GG29 overlap and the original GG08 metric/orientation. -/
theorem actual_GG34_arrow (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.derivative a z))
      (D.hodgeSix (D7.native.targetChart a) (D7.native.arrow a z)) =
      fun j => (B).transition a z (D.hodgeSix (D7.native.sourceChart a) z j) := by
  unfold hodgeSix
  rw [D.overlap a z hz]
  exact P026Hodge.actual_GG34_arrow x d n S hn gcap D7 D8 F B
    (alternatingData D7.native F B 2) a z hz (D.curvature (D7.native.sourceChart a) z)


theorem actual_GG34_deck (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i) :
    actualTwoFormCoefficientPullback
      (baseMatrix (selectedBasis x d n S hn D7) (D7.native.deckDerivative i k z))
      (D.hodgeSix i (D7.native.deck i k z)) =
      fun j => (B).deck i k (D.hodgeSix i z j) := by
  unfold hodgeSix
  rw [D.deckTransport i k z hz]
  exact P026Hodge.actual_GG34_deck x d n S hn gcap D7 D8 F B
    (alternatingData D7.native F B 2) i k z hz (D.curvature i z)


/-- Signed adopted056 coordinates of the actual two-slot value. -/
def signed056 (i : D7.native.Chart) (z v w : E4) : HilbertSU2 :=
  colourFlip (nativeHilbertEquiv (selectedCoordinates x d n S hS hAb anchor hn D7 i
    (D.curvature i z ![v,w])))


theorem actual_GG38_matrix (i : D7.native.Chart) (z v w : E4) :
    toMatrixLower (D.signed056 i z v w) =
      modelMatrix (selectedCoordinates x d n S hS hAb anchor hn D7 i (D.curvature i z ![v,w])) :=
  (same_physical_matrix_after_coordinate_change _).trans (toMatrix_nativeHilbertEquiv _)

theorem actual_GG38_lower_root (i : D7.native.Chart) (z v w : E4) :
    (D.signed056 i z v w).snd =
      modelMatrix (selectedCoordinates x d n S hS hAb anchor hn D7 i
        (D.curvature i z ![v,w])) 1 0 := by
  unfold signed056
  rw [D.prescribed]
  exact GG38_selected_lower_entry x d S hS hAb anchor hn D7 i z v w

theorem actual_GG38_original_fibre (i : D7.native.Chart) (z v w : E4) :
    (selectedCoordinates x d n S hS hAb anchor hn D7 i).symm
      (nativeHilbertEquiv.symm (colourFlip (D.signed056 i z v w))) =
        D.curvature i z ![v,w] := by
  unfold signed056
  rw [D.prescribed]
  exact GG38_selected_original_fibre x d S hS hAb anchor hn D7 i z v w

end GG32Data
#print axioms GG32Data.dA_wedge_A
#print axioms GG32Data.GG31_rankZero
#print axioms GG32Data.retained_true_slots
#print axioms GG32Data.actual_GG34_arrow
#print axioms GG32Data.actual_GG34_deck
#print axioms GG32Data.actual_GG38_matrix
#print axioms GG32Data.actual_GG38_lower_root
#print axioms GG32Data.actual_GG38_original_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P026GG28GG30Data
import P026SelectedCurvatureMetricPort
import P026SelectedSignedCurvature
import P026SelectedRankZero

/-! Whole original GG32. The constructor consumes the actual GG30 output;
it constructs one alternating curvature from that fixed original connection.
Its six components, Hodge receiver, and signed056 receiver are evaluations
of this same tensor, with the unchanged GG08 metric and GG11 measure. -/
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
universe u v

/-- Abstract storage for the material curvature and its proved laws. All
specialized values and predicates below are fixed by the original inputs. -/
structure NativeCurvatureOutputShape {X : Type u} [TopologicalSpace X]
    (A : NativeAtlasData X)
    (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    (B : NativeAdjointData A F) (C : ∀ i, A.Model → A.Model →L[ℝ] F i →L[ℝ] F i)
    (fixed : ∀ i, A.Model → NativeAlternating A.dimension 2 (F i))
    (Pcap Pretained Pordinary : (∀ i, A.Model → NativeAlternating A.dimension 2 (F i)) → Prop)
    (Pmetric Pmeasure Pintegration Plintegral : Prop) where
  curvature : ∀ i, A.Model → NativeAlternating A.dimension 2 (F i)
  prescribed : curvature = fixed
  smooth : ∀ i, ContDiffOn ℝ ∞ (curvature i) (A.domain i)
  cartan : ∀ i z, z ∈ A.domain i → ∀ v w b,
    operatorCurvature (C i) z v w b = B.bracket i (curvature i z ![v,w]) b
  commutator : ∀ i (s : A.Model → F i), ContDiffOn ℝ ∞ s (A.domain i) →
    ∀ z, z ∈ A.domain i → ∀ v w,
      P026ArrowCurvature.direction (C i) (fun y => P026ArrowCurvature.direction (C i) s y w) z v -
        P026ArrowCurvature.direction (C i) (fun y => P026ArrowCurvature.direction (C i) s y v) z w =
      B.bracket i (curvature i z ![v,w]) (s z)
  arrow : ∀ (a : A.Arrow) z, z ∈ A.arrowDomain a → ∀ v w,
    curvature (A.targetChart a) (A.arrow a z)
      ![fderiv ℝ (A.arrow a) z v, fderiv ℝ (A.arrow a) z w] =
    B.transition a z (curvature (A.sourceChart a) z ![v,w])
  overlap : ∀ (a : A.Arrow) z, z ∈ A.arrowDomain a →
    curvature (A.targetChart a) (A.arrow a z) =
      (alternatingData A F B 2).overlap a z (curvature (A.sourceChart a) z)
  deck : ∀ i (k : ZMod (A.order i)) z, z ∈ A.domain i → ∀ v : Fin 2 → A.Model,
    curvature i (A.deck i k z) (fun j => A.deckDerivative i k z (v j)) =
      B.deck i k (curvature i z v)
  deckTransport : ∀ i (k : ZMod (A.order i)) z, z ∈ A.domain i →
    curvature i (A.deck i k z) = (alternatingData A F B 2).deck i k z (curvature i z)
  capZero : Pcap curvature
  retained : Pretained curvature
  ordinary : Pordinary curvature
  metricReadback : Pmetric
  measureReadback : Pmeasure
  measureIntegration : Pintegration
  measureLIntegral : Plintegral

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

/-- Material original curvature output on all of the fixed finite atlas.
No curvature, covariance, or isotropy-fixedness premise is accepted. -/
abbrev GG32Data :=
  NativeCurvatureOutputShape D7.native F B C
    (selectedCurvature x d S hS hAb anchor hn D7)
    (fun R => ∀ i, isCapIndex x d S (D7.charts.finite.index i) → ∀ z, R i z = 0)
    (fun R => ∀ i (p : Completion.Surface d.disk) (a : retained949Domain x d n S p),
      D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)) → ∀ z v,
        selectedCoordinates x d n S hS hAb anchor hn D7 i (R i z v) =
          retained809Curvature x d S hS p a z v)
    (fun R => ∀ i (q : capAttachmentOriginalPiece x d S.completion)
      (a : (retained949RegularChart x d n S q).domain),
      D7.charts.finite.index i = .inr (.inr (.inr ⟨q,a⟩)) → ∀ z v,
        selectedCoordinates x d n S hS hAb anchor hn D7 i (R i z v) =
          P026OrdinaryCurvature.actualCurvature x d S D7.charts.beta q a z v)
    (D8.metric.tensor = GG08Reentry1034.selected1034Tensor x d n S hn gcap D7)
    (GG11Fields.fullChartReadback x d n S hn gcap D7 D8 μ)
    (GG11Fields.integrationReadback x d n S hn gcap D7 D8 μ D11.native.cell)
    (GG11Fields.lintegralReadback x d n S hn gcap D7 D8 μ D11.native.cell)

namespace GG32Data

variable (hC : NativeModelBundle.CoefficientLaw D7.native D7.laws
  (fun i k => originalChartNativeDeck x d n S anchor hn D7.charts.beta
    (D7.charts.finite.index i) k) M (selectedModelCoefficients x d S hS hn D7))

include hC in
theorem coefficientArrowLaw : SelectedCoefficientArrowLaw x d S hS hAb anchor hn D7 B := by
  intro a z hz v T
  have h := selected_native_coefficient_change x d S hS hAb anchor hn D7 M hC a z hz v T
  have hd : D7.native.derivative a z v = fderiv ℝ (D7.native.arrow a) z v :=
    congrArg (fun L : E4 →L[ℝ] E4 => L v)
      (arrowDerivative_eq_fderiv D7.native a z hz)
  rw [hd] at h
  exact h

/-- Internal assembly; its one law is supplied by the completed original
GG30 construction in ofGG30/ofOriginal below. -/
def ofModelLaw : GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M where
  curvature := selectedCurvature x d S hS hAb anchor hn D7
  prescribed := rfl
  smooth := selectedCurvature_smooth x d S hS hAb anchor hn D7
  cartan := by
    intro i z hz v w b
    rw [M.native_bracket hS hAb]
    exact selectedCurvature_operator_adjoint x d S hS hAb anchor hn D7 i z hz v w b
  commutator := by
    intro i s hs z hz v w
    rw [M.native_bracket hS hAb]
    exact selectedCurvature_commutator x d S hS hAb anchor hn D7 i s hs z hz v w
  arrow := selectedCurvature_arrow_fderiv x d S hS hAb anchor hn D7 B
    (M.native_bracket hS hAb) (coefficientArrowLaw x d S hS hAb anchor hn D7 M hC)
  overlap := selectedCurvature_arrow_transport x d S hS hAb anchor hn D7 B
    (M.native_bracket hS hAb) (coefficientArrowLaw x d S hS hAb anchor hn D7 M hC)
  deck := selectedCurvature_deck x d S hS hAb anchor hn D7 B
    (M.native_bracket hS hAb) (coefficientArrowLaw x d S hS hAb anchor hn D7 M hC) (M.laws hS hAb)
  deckTransport := selectedCurvature_deck_transport x d S hS hAb anchor hn D7 B
    (M.native_bracket hS hAb) (coefficientArrowLaw x d S hS hAb anchor hn D7 M hC) (M.laws hS hAb)
  capZero := selectedCurvature_cap_zero x d S hS hAb anchor hn D7
  retained := selectedCurvature_retained_read x d S hS hAb anchor hn D7
  ordinary := selectedCurvature_ordinary_read x d S hS hAb anchor hn D7
  metricReadback := D8.actualTensor
  measureReadback := D11.native.fullChartReadback
  measureIntegration := D11.native.integrationReadback
  measureLIntegral := D11.native.lintegralReadback

omit hC in
def ofGG30 (D30 : GG30Data x d n S hS hAb anchor hn D7 M) :
    GG32Data x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M :=
  ofModelLaw x d S hS hAb anchor hn gcap D7 D8 ν β μ D11 M D30.modelLaw

end GG32Data

#print axioms GG32Data.ofModelLaw
#print axioms GG32Data.ofGG30
end KnotHolonomy.ContractRevision20261117.SourceForward0306

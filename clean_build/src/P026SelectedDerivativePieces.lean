import P026SelectedDerivative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7


open Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001

theorem outgoing_coefficient_zero (i : D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : D7.charts.finite.index i = .inl q) : C i = 0 := by
  have hc : selectedModelCoefficients x d S hS hn D7 i = 0 := by
    simp only [selectedModelCoefficients, hi, modelCoefficients]
  ext z w v
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  rw [selectedCoefficients_read, hc]
  simp

theorem incoming_coefficient_zero (i : D7.native.Chart) (q : incomingCapBall)
    (hi : D7.charts.finite.index i = .inr (.inl q)) : C i = 0 := by
  have hc : selectedModelCoefficients x d S hS hn D7 i = 0 := by
    simp only [selectedModelCoefficients, hi, modelCoefficients]
  ext z w v
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  rw [selectedCoefficients_read, hc]
  simp

/-- Literal exterior d in every degree on an actual selected outgoing cap. -/
theorem outgoing_exterior_literal_d {r : ℕ} (i : D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : D7.charts.finite.index i = .inl q)
    (s : E4 → NativeAlternating 4 r (F i)) :
    exterior x d S hS hAb anchor hn D7 i s = extDeriv s :=
  P026NativeExteriorOperator.operator_cap_literal_d D7.native F C i
    (outgoing_coefficient_zero x d S hS hAb anchor hn D7 i q hi) s

/-- Literal exterior d in every degree on an actual selected incoming cap. -/
theorem incoming_exterior_literal_d {r : ℕ} (i : D7.native.Chart)
    (q : incomingCapBall) (hi : D7.charts.finite.index i = .inr (.inl q))
    (s : E4 → NativeAlternating 4 r (F i)) :
    exterior x d S hS hAb anchor hn D7 i s = extDeriv s :=
  P026NativeExteriorOperator.operator_cap_literal_d D7.native F C i
    (incoming_coefficient_zero x d S hS hAb anchor hn D7 i q hi) s

theorem outgoing_rank_zero_literal_d (i : D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : D7.charts.finite.index i = .inl q)
    (s : E4 → NativeOrdered 4 0 (F i)) (z : E4) (b : Fin 1 → E4) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) := by
  rw [ordered_all_slots, outgoing_coefficient_zero x d S hS hAb anchor hn D7 i q hi]
  simp

theorem incoming_rank_zero_literal_d (i : D7.native.Chart)
    (q : incomingCapBall) (hi : D7.charts.finite.index i = .inr (.inl q))
    (s : E4 → NativeOrdered 4 0 (F i)) (z : E4) (b : Fin 1 → E4) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) := by
  rw [ordered_all_slots, incoming_coefficient_zero x d S hS hAb anchor hn D7 i q hi]
  simp

/-- Skewness is inherited from each fixed original coefficient piece. -/
theorem coefficient_skew (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i)
    (w : E4) (a b : F i) : inner ℝ (C i z w a) b + inner ℝ a (C i z w b) = 0 := by
  let e := selectedCoordinates x d n S hS hAb anchor hn D7 i
  have h := modelCoefficients_skew x d S hS hn D7.charts.beta (D7.charts.finite.index i)
    z hz w (e a) (e b)
  change inner ℝ (selectedModelCoefficients x d S hS hn D7 i z w (e a)) (e b) +
    inner ℝ (e a) (selectedModelCoefficients x d S hS hn D7 i z w (e b)) = 0 at h
  rw [← selectedCoefficients_read x d S hS hAb anchor hn D7 i z w a,
    ← selectedCoefficients_read x d S hS hAb anchor hn D7 i z w b] at h
  simpa only [← e.inner_map_map] using h

theorem coefficient_lie (i : D7.native.Chart) (z : E4) (hz : z ∈ D7.native.domain i)
    (w : E4) (a b : F i) :
    C i z w (selectedBracket x d n S hS hAb anchor hn D7 i a b) =
      selectedBracket x d n S hS hAb anchor hn D7 i (C i z w a) b +
        selectedBracket x d n S hS hAb anchor hn D7 i a (C i z w b) := by
  apply (selectedCoordinates x d n S hS hAb anchor hn D7 i).injective
  simp only [selectedCoefficients_read, selected_bracket_read, map_add]
  exact modelCoefficients_derivation x d S hS hn D7.charts.beta (D7.charts.finite.index i)
    z hz w _ _

/-- The actual original-fibre d+A is metric compatible on every fixed chart. -/
theorem section_metric (i : D7.native.Chart) (s t : E4 → F i) (z w : E4)
    (hz : z ∈ D7.native.domain i) (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun y => inner ℝ (s y) (t y)) z w =
      inner ℝ (localDerivative (C i) s z w) (t z) +
        inner ℝ (s z) (localDerivative (C i) t z w) :=
  localDerivative_metric (C i) s t z w hs ht
    (coefficient_skew x d S hS hAb anchor hn D7 i z hz w)

/-- The actual original bracket is parallel for the selected connection. -/
theorem section_lie (i : D7.native.Chart) (s t : E4 → F i) (z w : E4)
    (hz : z ∈ D7.native.domain i) (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    localDerivative (C i) (fun y => selectedBracket x d n S hS hAb anchor hn D7 i (s y) (t y)) z w =
      selectedBracket x d n S hS hAb anchor hn D7 i (localDerivative (C i) s z w) (t z) +
        selectedBracket x d n S hS hAb anchor hn D7 i (s z) (localDerivative (C i) t z w) :=
  localDerivative_bilinear (C i) (selectedBracket x d n S hS hAb anchor hn D7 i) s t z w hs ht
    (coefficient_lie x d S hS hAb anchor hn D7 i z hz w)

#print axioms outgoing_exterior_literal_d
#print axioms incoming_exterior_literal_d
#print axioms outgoing_rank_zero_literal_d
#print axioms section_metric
#print axioms section_lie
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative

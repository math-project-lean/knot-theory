import P026GG28GG30Data
import P026SelectedDerivativePieces
import P026SelectedHodge
import P026SelectedRankZero

/-! The whole original GG31 output. Its actual constructor obtains the full
GG28 model and GG30 law from original inputs, and supplies every ordered and
alternating degree on the unchanged atlas and metric. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u v
structure NativeCovariantOutputShape {X : Type u} [TopologicalSpace X]
    (A : NativeAtlasData X) (g : NativeMetricData A)
    (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    (B : NativeAdjointData A F) (C : ∀ i, A.Model → A.Model →L[ℝ] F i →L[ℝ] F i) where
  ordered : ∀ {r : ℕ} (i : A.Chart),
    (A.Model → NativeOrdered A.dimension r (F i)) → A.Model → NativeOrdered A.dimension (r+1) (F i)
  exterior : ∀ {r : ℕ} (i : A.Chart),
    (A.Model → NativeAlternating A.dimension r (F i)) → A.Model → NativeAlternating A.dimension (r+1) (F i)
  ordered_prescribed : ∀ {r : ℕ} (i : A.Chart) (s : A.Model → NativeOrdered A.dimension r (F i)),
    ordered i s = P026NativeTensorOperator.operator A g F C i s
  exterior_prescribed : ∀ {r : ℕ} (i : A.Chart) (s : A.Model → NativeAlternating A.dimension r (F i)),
    exterior i s = P026NativeExteriorOperator.operator A F C i s
  ordered_smooth : ∀ {r : ℕ} (i : A.Chart) (s : A.Model → NativeOrdered A.dimension r (F i)),
    ContDiffOn ℝ ∞ s (A.domain i) → ContDiffOn ℝ ∞ (ordered i s) (A.domain i)
  exterior_smooth : ∀ {r : ℕ} (i : A.Chart) (s : A.Model → NativeAlternating A.dimension r (F i)),
    ContDiffOn ℝ ∞ s (A.domain i) → ContDiffOn ℝ ∞ (exterior i s) (A.domain i)
  ordered_arrow : ∀ {r : ℕ} (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    ∀ (s : A.Model → NativeOrdered A.dimension r (F (A.sourceChart a)))
      (t : A.Model → NativeOrdered A.dimension r (F (A.targetChart a))),
    ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)) → ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)) →
    (∀ y ∈ A.arrowDomain a, t (A.arrow a y) = (GG29Construction.orderedData A F B r).overlap a y (s y)) →
    ordered (A.targetChart a) t (A.arrow a z) =
      (GG29Construction.orderedData A F B (r+1)).overlap a z (ordered (A.sourceChart a) s z)
  ordered_deck : ∀ {r : ℕ} (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
    ∀ (s : A.Model → NativeOrdered A.dimension r (F i)), ContDiffOn ℝ ∞ s (A.domain i) →
    (∀ y ∈ A.domain i, s (A.deck i k y) = (GG29Construction.orderedData A F B r).deck i k y (s y)) →
    ordered i s (A.deck i k z) = (GG29Construction.orderedData A F B (r+1)).deck i k z (ordered i s z)
  exterior_arrow : ∀ {r : ℕ} (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    ∀ (s : A.Model → NativeAlternating A.dimension r (F (A.sourceChart a)))
      (t : A.Model → NativeAlternating A.dimension r (F (A.targetChart a))),
    ContDiffOn ℝ ∞ s (A.domain (A.sourceChart a)) → ContDiffOn ℝ ∞ t (A.domain (A.targetChart a)) →
    (∀ y ∈ A.arrowDomain a, t (A.arrow a y) = (GG29Construction.alternatingData A F B r).overlap a y (s y)) →
    exterior (A.targetChart a) t (A.arrow a z) =
      (GG29Construction.alternatingData A F B (r+1)).overlap a z (exterior (A.sourceChart a) s z)
  exterior_deck : ∀ {r : ℕ} (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
    ∀ (s : A.Model → NativeAlternating A.dimension r (F i)), ContDiffOn ℝ ∞ s (A.domain i) →
    (∀ y ∈ A.domain i, s (A.deck i k y) = (GG29Construction.alternatingData A F B r).deck i k y (s y)) →
    exterior i s (A.deck i k z) = (GG29Construction.alternatingData A F B (r+1)).deck i k z (exterior i s z)
  metric_law : ∀ (i : A.Chart) (z : A.Model), z ∈ A.domain i → ∀ (w : A.Model) (a b : F i),
    inner ℝ (C i z w a) b + inner ℝ a (C i z w b) = 0
  lie_law : ∀ (i : A.Chart) (z : A.Model), z ∈ A.domain i → ∀ (w : A.Model) (a b : F i),
    C i z w (B.bracket i a b) = B.bracket i (C i z w a) b + B.bracket i a (C i z w b)

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection ASDNormalConventions
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Whole GG31 on the literal original fixed atlas, selected fibres and D8.
The prescribed equations prevent replacing its operators by unrelated data. -/
abbrev GG31Data (M : ModelBundle x d S anchor hn D7) :=
  NativeCovariantOutputShape D7.native D8.metric
    (selectedFibre x d n S hS hAb anchor hn D7) (M.native hS hAb)
    (selectedCoefficients x d S hS hAb anchor hn D7)

namespace GG31Data
section Constructor
variable {x d n S hn} [NeZero n]
  (D5 : GG05Data x d n S hn gcap D7.charts.beta)
  (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

/-- No new coefficient, extension or covariance hypothesis is an input:
the full original GG28/GG30 construction supplies it internally. -/
def ofOriginal : GG31Data x d n S hS hAb anchor hn gcap D7 D8
    (P026ActualBundle.model D7 gcap D5 hS hAb pos anchor hR D20) := by
  let M := P026ActualBundle.model D7 gcap D5 hS hAb pos anchor hR D20
  have hC := P026ActualBundle.modelLaw D7 gcap D5 hS hAb pos anchor hR D20
  refine {
    ordered := fun {r} => P026SelectedDerivative.ordered x d S hS hAb anchor hn gcap D7 D8
    exterior := fun {r} => P026SelectedDerivative.exterior x d S hS hAb anchor hn D7
    ordered_prescribed := fun _ _ => rfl
    exterior_prescribed := fun _ _ => rfl
    ordered_smooth := fun i s hs => P026SelectedDerivative.ordered_smooth x d S hS hAb anchor hn gcap D7 D8 i s hs
    exterior_smooth := fun i s hs => P026SelectedDerivative.exterior_smooth x d S hS hAb anchor hn D7 i s hs
    ordered_arrow := ?_
    ordered_deck := ?_
    exterior_arrow := ?_
    exterior_deck := ?_
    metric_law := P026SelectedDerivative.coefficient_skew x d S hS hAb anchor hn D7
    lie_law := P026SelectedDerivative.coefficient_lie x d S hS hAb anchor hn D7 }
  · intro r a z hz s t hs ht hr
    exact P026SelectedDerivative.ordered_arrow x d S hS hAb anchor hn gcap D7 D8 M hC a z hz s t hs ht hr
  · intro r i k z hz s hs hr
    exact P026SelectedDerivative.ordered_deck x d S hS hAb anchor hn gcap D7 D8 M hC i k z hz s hs hr
  · intro r a z hz s t hs ht hr
    exact P026SelectedDerivative.exterior_arrow x d S hS hAb anchor hn D7 M hC a z hz s t hs ht hr
  · intro r i k z hz s hs hr
    exact P026SelectedDerivative.exterior_deck x d S hS hAb anchor hn D7 M hC i k z hz s hs hr
end Constructor

variable {x d n S hS hAb anchor hn gcap D7 D8}
  {M : ModelBundle x d S anchor hn D7}
  (D : GG31Data x d n S hS hAb anchor hn gcap D7 D8 M)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7

theorem ordered_all_slots {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeOrdered 4 r (F i)) (z : E4) (b : Fin (r+1) → E4) :
    D.ordered i s z b = fderiv ℝ s z (b 0) (Fin.tail b) +
      selectedCoefficients x d S hS hAb anchor hn D7 i z (b 0) (s z (Fin.tail b)) -
        ∑ j, s z (Function.update (Fin.tail b) j
          (P026LC.nativeLC D7.native D8.metric i z (b 0) (b j.succ))) := by
  rw [D.ordered_prescribed]
  exact P026SelectedDerivative.ordered_all_slots x d S hS hAb anchor hn gcap D7 D8 i s z b

theorem outgoing_literal_exterior_d {r : ℕ} (i : D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : D7.charts.finite.index i = .inl q)
    (s : E4 → NativeAlternating 4 r (F i)) : D.exterior i s = extDeriv s := by
  rw [D.exterior_prescribed]
  exact P026SelectedDerivative.outgoing_exterior_literal_d x d S hS hAb anchor hn D7 i q hi s

theorem incoming_literal_exterior_d {r : ℕ} (i : D7.native.Chart)
    (q : SourceActualIncomingUnknotCollar001.incomingCapBall)
    (hi : D7.charts.finite.index i = .inr (.inl q))
    (s : E4 → NativeAlternating 4 r (F i)) : D.exterior i s = extDeriv s := by
  rw [D.exterior_prescribed]
  exact P026SelectedDerivative.incoming_exterior_literal_d x d S hS hAb anchor hn D7 i q hi s

theorem outgoing_rank_zero_d (i : D7.native.Chart)
    (q : actual962FullPiece x d n) (hi : D7.charts.finite.index i = .inl q)
    (s : E4 → NativeOrdered 4 0 (F i)) (z : E4) (b : Fin 1 → E4) :
    D.ordered i s z b = fderiv ℝ s z (b 0) (Fin.tail b) := by
  rw [D.ordered_prescribed]
  exact P026SelectedDerivative.outgoing_rank_zero_literal_d x d S hS hAb anchor hn gcap D7 D8 i q hi s z b

theorem incoming_rank_zero_d (i : D7.native.Chart)
    (q : SourceActualIncomingUnknotCollar001.incomingCapBall)
    (hi : D7.charts.finite.index i = .inr (.inl q))
    (s : E4 → NativeOrdered 4 0 (F i)) (z : E4) (b : Fin 1 → E4) :
    D.ordered i s z b = fderiv ℝ s z (b 0) (Fin.tail b) := by
  rw [D.ordered_prescribed]
  exact P026SelectedDerivative.incoming_rank_zero_literal_d x d S hS hAb anchor hn gcap D7 D8 i q hi s z b

theorem ordered_rankZero (i : D7.native.Chart) (s : E4 → F i) (z v : E4)
    (hs : DifferentiableAt ℝ s z) :
    D.ordered i (P026SelectedDerivative.rankZero x d S hS hAb anchor hn D7 i s) z ![v] =
      localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s z v := by
  rw [D.ordered_prescribed]
  exact P026SelectedDerivative.ordered_rankZero x d S hS hAb anchor hn gcap D7 D8 i s z v hs

theorem ordered_add {r : ℕ} (i : D7.native.Chart)
    (s t : E4 → NativeOrdered 4 r (F i)) (z : E4)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    D.ordered i (s+t) z = D.ordered i s z + D.ordered i t z := by
  simp only [D.ordered_prescribed]
  exact P026SelectedDerivative.ordered_add x d S hS hAb anchor hn gcap D7 D8 i s t z hs ht

theorem ordered_const_smul {r : ℕ} (i : D7.native.Chart)
    (c : ℝ) (s : E4 → NativeOrdered 4 r (F i)) (z : E4) :
    D.ordered i (c • s) z = c • D.ordered i s z := by
  simp only [D.ordered_prescribed]
  exact P026SelectedDerivative.ordered_const_smul x d S hS hAb anchor hn gcap D7 D8 i c s z

theorem ordered_scalar_leibniz {r : ℕ} (i : D7.native.Chart)
    (φ : E4 → ℝ) (s : E4 → NativeOrdered 4 r (F i)) (z : E4)
    (hφ : DifferentiableAt ℝ φ z) (hs : DifferentiableAt ℝ s z) (b : Fin (r+1) → E4) :
    D.ordered i (fun y => φ y • s y) z b =
      fderiv ℝ φ z (b 0) • s z (Fin.tail b) + φ z • D.ordered i s z b := by
  simp only [D.ordered_prescribed]
  exact P026SelectedDerivative.ordered_scalar_leibniz x d S hS hAb anchor hn gcap D7 D8 i φ s z hφ hs b

include D in
theorem section_metric (i : D7.native.Chart) (s t : E4 → F i) (z w : E4)
    (hz : z ∈ D7.native.domain i) (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun y => inner ℝ (s y) (t y)) z w =
      inner ℝ (localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s z w) (t z) +
        inner ℝ (s z) (localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) t z w) :=
  localDerivative_metric _ s t z w hs ht (D.metric_law i z hz w)

include D in
theorem section_lie (i : D7.native.Chart) (s t : E4 → F i) (z w : E4)
    (hz : z ∈ D7.native.domain i) (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i)
      (fun y => selectedBracket x d n S hS hAb anchor hn D7 i (s y) (t y)) z w =
      selectedBracket x d n S hS hAb anchor hn D7 i
        (localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) s z w) (t z) +
      selectedBracket x d n S hS hAb anchor hn D7 i (s z)
        (localDerivative (selectedCoefficients x d S hS hAb anchor hn D7 i) t z w) :=
  localDerivative_bilinear _ (selectedBracket x d n S hS hAb anchor hn D7 i) s t z w hs ht
    (D.lie_law i z hz w)

end GG31Data

#print axioms GG31Data.ofOriginal
#print axioms GG31Data.ordered_all_slots
#print axioms GG31Data.outgoing_literal_exterior_d
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P026SelectedConnectionAssembly
import P026NativeTensorOperator
import P026NativeExteriorOperator
import P026TensorRules
import P026TensorLaws

/-! The actual fixed-family GG31 operators. Every coefficient is the selected
original reference family; the ordered tangent connection is derived from
literal GG08, and both transports are the established GG29 constructions. -/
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
open Geometry Geometry.GG02 Geometry.GG02.NormalizedFamily809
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

/-- Ordered d+A with the same D8 Levi-Civita correction in every slot. -/
def ordered {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeOrdered 4 r (F i)) : E4 → NativeOrdered 4 (r+1) (F i) :=
  P026NativeTensorOperator.operator D7.native D8.metric F C i s

/-- Genuine exterior d_A on alternating fields in the same original fibres. -/
def exterior {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeAlternating 4 r (F i)) : E4 → NativeAlternating 4 (r+1) (F i) :=
  P026NativeExteriorOperator.operator D7.native F C i s

theorem ordered_smooth {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeOrdered 4 r (F i)) (hs : ContDiffOn ℝ ∞ s (D7.native.domain i)) :
    ContDiffOn ℝ ∞ (ordered x d S hS hAb anchor hn gcap D7 D8 i s) (D7.native.domain i) :=
  P026NativeTensorOperator.operator_smooth D7.native D8.metric F C i
    (selectedCoefficients_smooth x d S hS hAb anchor hn D7 i) s hs

theorem exterior_smooth {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeAlternating 4 r (F i)) (hs : ContDiffOn ℝ ∞ s (D7.native.domain i)) :
    ContDiffOn ℝ ∞ (exterior x d S hS hAb anchor hn D7 i s) (D7.native.domain i) :=
  P026NativeExteriorOperator.operator_smooth D7.native F C i
    (selectedCoefficients_smooth x d S hS hAb anchor hn D7 i) s hs

theorem ordered_all_slots {r : ℕ} (i : D7.native.Chart)
    (s : E4 → NativeOrdered 4 r (F i)) (z : E4) (b : Fin (r+1) → E4) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) + C i z (b 0) (s z (Fin.tail b)) -
        ∑ j, s z (Function.update (Fin.tail b) j
          (P026LC.nativeLC D7.native D8.metric i z (b 0) (b j.succ))) :=
  P026TensorAllSlots.derivative_apply _ _ _ _ _

theorem ordered_add {r : ℕ} (i : D7.native.Chart)
    (s t : E4 → NativeOrdered 4 r (F i)) (z : E4)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i (s+t) z =
      ordered x d S hS hAb anchor hn gcap D7 D8 i s z +
        ordered x d S hS hAb anchor hn gcap D7 D8 i t z :=
  P026TensorAllSlots.derivative_add _ _ _ _ _ hs ht

theorem ordered_const_smul {r : ℕ} (i : D7.native.Chart)
    (c : ℝ) (s : E4 → NativeOrdered 4 r (F i)) (z : E4) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i (c • s) z =
      c • ordered x d S hS hAb anchor hn gcap D7 D8 i s z :=
  P026TensorAllSlots.derivative_const_smul _ _ _ _ _

theorem ordered_scalar_leibniz {r : ℕ} (i : D7.native.Chart)
    (φ : E4 → ℝ) (s : E4 → NativeOrdered 4 r (F i)) (z : E4)
    (hφ : DifferentiableAt ℝ φ z) (hs : DifferentiableAt ℝ s z)
    (b : Fin (r+1) → E4) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i (fun y => φ y • s y) z b =
      fderiv ℝ φ z (b 0) • s z (Fin.tail b) +
        φ z • ordered x d S hS hAb anchor hn gcap D7 D8 i s z b :=
  P026TensorAllSlots.derivative_scalar_leibniz _ _ _ _ _ hφ hs b

variable (M : GG28Construction.ModelBundle x d S anchor hn D7)
local notation "B" => M.native hS hAb

def orderedTransport (r : ℕ) : NativeOrderedTensorData D7.native F B r :=
  GG29Construction.orderedData D7.native F B r

def exteriorTransport (r : ℕ) : NativeAlternatingTensorData D7.native F B r :=
  GG29Construction.alternatingData D7.native F B r

variable (hC : GG28Construction.NativeModelBundle.CoefficientLaw D7.native D7.laws
  (fun i k => originalChartNativeDeck x d n S anchor hn D7.charts.beta
    (D7.charts.finite.index i) k) M (selectedModelCoefficients x d S hS hn D7))

include hC in
theorem ordered_arrow {r : ℕ} (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (s : E4 → NativeOrdered 4 r (F (D7.native.sourceChart a)))
    (t : E4 → NativeOrdered 4 r (F (D7.native.targetChart a)))
    (hs : ContDiffOn ℝ ∞ s (D7.native.domain (D7.native.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (D7.native.domain (D7.native.targetChart a)))
    (hread : ∀ y ∈ D7.native.arrowDomain a, t (D7.native.arrow a y) =
      (orderedTransport x d S hS hAb anchor hn D7 M r).overlap a y (s y)) :
    ordered x d S hS hAb anchor hn gcap D7 D8 (D7.native.targetChart a) t (D7.native.arrow a z) =
      (orderedTransport x d S hS hAb anchor hn D7 M (r+1)).overlap a z
        (ordered x d S hS hAb anchor hn gcap D7 D8 (D7.native.sourceChart a) s z) :=
  P026NativeTensorOperator.operator_preserves_arrow D7.native D8.metric F B C
    (orderedTransport x d S hS hAb anchor hn D7 M r)
    (orderedTransport x d S hS hAb anchor hn D7 M (r+1)) a z hz s t hs ht hread
    (selected_native_coefficient_forward x d S hS hAb anchor hn D7 M hC a z hz)

include hC in
theorem ordered_deck {r : ℕ} (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i)
    (s : E4 → NativeOrdered 4 r (F i)) (hs : ContDiffOn ℝ ∞ s (D7.native.domain i))
    (hread : ∀ y ∈ D7.native.domain i, s (D7.native.deck i k y) =
      (orderedTransport x d S hS hAb anchor hn D7 M r).deck i k y (s y)) :
    ordered x d S hS hAb anchor hn gcap D7 D8 i s (D7.native.deck i k z) =
      (orderedTransport x d S hS hAb anchor hn D7 M (r+1)).deck i k z
        (ordered x d S hS hAb anchor hn gcap D7 D8 i s z) :=
  P026NativeTensorOperator.operator_preserves_deck D7.native D8.metric F B C D7.laws
    (orderedTransport x d S hS hAb anchor hn D7 M r)
    (orderedTransport x d S hS hAb anchor hn D7 M (r+1)) i k z hz s hs hread
    (fun w v => (selected_native_coefficient_deck x d S hS hAb anchor hn D7 M hC i k z hz w v).symm)

include hC in
theorem exterior_arrow {r : ℕ} (a : D7.native.Arrow) (z : E4)
    (hz : z ∈ D7.native.arrowDomain a)
    (s : E4 → NativeAlternating 4 r (F (D7.native.sourceChart a)))
    (t : E4 → NativeAlternating 4 r (F (D7.native.targetChart a)))
    (hs : ContDiffOn ℝ ∞ s (D7.native.domain (D7.native.sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t (D7.native.domain (D7.native.targetChart a)))
    (hread : ∀ y ∈ D7.native.arrowDomain a, t (D7.native.arrow a y) =
      (exteriorTransport x d S hS hAb anchor hn D7 M r).overlap a y (s y)) :
    exterior x d S hS hAb anchor hn D7 (D7.native.targetChart a) t (D7.native.arrow a z) =
      (exteriorTransport x d S hS hAb anchor hn D7 M (r+1)).overlap a z
        (exterior x d S hS hAb anchor hn D7 (D7.native.sourceChart a) s z) :=
  P026NativeExteriorOperator.operator_preserves_arrow D7.native F B C
    (exteriorTransport x d S hS hAb anchor hn D7 M r)
    (exteriorTransport x d S hS hAb anchor hn D7 M (r+1)) a z hz s t hs ht hread
    (selected_native_coefficient_forward x d S hS hAb anchor hn D7 M hC a z hz)

include hC in
theorem exterior_deck {r : ℕ} (i : D7.native.Chart) (k : ZMod (D7.native.order i))
    (z : E4) (hz : z ∈ D7.native.domain i)
    (s : E4 → NativeAlternating 4 r (F i)) (hs : ContDiffOn ℝ ∞ s (D7.native.domain i))
    (hread : ∀ y ∈ D7.native.domain i, s (D7.native.deck i k y) =
      (exteriorTransport x d S hS hAb anchor hn D7 M r).deck i k y (s y)) :
    exterior x d S hS hAb anchor hn D7 i s (D7.native.deck i k z) =
      (exteriorTransport x d S hS hAb anchor hn D7 M (r+1)).deck i k z
        (exterior x d S hS hAb anchor hn D7 i s z) :=
  P026NativeExteriorOperator.operator_preserves_deck D7.native F B C
    (exteriorTransport x d S hS hAb anchor hn D7 M r)
    (exteriorTransport x d S hS hAb anchor hn D7 M (r+1)) i k z hz s hs hread
    (fun w v => (selected_native_coefficient_deck x d S hS hAb anchor hn D7 M hC i k z hz w v).symm)

#print axioms ordered_arrow
#print axioms ordered_deck
#print axioms exterior_arrow
#print axioms exterior_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative

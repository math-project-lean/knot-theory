import P012ActualNativeGG28
import P012WholeGlobalParallelFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]


variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (T : TruePhysicalFrameChart x d S hS hAb anchor)
  (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
  (ha : T.a.val∈(S.atlas.charts T.p).chart.chart.source)
  (b : UnitS3 × capAttachmentTimeOpen x d)
  (hb : (S.atlas.charts T.p).chart.chart T.a.val=
    originalCollarAmbient x d S.completion true b)
  (below : b.2.val<β)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local notation "Q" => select_actual_outgoing_once x d n S hS hAb hPositive anchor D20 T g β D5 ha b hb below

def actual_GG28_retained_frame (q : axisBox T.a (Q).window.radius) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor ((Q).window.L q) :=
  GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR (.inr ((Q).window.L q))

def actual_GG28_cap_frame (y : OriginalCapRange x d (Q).window.L) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor
      ((Q).window.L (originalCapToRetained x d (Q).window.L (Q).window.embedding y)) :=
  GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
    (.inr ((Q).window.L (originalCapToRetained x d (Q).window.L (Q).window.embedding y)))

/-- The designated thin actual GG28 consumer. Q is selected once from the
same original D5; f is its actual cap posting inverse. The body calls the
full new GG27 body on both restrictions in precisely the same physical fibre. -/
def actual_GG28_cap_to_retained_overlap (y : OriginalCapRange x d (Q).window.L) :
    V S hS hAb anchor ≃ V S hS hAb anchor :=
  (actual_GG28_cap_frame x d S hS hAb hPositive anchor D20 T g β D5 ha b hb below hR y).trans
    (actual_GG28_retained_frame x d S hS hAb hPositive anchor D20 T g β D5 ha b hb below hR
      (originalCapToRetained x d (Q).window.L (Q).window.embedding y)).symm

theorem actual_GG28_is_verified_global_call (y : OriginalCapRange x d (Q).window.L) :
    actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
      ha b hb below hR y =
    GG28GlobalCall x d S hS hAb hPositive anchor D20 hR (Q).window.L (Q).window.embedding y := rfl

theorem actual_GG28_inverse_composition (y : OriginalCapRange x d (Q).window.L)
    (v : V S hS hAb anchor) :
    (actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
      ha b hb below hR y).symm v =
    (actual_GG28_cap_frame x d S hS hAb hPositive anchor D20 T g β D5 ha b hb below hR y).symm
      (actual_GG28_retained_frame x d S hS hAb hPositive anchor D20 T g β D5 ha b hb below hR
        (originalCapToRetained x d (Q).window.L (Q).window.embedding y) v) := rfl

theorem actual_GG28_same_actual_action (y : OriginalCapRange x d (Q).window.L)
    (j : ZMod n) (v : V S hS hAb anchor) :
    actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
      ha b hb below hR y
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j) v) =
    Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j)
      (actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
        ha b hb below hR y v) := by
  simp only [actual_GG28_is_verified_global_call]
  exact GG28GlobalCall_action x d S hS hAb hPositive anchor D20 hR
    (Q).window.L (Q).window.embedding y j v

local instance p012ActualGG28CapCharts : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance p012ActualGG28CapManifold : IsManifold (𝓡∂4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

/-- A complete actual tensor roundtrip, combining the new whole GG27 fibre
transition with the literal derivatives of the same original native cap
inverse and forward. Every finite slot is checked on the actual cap domain. -/
theorem actual_GG28_full_tensor_roundtrip
    (q₀ : axisBox T.a (Q).window.radius) (y : OriginalCapRange x d (Q).window.L)
    (hy : y.val∈(Q).window.capDomain q₀) (m : ℕ)
    (tensor : (Fin m → TangentSpace (𝓡∂4) y.val) → V S hS hAb anchor)
    (v : Fin m → TangentSpace (𝓡∂4) y.val) :
    (actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
      ha b hb below hR y).symm
      (actual_GG28_cap_to_retained_overlap x d S hS hAb hPositive anchor D20 T g β D5
        ha b hb below hR y
        (tensor (fun i => mfderiv 𝓘(ℝ,Model 4) (𝓡∂4) ((Q).window.retainedToCap q₀)
          ((Q).window.capToRetained q₀ y.val)
          (mfderiv (𝓡∂4) 𝓘(ℝ,Model 4) ((Q).window.capToRetained q₀) y.val (v i))))) =
    tensor v := by
  rw [Equiv.symm_apply_apply]
  exact (Q).window.actual_native_tensor_slots q₀ y.val hy m tensor v

def actual_GG28_cap_arrow_native_verification :=
  (Q).window.actual_cap_arrow_read

def actual_GG28_native_inverse_and_slots :=
  (Q).window.actual_native_inverse_slots

def actual_GG28_native_tensor_verification {W : Type*} :=
  (Q).window.actual_native_tensor_slots (W:=W)

def actual_GG28_original_inverse_verification :=
  GG28GlobalCall_inverse x d S hS hAb hPositive anchor D20 hR (Q).window.L (Q).window.embedding

def actual_GG28_original_action_verification :=
  GG28GlobalCall_action x d S hS hAb hPositive anchor D20 hR (Q).window.L (Q).window.embedding

def actual_GG28_physical_tensor_verification {W : Type*} :=
  GG28GlobalCall_all_physical_tensor_slots x d S hS hAb hPositive anchor D20 hR
    (Q).window.L (Q).window.embedding (W:=W)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.actual_GG28_cap_to_retained_overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.actual_GG28_native_inverse_and_slots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.actual_GG28_native_tensor_verification
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.actual_GG28_physical_tensor_verification
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.actual_GG28_full_tensor_roundtrip

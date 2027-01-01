import P012GlobalParallelFrame
import P012OutgoingCapArrow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

section NativeSlots
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {forward : E → M} {inverse : M → E} {source : Set E} {target : Set M}

/-- The native inverse derivative acts on every finite tensor slot. The
certificate is the literal Native900Slots from the original GG05 packet. -/
theorem native_inverse_all_tensor_slots
    (slots : Native900Slots I forward inverse source target)
    (y : M) (hy : y∈target) (m : ℕ) {W : Type*}
    (tensor : (Fin m → TangentSpace I y) → W)
    (v : Fin m → TangentSpace I y) :
    tensor (fun i => mfderiv 𝓘(ℝ,E) I forward (inverse y)
      (mfderiv I 𝓘(ℝ,E) inverse y (v i))) = tensor v := by
  apply congrArg tensor
  funext i
  exact slots.2.2.2.1 y hy (v i)

theorem native_forward_all_tensor_slots
    (slots : Native900Slots I forward inverse source target)
    (z : E) (hz : z∈source) (m : ℕ) {W : Type*}
    (tensor : (Fin m → E) → W) (v : Fin m → E) :
    tensor (fun i => mfderiv I 𝓘(ℝ,E) inverse (forward z)
      (mfderiv 𝓘(ℝ,E) I forward z (v i))) = tensor v := by
  apply congrArg tensor
  funext i
  exact slots.2.2.1 z hz (v i)
end NativeSlots

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {a : axisPlane} {δ : ℝ}
  (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
  (emb : IsOpenEmbedding (fun q => (L q).val.2))

/-- The retained restriction of the new two-collar GG27 body. -/
def GG27RetainedRestriction (q : axisBox a δ) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor (L q) :=
  GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR (.inr (L q))

/-- The cap restriction of that very same body, on the actual inverse posting. -/
def GG27CapRestriction (y : OriginalCapRange x d L) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor
      (L (originalCapToRetained x d L emb y)) :=
  GG27GlobalFrame x d S hS hAb hPositive anchor D20 hR
    (.inr (L (originalCapToRetained x d L emb y)))

/-- A real GG28 call: e_ret(f(y)) inverse after e_cap(y), with both
restrictions invoking GG27GlobalFrame and sharing the same physical fibre. -/
def GG28GlobalCall (y : OriginalCapRange x d L) :
    V S hS hAb anchor ≃ V S hS hAb anchor :=
  (GG27CapRestriction x d S hS hAb hPositive anchor D20 hR L emb y).trans
    (GG27RetainedRestriction x d S hS hAb hPositive anchor D20 hR L
      (originalCapToRetained x d L emb y)).symm

theorem GG28GlobalCall_is_original_transition (y : OriginalCapRange x d L) :
    GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y =
      originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y := rfl

theorem GG28GlobalCall_composition (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y v =
      (GG27RetainedRestriction x d S hS hAb hPositive anchor D20 hR L
        (originalCapToRetained x d L emb y)).symm
          (GG27CapRestriction x d S hS hAb hPositive anchor D20 hR L emb y v) := rfl

theorem GG28GlobalCall_inverse (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    (GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y).symm v =
      (GG27CapRestriction x d S hS hAb hPositive anchor D20 hR L emb y).symm
        (GG27RetainedRestriction x d S hS hAb hPositive anchor D20 hR L
          (originalCapToRetained x d L emb y) v) := rfl

theorem GG28GlobalCall_action (y : OriginalCapRange x d L)
    (j : ZMod n) (v : V S hS hAb anchor) :
    GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j) v) =
    Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j)
      (GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y v) :=
  original_GG28_actual_action x d S hS hAb hPositive anchor D20 L emb y j v

theorem GG28GlobalCall_all_physical_tensor_slots {W : Type*}
    (y : OriginalCapRange x d L) (m : ℕ)
    (tensor : (Fin m → actualFullPhysicalFibre x d S hS hAb anchor
      (L (originalCapToRetained x d L emb y))) → W)
    (v : Fin m → V S hS hAb anchor) :
    tensor (fun i => GG27CapRestriction x d S hS hAb hPositive anchor D20 hR L emb y (v i)) =
    tensor (fun i => GG27RetainedRestriction x d S hS hAb hPositive anchor D20 hR L
      (originalCapToRetained x d L emb y)
        (GG28GlobalCall x d S hS hAb hPositive anchor D20 hR L emb y (v i))) :=
  original_GG28_tensor_slots x d S hS hAb hPositive anchor D20 L emb y m tensor v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG28GlobalCall
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG28GlobalCall_all_physical_tensor_slots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.native_inverse_all_tensor_slots

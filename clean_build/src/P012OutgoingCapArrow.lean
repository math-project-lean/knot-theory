import P012OutgoingFrame
import P012ActualFibreTransition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  {a : axisPlane} {δ : ℝ}
  (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
  (emb : IsOpenEmbedding (fun q => (L q).val.2))

/-- The cap domain consists of actual cap points of the same selected L. -/
abbrev OriginalCapRange := Set.range (fun q : axisBox a δ => (L q).val.2)

def originalCapPosting : axisBox a δ ≃ OriginalCapRange x d L :=
  Equiv.ofInjective (fun q => (L q).val.2) emb.injective

/-- The actual cap-to-retained arrow: inverse of the original selected cap
posting. Its native chart expression is proved below, not chosen separately. -/
def originalCapToRetained : OriginalCapRange x d L → axisBox a δ :=
  (originalCapPosting x d L emb).symm

theorem original_cap_to_retained_point (y : OriginalCapRange x d L) :
    (L (originalCapToRetained x d L emb y)).val.2 = y.val :=
  congrArg Subtype.val ((originalCapPosting x d L emb).apply_symm_apply y)

theorem original_retained_to_cap_inverse (q : axisBox a δ) :
    originalCapToRetained x d L emb (originalCapPosting x d L emb q)=q :=
  (originalCapPosting x d L emb).symm_apply_apply q

def originalRetainedFrame (q : axisBox a δ) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor (L q) :=
  outgoingFrame x d S hS hAb hPositive anchor D20 (L q)

/-- Restriction of the same global physical GG27 frame along the actual cap
posting. The target is the original physical fibre, including the divisor. -/
def originalCapFrame (y : OriginalCapRange x d L) :
    V S hS hAb anchor ≃ actualFullPhysicalFibre x d S hS hAb anchor
      (L (originalCapToRetained x d L emb y)) :=
  outgoingFrame x d S hS hAb hPositive anchor D20
    (L (originalCapToRetained x d L emb y))

def originalGG28Transition (y : OriginalCapRange x d L) :
    V S hS hAb anchor ≃ V S hS hAb anchor :=
  P012ActualTransition.transition (originalCapToRetained x d L emb)
    (originalRetainedFrame x d S hS hAb hPositive anchor D20 L)
    (originalCapFrame x d S hS hAb hPositive anchor D20 L emb) y

theorem original_GG28_composition (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y v =
      (originalRetainedFrame x d S hS hAb hPositive anchor D20 L
        (originalCapToRetained x d L emb y)).symm
          (originalCapFrame x d S hS hAb hPositive anchor D20 L emb y v) := rfl

theorem original_GG28_same_global_frame (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y v=v :=
  (outgoingFrame x d S hS hAb hPositive anchor D20
    (L (originalCapToRetained x d L emb y))).symm_apply_apply v

theorem original_GG28_actual_action (y : OriginalCapRange x d L)
    (j : ZMod n) (v : V S hS hAb anchor) :
    originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j) v) =
    Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action j)
      (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y v) := by
  rw [original_GG28_same_global_frame,original_GG28_same_global_frame]

theorem original_GG28_inverse_composition (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y).symm v =
      (originalCapFrame x d S hS hAb hPositive anchor D20 L emb y).symm
        (originalRetainedFrame x d S hS hAb hPositive anchor D20 L
          (originalCapToRetained x d L emb y) v) := rfl

theorem original_GG28_inverse_roundtrip (y : OriginalCapRange x d L)
    (v : V S hS hAb anchor) :
    (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y).symm
      (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y v)=v :=
  (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y).symm_apply_apply v

/-- Every tensor slot is evaluated in the same actual physical fibre. This
also applies when its slot values are the actual native inverse derivatives. -/
theorem original_GG28_tensor_slots {W : Type*} (y : OriginalCapRange x d L)
    (m : ℕ)
    (tensor : (Fin m → actualFullPhysicalFibre x d S hS hAb anchor
      (L (originalCapToRetained x d L emb y))) → W)
    (v : Fin m → V S hS hAb anchor) :
    tensor (fun i => originalCapFrame x d S hS hAb hPositive anchor D20 L emb y (v i)) =
      tensor (fun i => originalRetainedFrame x d S hS hAb hPositive anchor D20 L
        (originalCapToRetained x d L emb y)
          (originalGG28Transition x d S hS hAb hPositive anchor D20 L emb y (v i))) :=
  P012ActualTransition.actual_tensor_slots (originalCapToRetained x d L emb)
    (originalRetainedFrame x d S hS hAb hPositive anchor D20 L)
    (originalCapFrame x d S hS hAb hPositive anchor D20 L emb) y m tensor v

/-- Exact agreement with the pre-existing native cap-to-retained inverse
on its actual chart target. Both components of L remain fixed. -/
theorem original_cap_arrow_native_read (q₀ : axisBox a δ)
    (es : GC03.Coord 4 ≃L[ℝ] Model 4) (et : GC03.Coord 4 ≃L[ℝ] E4)
    (y : OriginalCapRange x d L)
    (mem : y.val∈(outgoing877CoordinateChart x d n (NeZero.pos n)
      (outgoing865SameInteriorLift x d n (NeZero.pos n) L q₀) et).target) :
    let P := outgoing884Pair x d n (NeZero.pos n) a δ L emb q₀ es et
    let J := outgoing877CoordinateChart x d n (NeZero.pos n)
      (outgoing865SameInteriorLift x d n (NeZero.pos n) L q₀) et
    native895Forward es P J (originalBoxPos (originalCapToRetained x d L emb y))=y.val ∧
    native895Inverse es P J y.val=originalBoxPos (originalCapToRetained x d L emb y) := by
  have hm : (L (originalCapToRetained x d L emb y)).val.2∈
      (outgoing877CoordinateChart x d n (NeZero.pos n)
        (outgoing865SameInteriorLift x d n (NeZero.pos n) L q₀) et).target := by
    rw [original_cap_to_retained_point]
    exact mem
  have r := outgoing895_literal_maps x d n (NeZero.pos n) a δ L emb q₀ es et
    (originalCapToRetained x d L emb y) hm
  rw [original_cap_to_retained_point] at r
  exact r

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.original_cap_arrow_native_read
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.original_GG28_composition
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.original_GG28_actual_action

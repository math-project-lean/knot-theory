import P053KernelApplication
import P043SourceLocalInverseFullDataLinearityPrefixAssembly
import P043SourceInverseAssembly01
import P043SourceLocalInversePrefixAssembly01

set_option linter.unusedSectionVars false

/-! Exact original local inverse helper sections; column candidate requiring independent qualification.
The original public statements, proof bytes, namespaces, local instances and options are retained. -/


section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationOutgoingInteriorAction; exact post-import bytes follow. -/
section SourceAssemblyPart9

/-! The unchanged outgoing positive deck, restricted to the original native
interior as an actual smooth finite action. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P037OutgoingCapDeck P037OriginalFlat
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "G" => actualOutgoingAuxiliaryAction x d n hn
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

p043_full_data_linearity_observe "outgoing_column_000"
def action (k : ZMod n) (a : U) : U := capIterate x d n k.val a

p043_full_data_linearity_observe "outgoing_column_001"
theorem action_posting (k : ZMod n) (a : U) : (G).act k (L a)=L (action x d n k a) :=
  actualOutgoingAuxiliaryAction_left x d n hn k a

p043_full_data_linearity_observe "outgoing_column_002"
include hn in
theorem action_zero (a : U) : action x d n 0 a=a := by
  apply (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective
  exact (action_posting x d n hn 0 a).symm.trans ((G).zero (L a))

p043_full_data_linearity_observe "outgoing_column_003"
include hn in
theorem action_add (k l : ZMod n) (a : U) :
    action x d n (k+l) a=action x d n k (action x d n l a) := by
  apply (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective
  rw [←action_posting x d n hn,←action_posting x d n hn,←action_posting x d n hn]
  exact (G).add k l (L a)

p043_full_data_linearity_observe "outgoing_column_004"
theorem iterate_smooth (r : ℕ) : ContMDiff K K ∞ (capIterate x d n r) := by
  induction r with
  | zero=>exact contMDiff_id
  | succ r ih=>
    change ContMDiff K K ∞ ((outgoingActualPositiveDeckInterior x d n)^[r+1])
    rw [Function.iterate_succ']
    exact (P037OutgoingDeck.capDeck_smooth x d n).comp ih

p043_full_data_linearity_observe "outgoing_column_005"
def base (k : ZMod n) : Diffeomorph K K U U ∞ where
  toEquiv := {
    toFun := action x d n k
    invFun := action x d n (-k)
    left_inv := by
      intro a
      rw [←action_add x d n hn,neg_add_cancel,action_zero x d n hn]
    right_inv := by
      intro a
      rw [←action_add x d n hn,add_neg_cancel,action_zero x d n hn] }
  contMDiff_toFun := iterate_smooth x d n k.val
  contMDiff_invFun := iterate_smooth x d n (-k).val

p043_full_data_linearity_observe "outgoing_column_006"
theorem base_value (k : ZMod n) (a : U) : base x d n hn k a=capIterate x d n k.val a := rfl

p043_full_data_linearity_observe "outgoing_column_007"
theorem base_projection (k : ZMod n) (a : U) :
    outgoingNativeInteriorToPhysical x d n (base x d n hn k a)=
      outgoingNativeInteriorToPhysical x d n a := by
  apply Subtype.ext
  exact congrArg (fun q : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4=>q.val)
    (capIterate_projection x d n k.val a)

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

p043_full_data_linearity_observe "outgoing_column_008"
theorem base_global_posting (k : ZMod n) (a : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn B k (L a)=L (base x d n hn k a) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact finite_cap_posting x d n hn S anchor B hS k a

#print axioms base
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior

end
end SourceAssemblyPart9

/-! Original helper P043RotationOutgoingInteriorDeckArrow; exact post-import bytes follow. -/
section SourceAssemblyPart10

/-! The actual outgoing finite deck change is an original full-family
arrow with its derived, unchanged outgoing exponent, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P037OutgoingCapDeck P037OriginalFlat P037NativeAtlas
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "C" => charts x d n hn S
local notation "G" => base x d n hn
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

p043_full_data_linearity_observe "outgoing_column_009"
def deckChange (k : ZMod n) (q t : actual962FullPiece x d n) :=
  globalDeckChange K C G k q t

p043_full_data_linearity_observe "outgoing_column_010"
theorem deckChange_source (k : ZMod n) (q t : actual962FullPiece x d n) (z : E4)
    (hz : z∈(deckChange x d n hn S k q t).source) :
    z∈(outgoing809NormalizedChart x d n S hn q).domain := by
  rw [←outgoingParameter_source]
  exact hz.1.1

p043_full_data_linearity_observe "outgoing_column_011"
theorem deckChange_target (k : ZMod n) (q t : actual962FullPiece x d n) (z : E4)
    (hz : z∈(deckChange x d n hn S k q t).target) :
    z∈(outgoing809NormalizedChart x d n S hn t).domain := by
  rw [←outgoingParameter_source]
  exact hz.1

p043_full_data_linearity_observe "outgoing_column_012"
theorem deckChange_native (k : ZMod n) (q t : actual962FullPiece x d n) (z : E4)
    (hz : z∈(deckChange x d n hn S k q t).source) :
    outgoingParameter x d n hn S t (deckChange x d n hn S k q t z)=
      G k (outgoingParameter x d n hn S q z) :=
  (outgoingParameter x d n hn S t).right_inv hz.2

p043_full_data_linearity_observe "outgoing_column_013"
def deckArrow (β : ℝ) (k : ZMod n) (q t : actual962FullPiece x d n) :
    P026FullBundle.Arrow x d n S hn β (.inl q) (.inl t) where
  base := (deckChange x d n hn S k q t).toOpenPartialHomeomorph
  smooth := contMDiffOn_iff_contDiffOn.mp (deckChange x d n hn S k q t).contMDiffOn
  smooth_inverse := contMDiffOn_iff_contDiffOn.mp (deckChange x d n hn S k q t).symm.contMDiffOn
  source := deckChange_source x d n hn S k q t
  target := deckChange_target x d n hn S k q t
  projection := by
    intro z hz
    have hq := deckChange_source x d n hn S k q t z hz
    have ht := deckChange_target x d n hn S k q t _
      ((deckChange x d n hn S k q t).map_source hz)
    change (outgoing809NormalizedChart x d n S hn t).projection
      (deckChange x d n hn S k q t z)=(outgoing809NormalizedChart x d n S hn q).projection z
    rw [parameter_projection x d n hn S t _ ht,parameter_projection x d n hn S q z hq,
      deckChange_native x d n hn S k q t z hz,base_projection]

p043_full_data_linearity_observe "outgoing_column_014"
theorem deckArrow_index (β : ℝ) (k : ZMod n) (q t : actual962FullPiece x d n)
    (z : E4) (hz : z∈(deckArrow x d n hn S β k q t).base.source) :
    (deckArrow x d n hn S β k q t).outgoing.index z=k := by
  refine ((deckArrow x d n hn S β k q t).outgoing.index_unique z hz k.val ?_).trans
    (ZMod.natCast_zmod_val k)
  filter_upwards [(deckChange x d n hn S k q t).open_source.mem_nhds hz] with y hy
  have hq := deckChange_source x d n hn S k q t y hy
  have ht := deckChange_target x d n hn S k q t _
    ((deckChange x d n hn S k q t).map_source hy)
  have he := congrArg Subtype.val (deckChange_native x d n hn S k q t y hy)
  rw [outgoingParameter_physical x d n hn S t _ ht,base_value,
    P043RotationOutgoingCapParameter.capIterate_val,
    outgoingParameter_physical x d n hn S q y hq] at he
  simpa only [P026FullBundle.Arrow.outgoing,deckArrow,PartialDiffeomorph.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.coe_mk,PartialHomeomorph.coe_mk] using he

#print axioms deckArrow_index
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior

end
end SourceAssemblyPart10

/-! Original helper P043RotationOutgoingInverseSupport; exact post-import bytes follow. -/
section SourceAssemblyPart11

/-! Genuine compact support on the original outgoing native cap interior. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationActualCapSupports
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "LP" => leftInclusion (outgoingAuxiliaryOverlap x d)
local notation "P" => outgoingNativeToPhysical x d n hn
local notation "Pi" => outgoingNativeInteriorToPhysical x d n
local notation "KC" => outgoingCoarseSet x d n S hn anchor B
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)

p043_full_data_linearity_observe "outgoing_column_015"
def supportSet : Set U := Pi ⁻¹' KC

p043_full_data_linearity_observe "outgoing_column_016"
theorem supportSet_compact : IsCompact (supportSet x d n hn S anchor B) := by
  have hK : IsCompact (LP '' KC) :=
    (outgoingCoarseSet_compact x d n S hn anchor B).image
      (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).continuous
  have hP : IsCompact (P ⁻¹' (LP '' KC)) :=
    outgoingNativeToPhysical_compact_preimage x d n hn _ hK
  have hsubset : P ⁻¹' (LP '' KC)⊆range L := by
    rintro z ⟨c,hc,he⟩
    obtain ⟨a,ha,_⟩ := P043OutgoingPhysical.native_over_interior x d n hn z c he.symm
    exact ⟨a,ha⟩
  have hpre := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)
    ).isEmbedding.isInducing.isCompact_preimage' hP hsubset
  have he : L ⁻¹' (P ⁻¹' (LP '' KC))=supportSet x d n hn S anchor B := by
    ext a
    change P (L a)∈LP '' KC ↔ Pi a∈KC
    rw [outgoingNativeToPhysical_on_left]
    exact (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective.mem_set_image
  rwa [he] at hpre

p043_full_data_linearity_observe "outgoing_column_017"
theorem cutoff_zero (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain)
    (hK : outgoingParameter x d n hn S q z∉supportSet x d n hn S anchor B) :
    g ((outgoing809NormalizedChart x d n S hn q).projection z)=0 := by
  by_contra hg
  apply hK
  change outgoing x d n S (Pi (outgoingParameter x d n hn S q z))∈
    tsupport g∩range (outgoing x d n S)
  refine ⟨?_,⟨_,rfl⟩⟩
  have he := parameter_projection x d n hn S q z hz
  change (outgoing809NormalizedChart x d n S hn q).projection z=
    outgoing x d n S (Pi (outgoingParameter x d n hn S q z)) at he
  rw [←he]
  exact subset_closure hg

#print axioms supportSet_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior

end
end SourceAssemblyPart11

/-! Original helper P043RotationOutgoingInteriorCore; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! The actual gC-weighted full-family tensor on the original outgoing
native interior, with every native overlap law and compact support proved. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
open P037OriginalFlat P037NativeAtlas NativeInvariantSmoothing
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B
local notation "C" => charts x d n hn S
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl q) (.inl t)) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z))

p043_full_data_linearity_observe "outgoing_column_018"
def family (q : actual962FullPiece x d n) (z : E4) : NativeOrdered 4 r V := by
  classical
  exact if z∈(outgoing809NormalizedChart x d n S hn q).domain then
    (F).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      (g ((outgoing809NormalizedChart x d n S hn q).projection z) • s.value (.inl q) z)
    else 0

p043_full_data_linearity_observe "outgoing_frame_comp_smul_apply"
private theorem p043_frame_comp_smul_apply
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {k : ℕ}
    (e : V₁ ≃ₗᵢ[ℝ] V₂)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin k => E4) V₁)
    (c : ℝ) (v : Fin k → E4) :
    (e.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap (c • a)) v =
      c • e (a v) :=
  map_smul e c (a v)

p043_full_data_linearity_observe "outgoing_column_019"
theorem family_on (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) (v : Fin r→E4) :
    family x d n hn S hS hAb anchor B β D s q z v=
      g ((outgoing809NormalizedChart x d n S hn q).projection z) • F (s.value (.inl q) z v) := by
  classical
  rw [family,if_pos hz]
  exact p043_frame_comp_smul_apply F (s.value (.inl q) z)
    (g ((outgoing809NormalizedChart x d n S hn q).projection z)) v

p043_full_data_linearity_observe "outgoing_column_020"
theorem family_smooth (q : actual962FullPiece x d n) :
    ContDiffOn ℝ ∞ (family x d n hn S hS hAb anchor B β D s q) (C q).target := by
  let post : NativeOrdered 4 r AdjointModel→L[ℝ]NativeOrdered 4 r V :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) AdjointModel V
      (F).toContinuousLinearEquiv.toContinuousLinearMap
  have hg := P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor B (.inl q)
  have hs := post.contDiff.comp_contDiffOn (hg.smul (s.smooth (.inl q)))
  rw [charts_target]
  apply hs.congr
  intro z hz
  classical
  have hz' : z∈(outgoing809NormalizedChart x d n S hn q).domain := hz
  rw [family,if_pos hz']
  rfl

p043_full_data_linearity_observe "outgoing_column_021"
include hD in
theorem family_covariant (q t : actual962FullPiece x d n) (z : E4)
    (hz : z∈(overlap K C q t).source) (v : Fin r→E4) :
    family x d n hn S hS hAb anchor B β D s t (overlap K C q t z)
      (fun a=>fderiv ℝ (overlap K C q t) z (v a))=
    family x d n hn S hS hAb anchor B β D s q z v := by
  let A := outgoingArrow x d n hn S β q t
  have ha : z∈A.base.source := hz
  have h := s.covariant A z ha v
  rw [hD A z,outgoingArrow_index_zero x d n hn S β q t z ha,
    P026FullModelPieces.capAction_zero] at h
  change s.value (.inl t) (A.base z) (fun a=>fderiv ℝ A.base z (v a))=
    s.value (.inl q) z v at h
  change family x d n hn S hS hAb anchor B β D s t (A.base z)
    (fun a=>fderiv ℝ A.base z (v a))=family x d n hn S hS hAb anchor B β D s q z v
  rw [family_on x d n hn S hS hAb anchor B β D s t _ (A.target (A.base.map_source ha)),
    family_on x d n hn S hS hAb anchor B β D s q z (A.source ha),h]
  exact congrArg (fun c : ℝ=>c • F (s.value (.inl q) z v)) (congrArg g (A.projection z ha))

p043_full_data_linearity_observe "outgoing_column_022"
theorem family_zero (q : actual962FullPiece x d n) (z : E4) (hz : z∈(C q).target)
    (hp : (C q).symm z∉supportSet x d n hn S anchor B) :
    family x d n hn S hS hAb anchor B β D s q z=0 := by
  have hz' : z∈(outgoing809NormalizedChart x d n S hn q).domain :=
    (charts_target x d n hn S q) ▸ hz
  apply ContinuousMultilinearMap.ext
  intro v
  rw [family_on x d n hn S hS hAb anchor B β D s q z hz' v,
    cutoff_zero x d n hn S anchor B q z hz' hp,zero_smul]
  rfl

p043_full_data_linearity_observe "outgoing_column_023"
include hD in
def core : Core x d n hn S hS hAb anchor r :=
  ofCovariant x d S hS hAb anchor K C (charts_cover x d n hn S)
    (family x d n hn S hS hAb anchor B β D s)
    (family_smooth x d n hn S hS hAb anchor B β D s)
    (family_covariant x d n hn S hS hAb anchor B β D s hD)
    (supportSet x d n hn S anchor B) (supportSet_compact x d n hn S anchor B)
    (family_zero x d n hn S hS hAb anchor B β D s)
    (by
      intro q z hz
      classical
      have hz' : z∉(outgoing809NormalizedChart x d n S hn q).domain :=
        fun h=>hz ((charts_target x d n hn S q).symm ▸ h)
      exact if_neg hz')

p043_full_data_linearity_observe "outgoing_column_024"
theorem core_read (q : actual962FullPiece x d n) (z : E4) :
    (core x d n hn S hS hAb anchor B β D s hD).val q z=
      family x d n hn S hS hAb anchor B β D s q z := rfl

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior

end
end SourceAssemblyPart12

end P043SourceLocalInverseAssemblyPart2

section P043SourceLocalInverseAssemblyPart3
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationOutgoingInteriorSigned; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! The exact original signed finite law of the compact-to-outgoing column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
open P037OriginalFlat P037NativeAtlas NativeInvariantSmoothing
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B
local notation "C" => charts x d n hn S
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl q) (.inl t)) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z))

p043_full_data_linearity_observe "outgoing_column_025"
theorem core_signed : OrderedSigned x d S hS hAb anchor D26 K C
    (charts_cover x d n hn S) (base x d n hn)
    (core x d n hn S hS hAb anchor B β D s hD) := by
  intro k q t z hz v
  let A := deckArrow x d n hn S β k q t
  have ha : z∈A.base.source := hz
  have h := s.covariant A z ha v
  rw [hD A z,deckArrow_index x d n hn S β k q t z ha] at h
  have hf := congrArg F (D26.read k (F (s.value (.inl q) z v)))
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply] at hf
  change family x d n hn S hS hAb anchor B β D s t (A.base z)
    (fun a=>fderiv ℝ A.base z (v a))=
    signedTransport x d S hS hAb anchor D26 k (family x d n hn S hS hAb anchor B β D s q z v)
  rw [family_on x d n hn S hS hAb anchor B β D s t _ (A.target (A.base.map_source ha)),
    family_on x d n hn S hS hAb anchor B β D s q z (A.source ha),h,map_smul]
  rw [show (outgoing809NormalizedChart x d n S hn t).projection (A.base z)=
    (outgoing809NormalizedChart x d n S hn q).projection z from A.projection z ha]
  exact congrArg (fun w : V=>g ((outgoing809NormalizedChart x d n S hn q).projection z) • w) hf.symm

#print axioms core_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInterior

end
end SourceAssemblyPart1

/-! Original helper P043RotationOutgoingInverseExtension; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! The actual compact outgoing inverse column, zero-extended through the
original cap posting and descended to the unchanged finite quotient. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
open P037OriginalFlat P037NativeAtlas NativeInvariantSmoothing P037Postings P037Posted
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "ICharts" => P043RotationOutgoingInterior.charts x d n hn S
local notation "ICover" => P043RotationOutgoingInterior.charts_cover x d n hn S
local notation "IG" => P043RotationOutgoingInterior.base x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "G" => P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Q" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "post" => outgoingCapPosting x d n hn S anchor B hS

p043_full_data_linearity_observe "outgoing_column_026"
theorem posting_target : letI := CS; (post).target=range L := by
  letI := CS
  exact postingDiffeomorph_target _ _ _ _ _ _ _ _ _

p043_full_data_linearity_observe "outgoing_column_027"
theorem posting_inverse_source (k : ZMod n) (p : N) : letI := CS;
    G k p∈(post).symm.source↔p∈(post).symm.source := by
  letI := CS
  change G k p∈(post).target↔p∈(post).target
  rw [posting_target]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨(IG k).symm a,?_⟩
    apply (G k).injective
    change G k (L ((IG k).symm a))=G k p
    rw [P043RotationOutgoingInterior.base_global_posting x d n hn S anchor B hS,
      Diffeomorph.apply_symm_apply]
    exact ha
  · rintro ⟨a,rfl⟩
    exact ⟨IG k a,(P043RotationOutgoingInterior.base_global_posting x d n hn S anchor B hS k a).symm⟩

p043_full_data_linearity_observe "outgoing_column_028"
theorem posting_inverse_equivariant (k : ZMod n) (p : N)
    (hp : letI := CS; p∈(post).symm.source) : letI := CS;
    (post).symm (G k p)=IG k ((post).symm p) := by
  letI := CS
  have hp' : p∈range L := (posting_target x d n hn S hS anchor B) ▸ hp
  rcases hp' with ⟨a,rfl⟩
  have ha : a∈(post).source := by rw [outgoingCapPosting_source]; exact mem_univ a
  have hka : IG k a∈(post).source := by rw [outgoingCapPosting_source]; exact mem_univ _
  rw [P043RotationOutgoingInterior.base_global_posting x d n hn S anchor B hS]
  change (post).symm ((post) (IG k a))=IG k ((post).symm ((post) a))
  exact ((post).left_inv hka).trans
    (congrArg (fun b : U => IG k b) ((post).left_inv ha)).symm

variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl q) (.inl t)) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z))

p043_full_data_linearity_observe "outgoing_column_029"
def oldCore : letI := CS;
    OrderedCore x d S hS hAb anchor (𝓡 4) C cover r := by
  letI := CS
  exact P043CoreOpenExtension.core x d S hS hAb anchor K (𝓡 4) ICharts ICover C cover (post).symm
    (outgoingCapPosting_source x d n hn S anchor B hS)
    (P043RotationOutgoingInterior.core x d n hn S hS hAb anchor B β D s hD)

p043_full_data_linearity_observe "outgoing_column_030"
theorem oldCore_signed : letI := CS;
    OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cover G
    (oldCore x d n hn S hS hAb anchor B β D s hD) := by
  letI := CS
  exact P043CoreOpenExtension.core_signed x d S hS hAb anchor D26 K (𝓡 4) ICharts ICover C cover
    (post).symm (outgoingCapPosting_source x d n hn S anchor B hS) IG G
    (posting_inverse_source x d n hn S hS anchor B)
    (posting_inverse_equivariant x d n hn S hS anchor B)
    (P043RotationOutgoingInterior.core x d n hn S hS hAb anchor B β D s hD)
    (P043RotationOutgoingInterior.core_signed x d n hn S hS hAb anchor B D26 β D s hD)

p043_full_data_linearity_observe "outgoing_column_031"
def core : letI := CS;
    P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 (𝓡 4) Cs G Q r := by
  letI := CS
  exact P043RotationLocalCore.toQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G Q
    ⟨P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G zeroLaw addLaw orbitLaw
      (oldCore x d n hn S hS hAb anchor B β D s hD),
     P043RotationRestrictedCore.restrict_signed x d S hS hAb anchor D26 (𝓡 4) C cover G
      zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D s hD)
      (oldCore_signed x d n hn S hS hAb anchor B D26 β D s hD)⟩

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse

end
end SourceAssemblyPart2

/-! Original helper P043RotationCompactToOutgoing; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR


p043_full_data_linearity_observe "outgoing_column_032"
def core (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) : P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1 :=
  P043RotationOutgoingInverse.core x d n hn S hS hAb anchor w.B D26 w.Q.D7.charts.beta QF
    (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s)
    (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z)

#print axioms core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart3

/-! Original helper P043RotationOutgoingInverseLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart4

/-! Linearity of the outgoing native interior, compact-support extension,
and original finite quotient descent, using literal pointwise readings. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037NativeCapArrows P037OutgoingOriginalCap P043RotationNativeCoordinates
open P037OriginalFlat P037NativeAtlas NativeInvariantSmoothing P037Postings P037Posted
open P026FullBundle P026FullFamilyGroupoid
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "ICharts" => P043RotationOutgoingInterior.charts x d n hn S
local notation "ICover" => P043RotationOutgoingInterior.charts_cover x d n hn S
local notation "IG" => P043RotationOutgoingInterior.base x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "G" => P037ActualNative.outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Q" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local instance : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "post" => outgoingCapPosting x d n hn S anchor B hS

variable (β : ℝ) (D : Family x d n S hn β) {r : ℕ}
  (s t u : P043RotationFullOrderedSection.Data D r)
  (hD : ∀ {q t : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl q) (.inl t)) z,
    D.E A z=P026FullModelPieces.capAction (S:=S) anchor (A.outgoing.index z))

local notation "innerCore" s => P043RotationOutgoingInterior.core x d n hn S hS hAb anchor B β D s hD

p043_full_data_linearity_observe "outgoing_column_033"
theorem interior_add_of (h : ∀i z,u.value i z=s.value i z+t.value i z) :
    (innerCore u)=(innerCore s)+(innerCore t) := by
  apply Subtype.ext
  funext q z
  apply ContinuousMultilinearMap.ext
  intro v
  classical
  by_cases hz : z∈(outgoing809NormalizedChart x d n S hn q).domain
  · simp only [P043RotationOutgoingInterior.core_read,NativeCompactCore.add_apply,
      P043RotationOutgoingInterior.family,if_pos hz,ContinuousMultilinearMap.add_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,ContinuousMultilinearMap.smul_apply,
      h,ContinuousMultilinearMap.add_apply,map_add,smul_add]
  · simp only [P043RotationOutgoingInterior.core_read,NativeCompactCore.add_apply,
      P043RotationOutgoingInterior.family,if_neg hz,ContinuousMultilinearMap.zero_apply,add_zero]

p043_full_data_linearity_observe "outgoing_column_034"
theorem interior_smul_of (c : ℝ) (h : ∀i z,t.value i z=c•s.value i z) :
    (innerCore t)=c•(innerCore s) := by
  apply Subtype.ext
  funext q z
  apply ContinuousMultilinearMap.ext
  intro v
  classical
  by_cases hz : z∈(outgoing809NormalizedChart x d n S hn q).domain
  · simp only [P043RotationOutgoingInterior.core_read,NativeCompactCore.smul_apply,
      P043RotationOutgoingInterior.family,if_pos hz,ContinuousMultilinearMap.smul_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,h,
      ContinuousMultilinearMap.smul_apply,map_smul]
    exact smul_comm _ _ _
  · simp only [P043RotationOutgoingInterior.core_read,NativeCompactCore.smul_apply,
      P043RotationOutgoingInterior.family,if_neg hz,ContinuousMultilinearMap.zero_apply,smul_zero]

p043_full_data_linearity_observe "outgoing_column_035"
theorem oldCore_add_of (h : ∀i z,u.value i z=s.value i z+t.value i z) : letI := CS;
    oldCore x d n hn S hS hAb anchor B β D u hD=
      oldCore x d n hn S hS hAb anchor B β D s hD+
      oldCore x d n hn S hS hAb anchor B β D t hD := by
  letI := CS
  let extMap := P043CoreOpenExtension.linear x d S hS hAb anchor K (𝓡 4) ICharts ICover C cover
    (post).symm (outgoingCapPosting_source x d n hn S anchor B hS) (q:=r)
  change extMap (innerCore u)=extMap (innerCore s)+extMap (innerCore t)
  rw [interior_add_of x d n hn S hS hAb anchor B β D s t u hD h,map_add]

p043_full_data_linearity_observe "outgoing_column_036"
theorem oldCore_smul_of (c : ℝ) (h : ∀i z,t.value i z=c•s.value i z) : letI := CS;
    oldCore x d n hn S hS hAb anchor B β D t hD=
      c•oldCore x d n hn S hS hAb anchor B β D s hD := by
  letI := CS
  let extMap := P043CoreOpenExtension.linear x d S hS hAb anchor K (𝓡 4) ICharts ICover C cover
    (post).symm (outgoingCapPosting_source x d n hn S anchor B hS) (q:=r)
  change extMap (innerCore t)=c•extMap (innerCore s)
  exact (congrArg extMap (interior_smul_of x d n hn S hS hAb anchor B β D s t hD c h)).trans
    (LinearMap.map_smul extMap c (innerCore s))

p043_full_data_linearity_observe "outgoing_column_037"
theorem core_add_of (h : ∀i z,u.value i z=s.value i z+t.value i z) : letI := CS;
    core x d n hn S hS hAb anchor B D26 β D u hD=
      core x d n hn S hS hAb anchor B D26 β D s hD+
      core x d n hn S hS hAb anchor B D26 β D t hD := by
  letI := CS
  apply NativeCompactCore.ext_on
  intro i z hz
  change (P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D u hD)).val i z=_
  rw [P043RotationRestrictedCore.restrict_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw _ i z hz]
  change (oldCore x d n hn S hS hAb anchor B β D u hD).val i.1 z=
    (P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G
      zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D s hD)).val i z+
    (P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G
      zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D t hD)).val i z
  rw [P043RotationRestrictedCore.restrict_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw _ i z hz,P043RotationRestrictedCore.restrict_read x d S hS hAb anchor
    (𝓡 4) C cover G zeroLaw addLaw orbitLaw _ i z hz,
    oldCore_add_of x d n hn S hS hAb anchor B β D s t u hD h]
  rfl

p043_full_data_linearity_observe "outgoing_column_038"
theorem core_smul_of (c : ℝ) (h : ∀i z,t.value i z=c•s.value i z) : letI := CS;
    core x d n hn S hS hAb anchor B D26 β D t hD=
      c•core x d n hn S hS hAb anchor B D26 β D s hD := by
  letI := CS
  apply NativeCompactCore.ext_on
  intro i z hz
  change (P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D t hD)).val i z=_
  rw [P043RotationRestrictedCore.restrict_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw _ i z hz]
  change (oldCore x d n hn S hS hAb anchor B β D t hD).val i.1 z=
    c•(P043RotationRestrictedCore.restrict x d S hS hAb anchor (𝓡 4) C cover G
      zeroLaw addLaw orbitLaw (oldCore x d n hn S hS hAb anchor B β D s hD)).val i z
  rw [P043RotationRestrictedCore.restrict_read x d S hS hAb anchor (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw _ i z hz,oldCore_smul_of x d n hn S hS hAb anchor B β D s t hD c h]
  rfl

#print axioms core_add_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingInverse

end
end SourceAssemblyPart4

/-! Original helper P043RotationCompactToOutgoingLinear; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29

section
p043_full_data_linearity_observe "outgoing_core_add_whole_private"
private def p043OutgoingWholeCoreAddProof (s t : Core) :=
  show (_ : Prop) from
    P043RotationOutgoingInverse.core_add_of x d n hn S hS hAb anchor w.B D26 w.Q.D7.charts.beta QF
      (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s)
      (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR t)
      (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR (s+t))
      (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z)
      (P043RotationCompactToOriginal.fullData_add x d n S hS hAb anchor hn w pos hR s t)

p043_full_data_linearity_observe "outgoing_column_039"
theorem core_add : p043_full_data_whole_type% (@p043OutgoingWholeCoreAddProof.{u}) :=
  @p043OutgoingWholeCoreAddProof.{u}

p043_full_data_linearity_observe "outgoing_core_add_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OutgoingWholeCoreAddProof
  let aliasInfo ← Lean.getConstInfo ``core_add
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Outgoing core addition public law must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Outgoing core addition law changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Outgoing core addition law value is not the unapplied private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "s", "t"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Outgoing core addition law has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Outgoing core addition law changed its original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Outgoing core addition law changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let mut result := rest.consumeMData
  for _ in [:16] do
    if let .letE _ _ value body _ := result then
      result := (body.instantiate1 value).consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Outgoing core addition law is not the complete original equality"
  pure ()

p043_full_data_linearity_observe "outgoing_core_add_original_full_forall_readback"
#check (@core_add.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor)
      (s t : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29),
      core x d n S hS hAb anchor hn w pos hR D26 (s+t)=
        core x d n S hS hAb anchor hn w pos hR D26 s+
          core x d n S hS hAb anchor hn w pos hR D26 t)
#print axioms p043OutgoingWholeCoreAddProof
#print axioms core_add
end

/- Match the exact original SelectedCore scalar action used by the qualified source supplier. -/
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

section
p043_full_data_linearity_observe "outgoing_core_smul_whole_private"
private def p043OutgoingWholeCoreSMulProof (c : ℝ) (s : Core) :=
  show (_ : Prop) from
    P043RotationOutgoingInverse.core_smul_of x d n hn S hS hAb anchor w.B D26 w.Q.D7.charts.beta QF
    (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s)
    (P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR (c•s))
    (fun A z=>(D).D29.ordinary.caps_prescribed.2 A z) c
    (P043RotationCompactToOriginal.fullData_smul x d n S hS hAb anchor hn w pos hR c s)

p043_full_data_linearity_observe "outgoing_column_040"
theorem core_smul : p043_full_data_whole_type% (@p043OutgoingWholeCoreSMulProof.{u}) :=
  @p043OutgoingWholeCoreSMulProof.{u}

p043_full_data_linearity_observe "outgoing_core_smul_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OutgoingWholeCoreSMulProof
  let aliasInfo ← Lean.getConstInfo ``core_smul
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Outgoing core scalar multiplication public law must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Outgoing core scalar multiplication law changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Outgoing core scalar multiplication law value is not the unapplied private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "c", "s"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Outgoing core scalar multiplication law has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Outgoing core scalar multiplication law changed its original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Outgoing core scalar multiplication law changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let mut result := rest.consumeMData
  for _ in [:16] do
    if let .letE _ _ value body _ := result then
      result := (body.instantiate1 value).consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Outgoing core scalar multiplication law is not the complete original equality"
  pure ()

p043_full_data_linearity_observe "outgoing_core_smul_original_full_forall_readback"
#check (@core_smul.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor)
      (c : ℝ)
      (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29),
      core x d n S hS hAb anchor hn w pos hR D26 (c•s)=
        c•core x d n S hS hAb anchor hn w pos hR D26 s)
#print axioms p043OutgoingWholeCoreSMulProof
#print axioms core_smul
end

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart5

end P043SourceLocalInverseAssemblyPart3

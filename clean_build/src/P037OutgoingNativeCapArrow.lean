import P037OutgoingOriginalCapPointMap

/-! Genuine changes between two original normalized outgoing cap charts
over the same full-native cap point. The map is built from the actual
native inverse charts and both original 950 gauges. Its derived original
deck exponent is zero on this particular chart overlap, proved from the
native point equality on an open neighbourhood, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeCapArrows
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809
open Geometry.GG02.Reentry983 Geometry.GG02.NormalizedFamily809
open Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037OutgoingAtlas P037OutgoingOriginalCap
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "U" => nativeAuxCapInterior x d n
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)

/-- The unchanged normalized source domain parametrizes its true own-native
cap point. No branched coarse inverse is involved. -/
def outgoingParameter (q : actual962FullPiece x d n) :
    PartialDiffeomorph (𝓡 4) K E4 U ∞ := by
  let f := (toRawCoordinates x d n hn S q).toDiffeomorph.toPartialDiffeomorph.trans
    (capChart x d n hn (capIndex x d n q)).symm
  let e := f.toOpenPartialHomeomorph.restrOpen
    (outgoing809NormalizedChart x d n S hn q).domain
    (outgoing809NormalizedChart x d n S hn q).domain_open
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := f.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := f.contMDiffOn_invFun.mono inter_subset_left }

theorem outgoingParameter_source (q : actual962FullPiece x d n) :
    (outgoingParameter x d n hn S q).source =
      (outgoing809NormalizedChart x d n S hn q).domain := by
  ext z
  change ((z∈univ ∧ toRawCoordinates x d n hn S q z∈
    (capChart x d n hn (capIndex x d n q)).target) ∧
    z∈(outgoing809NormalizedChart x d n S hn q).domain) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨⟨mem_univ _,normalized_mem_cap_target x d n hn S q z h⟩,h⟩⟩

theorem outgoingParameter_value (q : actual962FullPiece x d n) (z : E4) :
    outgoingParameter x d n hn S q z =
      (capChart x d n hn (capIndex x d n q)).symm (toRawCoordinates x d n hn S q z) := rfl

theorem outgoingParameter_point (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) :
    outgoingParameter x d n hn S q z=normalizedPoint x d n hn S q z hz := by
  apply Subtype.ext
  exact raw_cap_inverse_value x d n hn S q _ hz.1

theorem outgoingParameter_physical (q : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoing809NormalizedChart x d n S hn q).domain) :
    (outgoingParameter x d n hn S q z).val =
      P026GG28CapGlobalOutgoing.physicalLift x d n S hn q z :=
  raw_cap_inverse_value x d n hn S q _ hz.1

def outgoingChange (q r : actual962FullPiece x d n) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
  (outgoingParameter x d n hn S q).trans (outgoingParameter x d n hn S r).symm

theorem outgoingChange_source (q r : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoingChange x d n hn S q r).source) :
    z∈(outgoing809NormalizedChart x d n S hn q).domain := by
  rw [←outgoingParameter_source]
  exact hz.1

theorem outgoingChange_target (q r : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoingChange x d n hn S q r).target) :
    z∈(outgoing809NormalizedChart x d n S hn r).domain := by
  rw [←outgoingParameter_source]
  exact hz.1

theorem outgoingChange_native (q r : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoingChange x d n hn S q r).source) :
    outgoingParameter x d n hn S r (outgoingChange x d n hn S q r z)=
      outgoingParameter x d n hn S q z :=
  (outgoingParameter x d n hn S r).right_inv hz.2

/-- A real full original-family arrow; its coefficient is derived by the
unchanged original family, rather than assigning a deck label by hand. -/
def outgoingArrow (β : ℝ) (q r : actual962FullPiece x d n) :
    P026FullBundle.Arrow x d n S hn β (Sum.inl q) (Sum.inl r) where
  base := (outgoingChange x d n hn S q r).toOpenPartialHomeomorph
  smooth := contMDiffOn_iff_contDiffOn.mp (outgoingChange x d n hn S q r).contMDiffOn
  smooth_inverse := contMDiffOn_iff_contDiffOn.mp (outgoingChange x d n hn S q r).symm.contMDiffOn
  source := fun _ hz => outgoingChange_source x d n hn S q r _ hz
  target := fun _ hz => outgoingChange_target x d n hn S q r _ hz
  projection := by
    intro z hz
    have hq := outgoingChange_source x d n hn S q r z hz
    have hr := outgoingChange_target x d n hn S q r _
      ((outgoingChange x d n hn S q r).map_source hz)
    change (outgoing809NormalizedChart x d n S hn r).projection
      (outgoingChange x d n hn S q r z)=(outgoing809NormalizedChart x d n S hn q).projection z
    rw [normalizedPoint_original_projection x d n hn S r _ hr,
      normalizedPoint_original_projection x d n hn S q z hq]
    have he := outgoingChange_native x d n hn S q r z hz
    rw [outgoingParameter_point x d n hn S r _ hr,
      outgoingParameter_point x d n hn S q z hq] at he
    exact congrArg (fun v : U => Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
      ⟨(capBranchedProjection x d n v.val).val,v.property⟩) he

theorem outgoingArrow_index_zero (β : ℝ) (q r : actual962FullPiece x d n)
    (z : E4) (hz : z∈(outgoingArrow x d n hn S β q r).base.source) :
    (outgoingArrow x d n hn S β q r).outgoing.index z=0 := by
  refine ((outgoingArrow x d n hn S β q r).outgoing.index_unique z hz 0 ?_).trans ?_
  swap
  · simp only [Nat.cast_zero]
  filter_upwards [(outgoingChange x d n hn S q r).open_source.mem_nhds hz] with v hv
  have hq := outgoingChange_source x d n hn S q r v hv
  have hr := outgoingChange_target x d n hn S q r _
    ((outgoingChange x d n hn S q r).map_source hv)
  have he := congrArg Subtype.val (outgoingChange_native x d n hn S q r v hv)
  rw [outgoingParameter_physical x d n hn S r _ hr,
    outgoingParameter_physical x d n hn S q v hq] at he
  simpa only [P026FullBundle.Arrow.outgoing, outgoingArrow,
    Function.iterate_zero_apply, PartialDiffeomorph.toOpenPartialHomeomorph,
    OpenPartialHomeomorph.coe_mk, PartialHomeomorph.coe_mk] using he

theorem outgoingArrow_model_identity (anchor : Circle) (β : ℝ)
    (q r : actual962FullPiece x d n) (z : E4)
    (hz : z∈(outgoingArrow x d n hn S β q r).base.source) :
    P026FullModelPieces.outgoing anchor (outgoingArrow x d n hn S β q r) z=
      LinearIsometryEquiv.refl ℝ AdjointModel := by
  rw [P026FullModelPieces.outgoing,outgoingArrow_index_zero x d n hn S β q r z hz,
    P026FullModelPieces.capAction_zero]

#print axioms outgoingArrow
#print axioms outgoingArrow_index_zero
#print axioms outgoingArrow_model_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeCapArrows

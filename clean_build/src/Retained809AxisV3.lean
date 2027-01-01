import Retained809ProjectorV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical GG02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open SourceActualTwoCapShrunkCover
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C

open SourceNormalDeckAlgebra
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306



open SourceActualTwoCapDivisor001
open GG13 GG13CoverNative GG17
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

theorem retained809_original_axis (r:retained949Domain x d n S p) :
 retained949Map x d n S p r∈actualTwoCapDivisor x d S.completion ↔
 r.val 2=0 ∧ r.val 3=0 := by
 let q:capAttachmentOriginalPiece x d S.completion:=⟨F r.val,r.property.2⟩
 change rightInclusion (actualTwoCapOverlap x d S.completion) q∈actualTwoCapDivisor x d S.completion ↔ _
 rw [actualTwoCapDivisor_original_readback]
 change (S.atlas.charts p).chart.chart (normalUniformizingCoordinates n r.val)∈_ ↔ _
 rw [(S.atlas.charts p).chart.surface_iff _ r.property.1,←GG13.normalProjection_eq_zero_iff,
  GG13.normalProjection_normalUniformizingCoordinates,GG13.actualNormalCover_eq_zero_iff,GG13.normalProjection_eq_zero_iff]


#print axioms retained809_original_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809

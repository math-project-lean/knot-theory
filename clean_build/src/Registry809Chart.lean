import Registry809GlobalProjection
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
open GG01 GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GG02
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C

open SourceNormalDeckAlgebra
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809


def retained949Chart (b:retained949Domain x d n S p) :
 Native949ChartData (ActualTwoCapAttachment x d S.completion) where
 domain:=retained949Domain x d n S p
 domain_open:=retained949Domain_open x d n S p
 projection:=retained949Projection x d n S p b
 projection_continuous:=native949_extend_continuous _ b (retained949_map_cont x d n S p)
 projection_open:=native949_extend_open _ b (retained949_map_open x d n hn S p)
 order:=n
 order_pos:=hn
 deck:=fun a=>retained949Deck n a
 deck_mem:=retained949_deck_mem x d n S p
 deck_zero:=fun z _=>retained949_deck_zero n z
 deck_add:=fun a c z _=>retained949_deck_add n hn a c z
 deck_projection:=retained949_deck_projection x d n S p b
 projection_fibres:=retained949_projection_fibres x d n hn S p b
 deck_smooth:=fun a=>(retained949Deck n a).contDiff.contDiffOn
 deckDerivative:=fun a _=>retained949Deck n a
 deckDerivative_eq:=fun a z hz=>
  ((retained949Deck n a).hasFDerivAt.hasFDerivWithinAt.fderivWithin
   ((retained949Domain_open x d n S p).uniqueDiffOn z hz)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809

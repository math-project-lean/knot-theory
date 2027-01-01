import Registry809Coverage
import Family809Embedding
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
open SourceActualTwoCapDivisor001 SourceActualTwoCapComplement
local notation "G" => S.completion
local notation "R" => capAttachmentOriginalPiece x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion
local notation "J" => rightInclusion (actualTwoCapOverlap x d S.completion)

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
/-- Literal ordinary retained chart, restricted to the original regular locus. -/
def retained949RegularCoordinate (q:R) : OpenPartialHomeomorph E4 X := by
 let := S.completion.ambientCharts
 let j := (chartAt E4 q).lift_openEmbedding
   (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G))
 exact j.symm.trans (OpenPartialHomeomorph.ofSet (actualTwoCapDivisor x d G)ᶜ
   (actualTwoCapComplementOpen x d G).isOpen)

def retained949RegularChart (q:R) : Native949ChartData X :=
 native949EmbeddingChart (retained949RegularCoordinate x d n S q)

theorem retained949_regular_target (q:R) :
 (retained949RegularCoordinate x d n S q).target ⊆ (actualTwoCapDivisor x d G)ᶜ := by
 intro y hy
 exact hy.1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809

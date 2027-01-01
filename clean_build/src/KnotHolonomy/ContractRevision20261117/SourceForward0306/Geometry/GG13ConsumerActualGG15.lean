import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15DataConditional
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Actual production GG15 constructor: the formerly conditional Cartan input
is now supplied by GG13Data.ofActual from SAME original S/hS/hAb. -/
def GG15Data.ofActual (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ actualStrictTail S p) : GG15Data S hS p z :=
  GG15Data.fromProvedOriginalCartan S hS p z hz ((GG13Data.ofActual S hS hAb).strictTail_all_slots p)

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG15Data.ofActual

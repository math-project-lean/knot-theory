import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01Data

noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
universe u

/-- The actual C0 completion produces both full oriented ordinary transitions
from the literal construction. This is the canonical GP01 input to GP02. -/
def actualGP01 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : GP01Data x d S.completion :=
  buildGP01 x d S.completion

#print axioms actualGP01
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01

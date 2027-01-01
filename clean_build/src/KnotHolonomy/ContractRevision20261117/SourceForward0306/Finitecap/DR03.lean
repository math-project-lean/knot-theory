import P023DR03

universe uRaw36

/-!
# finitecap:DR03 / C0306-267

The complete original P023 contract and actual constructor. Historical DR03
helper declarations are retained without change through the explicitly
verified P023HistoricalDR03 role. The dependency replay and exact declaration
identity audit are part of the reproduction record, not an implicit native
override. No new DR02/P024/P029 theorem is a premise of this module.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Original named DR03Data: the complete fixed local comparison contract. -/
abbrev DR03Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :=
  P023DR03Contract x d n hn gphysical

/-- The original actual producer. All local geometry, form primitives,
cochain comparisons and naturality are constructed from the fixed parents. -/
def actualDR03Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    DR03Data x d n hn gphysical := actualP023DR03Data x d n hn gphysical

theorem actualDR03Data_exists (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    DR03Data x d n hn gphysical := actualDR03Data x d n hn gphysical

#check @DR03Data
#check @actualDR03Data
#print axioms actualDR03Data
#print axioms actualDR03Data_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306

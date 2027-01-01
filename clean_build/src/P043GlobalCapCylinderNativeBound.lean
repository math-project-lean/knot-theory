import P043GlobalIncomingCapCylinderIntegralBound
import P043GlobalOutgoingCapCylinderIntegralBound

/-! The same original native cap/cylinder integral bounds, re-exported after
independent incoming/outgoing point and integral checks. The physical maps,
channel data, namespaces and public conclusions remain in their leaf modules. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
#print axioms Incoming.forward_integral_bound
#print axioms Incoming.inverse_integral_bound
#print axioms Outgoing.forward_integral_bound
#print axioms Outgoing.inverse_integral_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CertifiedWindowFromPhysicalCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SignedGeneratorPhysicalPointRead
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] {F : Set Z} {g : Bool → C(V 4,Z)} (W : SignedCutWitness F g)
set_option linter.defProp false
noncomputable def SignedCutWitness.global_eq_in_seam_chart
    (a : Z → OpenPartialHomeomorph Z (V 4)) (ac : ∀ q,q ∈ (a q).source)
    (z : supportH 4 F) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z)
    := globalCapRead_on_signedCut a ac W.cf ⟨W.point,W.pt⟩ W.inj z pos g W.glue W.avoid W.neg
#print axioms SignedCutWitness.global_eq_in_seam_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

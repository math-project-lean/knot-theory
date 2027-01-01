import Incoming878Smoke
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

theorem inf878_ofReal_costs (P:ℝ→Prop) (ne:∃l,P l) :
 ENNReal.ofReal (sInf {l|P l}) = ⨅l:{t:ℝ//P t},ENNReal.ofReal l.val := by
 let :Nonempty {t:ℝ//P t}:=⟨⟨ne.choose,ne.choose_spec⟩⟩
 have eq:sInf {l|P l} = ⨅l:{t:ℝ//P t},l.val := by
  change sInf _ = sInf _
  congr 1
  ext t
  simp
 rw [eq,ENNReal.ofReal_iInf]
#print axioms inf878_ofReal_costs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

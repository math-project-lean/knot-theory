import Selected1020AllPairs
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1021
universe u v
variable {X:Type u} {Y:Type v} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
theorem literal1021_dense_restriction {R U:Set X} (dense:Dense R) (op:IsOpen U)
 {f g:X→Y} (cf:ContinuousOn f U) (cg:ContinuousOn g U)
 (literal:∀x∈U,x∈R→f x=g x):EqOn f g U:=by
 have den:Dense ((Subtype.val:U→X) ⁻¹' R):=dense.preimage op.isOpenEmbedding_subtypeVal.isOpenMap
 have eq:EqOn (fun x:U=>f x.val) (fun x:U=>g x.val) ((Subtype.val:U→X) ⁻¹' R):=
  fun x hx=>literal x.val x.property hx
 have closed:=eq.closure (continuousOn_iff_continuous_domRestrict.mp cf)
   (continuousOn_iff_continuous_domRestrict.mp cg)
 intro x hx
 exact closed (by rw [den.closure_eq];trivial : (⟨x,hx⟩:U)∈closure ((Subtype.val:U→X) ⁻¹' R))
#print axioms literal1021_dense_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1021

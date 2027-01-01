import Field809ReadbackTransport
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u v
variable {X:Type u} [TopologicalSpace X] {M:Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]


/-- The actual regular-overlap change obtained via any two full Xreg readbacks;
the geometric caller supplies these data from the same chosen atlas charts. -/
theorem true_regular_pair822
 (C D:Native949ChartData X) (ι:M→X) (inject:Function.Injective ι)
 (P Q:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) M ∞) (z w:Model 4)
 (hz:z∈C.domain) (hw:w∈D.domain) (hp:z∈P.source)(hq:w∈Q.source)
 (hP:∀t∈P.source,t∈C.domain→ι (P t)=C.projection t)
 (hQ:∀t∈Q.source,t∈D.domain→ι (Q t)=D.projection t)
 (same:C.projection z=D.projection w) :
 ∃R:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) (Model 4) ∞,
 z∈R.source ∧ R z=w ∧ w∈R.target ∧ R.symm w=z ∧
 ∃V:Set (Model 4), IsOpen V ∧ z∈V ∧ V⊆R.source ∧
 ∀v∈V,v∈C.domain ∧ R v∈D.domain ∧
 C.projection v=D.projection (R v) :=by
 have meet:P z=Q w:=inject ((hP z hp hz).trans (same.trans (hQ w hq hw).symm))
 let R:=P.trans Q.symm
 have hs:z∈R.source:=by
   refine ⟨hp,?_⟩
   change P z∈Q.target
   rw [meet]
   exact Q.toOpenPartialHomeomorph.map_source hq
 have hc:R z=w:=by
   change Q.symm (P z)=w
   rw [meet]
   exact Q.toOpenPartialHomeomorph.left_inv hq
 have ht:w∈R.target:=hc ▸ R.toOpenPartialHomeomorph.map_source hs
 have hi:R.symm w=z:=hc ▸ R.toOpenPartialHomeomorph.left_inv hs
 let V: Set (Model 4) := C.domain ∩ (R.source ∩ R ⁻¹' D.domain)
 have op:IsOpen V:=C.domain_open.inter
   (R.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage R.toOpenPartialHomeomorph.open_source D.domain_open)
 refine ⟨R,hs,hc,ht,hi,V,op,⟨hz,hs,?_⟩,fun v hv=>hv.2.1,?_⟩
 · change R z∈D.domain
   rw [hc]
   exact hw
 · intro v hv
   have hpv:v∈P.source:=hv.2.1.1
   have htv:P v∈Q.target:=hv.2.1.2
   have hqv:R v∈Q.source:=Q.toOpenPartialHomeomorph.map_target htv
   have eq:Q (R v)=P v:=Q.toOpenPartialHomeomorph.right_inv htv
   exact ⟨hv.1,hv.2.2,(hP v hpv hv.1).symm.trans ((congrArg ι eq).symm.trans (hQ (R v) hqv hv.2.2))⟩

#print axioms true_regular_pair822
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809

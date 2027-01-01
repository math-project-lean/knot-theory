import OutgoingField809Piece
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u v
variable {X:Type u} [TopologicalSpace X] {M:Type v} [TopologicalSpace M] [ChartedSpace (Model 4) M]

theorem native809_readback_transport
 (C D:Native949ChartData X) (e:Model 4≃L[ℝ]Model 4) (ι:M→X)
 (maps:MapsTo e D.domain C.domain)
 (projection:∀t∈D.domain,D.projection t=C.projection (e t))
 (P:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) M ∞)
 (read:∀t∈P.source,t∈C.domain→ι (P t)=C.projection t)
 (z:Model 4) (hz:e z∈P.source):
 ∃Q:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) M ∞,
 z∈Q.source ∧ ∀t∈Q.source,t∈D.domain→ι (Q t)=D.projection t:=by
 let E:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) (Model 4) ∞:=
  { e.toHomeomorph.toOpenPartialHomeomorph with
    contMDiffOn_toFun:=contMDiffOn_iff_contDiffOn.mpr e.contDiff.contDiffOn
    contMDiffOn_invFun:=contMDiffOn_iff_contDiffOn.mpr e.symm.contDiff.contDiffOn }
 refine ⟨E.trans P,⟨mem_univ z,hz⟩,?_⟩
 intro t ht hd
 exact (read (e t) ht.2 (maps hd)).trans (projection t hd).symm
#print axioms native809_readback_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809

import Gate888
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03

theorem open888_synchronized (P : OpenPartialHomeomorph (Coord 4) (Coord 4))
    (c : Coord 4) (hc : c ∈ P.source) (V N : Set (Coord 4))
    (ov : IsOpen V) (cv : c ∈ V) (oN : IsOpen N) (pn : P c ∈ N) :
    ∃ A : Set (Coord 4),IsOpen A ∧ c ∈ A ∧ A ⊆ V ∩ P.source ∧ MapsTo P A N := by
  have near : (V ∩ P.source) ∩ P ⁻¹' N ∈ 𝓝 c :=
    inter_mem ((ov.inter P.open_source).mem_nhds ⟨cv,hc⟩)
      ((P.continuousAt hc).preimage_mem_nhds (oN.mem_nhds pn))
  obtain ⟨A,sub,oa,ca⟩ := mem_nhds_iff.mp near
  exact ⟨A,oa,ca,fun y hy => (sub hy).1,fun y hy => (sub hy).2⟩
#print axioms open888_synchronized
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

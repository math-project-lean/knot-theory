import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1026
open GG07Reentry998
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι:Type v} {M:Type w} {domain:ι→Set E} {projection:ι→E→M}

def reference1026Change (A B:Native950Arrow domain projection)
 (same:A.sourceChart=B.sourceChart):Native950Arrow domain projection:=A.inverse.compose B same

theorem reference1026_change_mem (A B:Native950Arrow domain projection)
 (same:A.sourceChart=B.sourceChart) (x:E) (hx:x∈A.map.source) (hy:x∈B.map.source):
 A.map x∈(reference1026Change A B same).map.source:=by
 refine ⟨A.map.map_source hx,?_⟩
 change A.map.symm (A.map x)∈B.map.source
 rw [A.map.left_inv hx]
 exact hy

theorem reference1026_change_apply (A B:Native950Arrow domain projection)
 (same:A.sourceChart=B.sourceChart) (x:E) (hx:x∈A.map.source):
 (reference1026Change A B same).map (A.map x)=B.map x:=by
 change B.map (A.map.symm (A.map x))=B.map x
 rw [A.map.left_inv hx]

/-- A direct third dictionary is built from the first and third reference
parameterizations, independently of the two-step transition. The middle
reference inverse cancels, with its actual source membership proved. -/
theorem reference1026_literal_triple (A B C:Native950Arrow domain projection)
 (ab:A.sourceChart=B.sourceChart) (ac:A.sourceChart=C.sourceChart)
 (x:E) (ha:x∈A.map.source) (hb:x∈B.map.source):
 (reference1026Change B C (ab.symm.trans ac)).map
   ((reference1026Change A B ab).map (A.map x))=
 (reference1026Change A C ac).map (A.map x):=by
 rw [reference1026_change_apply A B ab x ha,
   reference1026_change_apply B C (ab.symm.trans ac) x hb,
   reference1026_change_apply A C ac x ha]
#print axioms reference1026Change
#print axioms reference1026_literal_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1026

import Orientation896
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
/-- This consumes actual smoothness from the four-physical-distance packet.
The regular-set density and its orientation sign remain explicit obligations. -/
theorem registered896_packet_orientation
    {M:Type*} [TopologicalSpace M]
    (j:OpenPartialHomeomorph (Coord 4) M) (div:Set M)
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (F G:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) (u:Coord 4)
    (packet:Four890PhysicalCoordinates j div P F G A u)
    (dense:A⊆closure {y | y∈A ∧ j (P y)∉div})
    (positive:∀y∈A,j (P y)∉div→0<(fderiv ℝ P y).det) :
    ContinuousOn (fun y=>(fderiv ℝ P y).det) A ∧
    (∀y∈A,(fderiv ℝ P.symm (P y)).det*(fderiv ℝ P y).det=1) ∧
    (∀y∈A,0<(fderiv ℝ P y).det ∧ 0<(fderiv ℝ P.symm (P y)).det) :=by
  obtain ⟨oa,_,sub,fw,bw,_⟩:=packet
  refine ⟨coordinate896_det_continuous P A oa fw,
    coordinate896_det_inverse P A oa sub fw bw,?_⟩
  exact coordinate896_orientation_closure P A _ oa sub fw bw
    (fun _ h=>h.1) dense (fun y h=>positive y h.1 h.2)
#print axioms registered896_packet_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

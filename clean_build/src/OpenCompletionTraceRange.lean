import WholeNeighborhoodSensorEmbedding
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
theorem open_trace_range_of_compact_sensors {P:Type u} {Z:Type v} {R:Type w}
    [TopologicalSpace P] [TopologicalSpace Z] [T2Space Z] (T:P→Z) (cT:Continuous T)
    (i:R→Z) (di:DenseRange i)
    (supp:∀y:P,∃(φ:Z→ℝ) (C:Set P),Continuous φ ∧ φ (T y)=0 ∧ IsCompact C ∧
      ∀r:R,φ (i r)<1 → i r∈T '' C): IsOpen (range T) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨y,rfl⟩
  obtain ⟨φ,C,cf,z,compact,s⟩:=supp y
  let V:=φ ⁻¹' Iio 1
  have oV:IsOpen V:=isOpen_Iio.preimage cf
  have sub:V⊆T '' C:=by
    intro p vp
    by_contra outside
    have openDiff:=oV.inter (compact.image cT).isClosed.isOpen_compl
    obtain ⟨r,rv,nr⟩:=di.exists_mem_open openDiff ⟨p,vp,outside⟩
    exact nr (s r rv)
  exact ⟨V,sub.trans (image_subset_range _ _),oV,show φ (T y)<1 by rw [z];norm_num⟩
#print axioms open_trace_range_of_compact_sensors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

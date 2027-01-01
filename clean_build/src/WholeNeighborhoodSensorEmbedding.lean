import ClosedCompactTraceEmbedding
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
theorem embedding_of_whole_neighborhood_sensors {P:Type u} {Z:Type v} [TopologicalSpace P]
    [TopologicalSpace Z] (T:P→Z) (ct:Continuous T) (it:Injective T)
    (sep:∀ y:P,∀U:Set P,IsOpen U → y∈U → ∃ φ:Z→ℝ,Continuous φ ∧ φ (T y)=0 ∧ ∀z∉U,φ (T z)=1):
    IsEmbedding T := by
  constructor
  · apply isInducing_iff_nhds.mpr
    intro y
    apply le_antisymm
    · exact (map_le_iff_le_comap.mp (ct.continuousAt : Tendsto T (𝓝 y) (𝓝 (T y))))
    · intro V hV
      obtain ⟨U,sub,oU,uy⟩:=mem_nhds_iff.mp hV
      obtain ⟨φ,cφ,zero,one⟩:=sep y U oU uy
      have tv:φ ⁻¹' Iio 1 ∈ 𝓝 (T y) := (isOpen_Iio.preimage cφ).mem_nhds (show φ (T y)<1 by rw [zero];norm_num)
      filter_upwards [preimage_mem_comap tv] with q hq
      apply sub
      by_contra notin
      change φ (T q)<1 at hq
      rw [one q notin] at hq
      exact (lt_irrefl _ hq)
  · exact it
#print axioms embedding_of_whole_neighborhood_sensors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

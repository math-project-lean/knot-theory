import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
set_option autoImplicit false
open Set Topology
universe u v
namespace GC10Shared1082
structure OpenCover (X:Type u) [TopologicalSpace X] (F:Set X) (ι:Type v) where
 region:ι→Set X
 region_open:∀i,IsOpen (region i)
 covers:F⊆⋃i,region i

theorem local_compact_refinement {X:Type u} [TopologicalSpace X] [T2Space X]
 [LocallyCompactSpace X] {F:Set X} {ι:Type v} (C:OpenCover X F ι)
 (x:X) (hx:x∈F):∃i,∃K:Set X,IsCompact K ∧ x∈interior K ∧ K⊆C.region i :=by
 obtain ⟨i,hi⟩:=mem_iUnion.mp (C.covers hx)
 obtain ⟨K,kc,ki,kd⟩:=exists_compact_between (isCompact_singleton (x:=x))
  (C.region_open i) (singleton_subset_iff.mpr hi)
 exact ⟨i,K,kc,ki (mem_singleton x),kd⟩
#print axioms local_compact_refinement
end GC10Shared1082

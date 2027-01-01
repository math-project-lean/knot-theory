import Incoming717OrbitEMetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {M B : Type*} [TM : TopologicalSpace M] [TB : TopologicalSpace B]
theorem projectedBalls_topology_eq (f : M→B) (q : IsQuotientMap f) (op : IsOpenMap f)
    (E : EMetricSpace M) (D : EMetricSpace B)
    (same : E.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=TM)
    (balls : ∀ a r,f '' {b | E.edist a b<r}={y | D.edist (f a) y<r}) :
    D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=TB := by
  have openball (a : M) (r : ENNReal) : IsOpen {b | E.edist a b<r} := by
    have oe : @IsOpen M E.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace {b | E.edist a b<r} := by
      let : EMetricSpace M := E
      let : TopologicalSpace M := E.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
    exact same ▸ oe
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hu
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨a,rfl⟩ := q.surjective y
    obtain ⟨r,hr,sub⟩ := (@EMetric.isOpen_iff B U D.toPseudoEMetricSpace).mp hu (f a) hy
    refine ⟨f '' {b | E.edist a b<r},?_,op _ (openball a r),?_⟩
    · rw [balls]
      intro z hz
      apply sub
      change D.edist z (f a)<r
      rw [D.edist_comm]
      exact hz
    · refine ⟨a,?_,rfl⟩
      change E.edist a a<r
      simpa only [E.edist_self] using hr
  · intro hu
    apply (@EMetric.isOpen_iff B U D.toPseudoEMetricSpace).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := q.surjective y
    have oe : @IsOpen M E.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace (f ⁻¹' U) :=
      same.symm ▸ (hu.preimage q.continuous)
    obtain ⟨r,hr,sub⟩ := (@EMetric.isOpen_iff M (f ⁻¹' U) E.toPseudoEMetricSpace).mp oe a hy
    refine ⟨r,hr,?_⟩
    intro z hz
    have mem : z∈f '' {b | E.edist a b<r} := by
      rw [balls]
      change D.edist (f a) z<r
      rw [D.edist_comm]
      exact hz
    obtain ⟨b,hb,rfl⟩ := mem
    apply sub
    change E.edist b a<r
    rw [E.edist_comm]
    exact hb
#print axioms projectedBalls_topology_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

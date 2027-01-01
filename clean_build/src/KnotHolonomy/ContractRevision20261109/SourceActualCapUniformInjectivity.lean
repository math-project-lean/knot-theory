import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorInjectivity

/-!
A positive common normal radius is derived for the SAME relative cap map.
The proof uses compactness of the unchanged surface topology and actual
cross-fiber good pairs; no metric, framing, injectivity, or radius is supplied
as additional cap data.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapUniformInjectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRelativeNormalMap SourceActualCapInteriorInjectivity

/-- Compactness of the actual base supplies one closed fiber ball inside an
open neighborhood of its full zero section. No auxiliary base metric is used. -/
theorem compact_base_uniform_closed_radius
    {A E : Type*} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup E] (G : Set (A × E)) (hG : IsOpen G)
    (h0 : ∀ a : A, (a,0)∈G) :
    ∃ r : ℝ, 0<r ∧ ∀ (a : A) (z : E), ‖z‖≤r → (a,z)∈G := by
  classical
  choose U V hU hV ha hz hsub using fun a => isOpen_prod_iff.mp hG a 0 (h0 a)
  choose r hr hball using fun a => Metric.mem_nhds_iff.mp ((hV a).mem_nhds (hz a))
  obtain ⟨s,hs⟩ := (isCompact_univ : IsCompact (univ : Set A)).elim_finite_subcover U hU (by
    intro a _
    exact mem_iUnion.mpr ⟨a,ha a⟩)
  have hfinite : ∀ t : Finset A, ∃ e : ℝ, 0<e ∧ ∀ a∈t, e≤r a := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert b t hb ih =>
      obtain ⟨e,he,hle⟩ := ih
      refine ⟨min e (r b),lt_min he (hr b),?_⟩
      intro a hat
      rcases Finset.mem_insert.mp hat with hab|hat
      · subst a
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle a hat)
  obtain ⟨e,he,hle⟩ := hfinite s
  refine ⟨e/2,half_pos he,?_⟩
  intro a z hzn
  obtain ⟨b,hb,hUa⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  apply hsub b ⟨hUa,?_⟩
  apply hball b
  change dist z 0<r b
  rw [dist_zero_right]
  exact hzn.trans_lt ((half_lt_self he).trans_le (hle b hb))

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapNormalSource := CapSurface x × (ℝ × ℝ)

def capZeroInjectiveNeighborhood (p : CapSurface x) : Set (CapNormalSource x) :=
  (capRelativeNormalMap_zero_locally_injective x d p).choose

theorem capZeroInjectiveNeighborhood_isOpen (p : CapSurface x) :
    IsOpen (capZeroInjectiveNeighborhood x d p) :=
  (capRelativeNormalMap_zero_locally_injective x d p).choose_spec.1

theorem capZeroInjectiveNeighborhood_mem (p : CapSurface x) :
    (p,0)∈capZeroInjectiveNeighborhood x d p :=
  (capRelativeNormalMap_zero_locally_injective x d p).choose_spec.2.1

theorem capZeroInjectiveNeighborhood_injOn (p : CapSurface x) :
    InjOn (fun q : CapNormalSource x => capRelativeNormalMap x d q.1 q.2)
      (capZeroInjectiveNeighborhood x d p) :=
  (capRelativeNormalMap_zero_locally_injective x d p).choose_spec.2.2

def capGoodNormalPairs : Set (CapNormalSource x × CapNormalSource x) :=
  {pq | capRelativeNormalMap x d pq.1.1 pq.1.2 ≠ capRelativeNormalMap x d pq.2.1 pq.2.2} ∪
    ⋃ p : CapSurface x, capZeroInjectiveNeighborhood x d p ×ˢ capZeroInjectiveNeighborhood x d p

theorem capGoodNormalPairs_isOpen : IsOpen (capGoodNormalPairs x d) :=
  (isOpen_ne_fun ((capRelativeNormalMap_smooth x d).continuous.comp continuous_fst)
    ((capRelativeNormalMap_smooth x d).continuous.comp continuous_snd)).union
      (isOpen_iUnion (fun p => (capZeroInjectiveNeighborhood_isOpen x d p).prod
        (capZeroInjectiveNeighborhood_isOpen x d p)))

theorem capGoodNormalPairs_zero (p q : CapSurface x) :
    ((p,0),(q,0))∈capGoodNormalPairs x d := by
  by_cases hpq : p=q
  · subst q
    exact Or.inr (mem_iUnion.mpr ⟨p,capZeroInjectiveNeighborhood_mem x d p,
      capZeroInjectiveNeighborhood_mem x d p⟩)
  · apply Or.inl
    intro he
    apply hpq
    apply (sourceCap x d).map.isEmbedding.injective
    simpa only [capRelativeNormalMap_axis] using he

theorem capGoodNormalPairs_equal_image (p q : CapNormalSource x)
    (hpq : (p,q)∈capGoodNormalPairs x d)
    (he : capRelativeNormalMap x d p.1 p.2=capRelativeNormalMap x d q.1 q.2) : p=q := by
  rcases hpq with hn|hi
  · exact False.elim (hn he)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hi
    exact capZeroInjectiveNeighborhood_injOn x d a ha.1 ha.2 he

def capClosedNormalDomain (r : ℝ) : Set (CapNormalSource x) := {q | ‖q.2‖≤r}

theorem capRelativeNormalMap_exists_uniform_injective_radius :
    ∃ r : ℝ, 0<r ∧
      InjOn (fun q : CapNormalSource x => capRelativeNormalMap x d q.1 q.2)
        (capClosedNormalDomain x r) := by
  let H : ((CapSurface x × CapSurface x) × ((ℝ × ℝ) × (ℝ × ℝ))) →
      CapNormalSource x × CapNormalSource x := fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have hH : Continuous H := by fun_prop
  obtain ⟨r,hr,hgood⟩ := compact_base_uniform_closed_radius
    (H ⁻¹' capGoodNormalPairs x d) ((capGoodNormalPairs_isOpen x d).preimage hH)
    (fun a => capGoodNormalPairs_zero x d a.1 a.2)
  refine ⟨r,hr,?_⟩
  intro p hp q hq he
  apply capGoodNormalPairs_equal_image x d p q _ he
  apply hgood (p.1,q.1) (p.2,q.2)
  rw [Prod.norm_mk]
  exact max_le hp hq

/-- The common radius is generated from x,d before any later analytic data. -/
def capInjectiveNormalRadius : ℝ :=
  (capRelativeNormalMap_exists_uniform_injective_radius x d).choose

theorem capInjectiveNormalRadius_pos : 0<capInjectiveNormalRadius x d :=
  (capRelativeNormalMap_exists_uniform_injective_radius x d).choose_spec.1

theorem capRelativeNormalMap_injOn_closed :
    InjOn (fun q : CapNormalSource x => capRelativeNormalMap x d q.1 q.2)
      (capClosedNormalDomain x (capInjectiveNormalRadius x d)) :=
  (capRelativeNormalMap_exists_uniform_injective_radius x d).choose_spec.2

#print axioms compact_base_uniform_closed_radius
#print axioms capRelativeNormalMap_exists_uniform_injective_radius
#print axioms capRelativeNormalMap_injOn_closed
end KnotHolonomy.ContractRevision20261109.SourceActualCapUniformInjectivity

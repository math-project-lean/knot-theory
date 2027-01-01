import KnotHolonomy.ContractRevision20261109.SourceActualCapUniformInjectivity

/-!
The SAME relative normal map has a common injective radius inside the actual
closed four-ball. Its entire divisor and ambient boundary are read back
exactly. A relative smooth inverse and native cyclic cover are separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapBallTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff SourceActualCapRelativeNormalMap
open SourceActualCapBoundaryInjectivity SourceActualCapUniformInjectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capBoundaryOneRegion : Set (CapSurface x) :=
  interior {p | capBoundaryWeight x d p=1}

theorem capBoundaryOneRegion_isOpen : IsOpen (capBoundaryOneRegion x d) := isOpen_interior

theorem capBoundaryOneRegion_one (p : CapSurface x) (hp : p∈capBoundaryOneRegion x d) :
    capBoundaryWeight x d p=1 := by
  exact (show p∈{q : CapSurface x | capBoundaryWeight x d q=1} from interior_subset hp)

theorem capBoundaryOneRegion_contains_boundary (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) : p∈capBoundaryOneRegion x d :=
  mem_interior_iff_mem_nhds.mpr (actualCapBoundaryCutoff_one x d p hp)

theorem capRelativeNormalMap_on_boundaryOneRegion (p : CapSurface x)
    (hp : p∈capBoundaryOneRegion x d) (z : ℝ × ℝ) :
    capRelativeNormalMap x d p z=capAlignedBoundaryGerm x d p z := by
  rw [capRelativeNormalMap,capBoundaryOneRegion_one x d p hp,one_smul]
  abel

theorem capBoundaryCoordinates_time_nonneg (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) : 0≤(capBoundaryCoordinates x d p).2 := by
  apply ((capBoundaryTube_pair_iff x d _ (capBoundaryCoordinates_source x d p hp)).mp _).2
  rw [capBoundaryCoordinates_value x d p hp]
  exact mem_range_self p

theorem capBoundaryCoordinates_time_zero_iff (p : CapSurface x)
    (hp : p∈capBoundaryRegion x d) :
    (capBoundaryCoordinates x d p).2=0 ↔ boundaryModel.IsBoundaryPoint p := by
  rw [←capBoundaryTube_sphere_iff x d _ (capBoundaryCoordinates_source x d p hp),
    capBoundaryCoordinates_value x d p hp,Metric.mem_sphere,dist_zero_right]
  exact (sourceCap x d).norm_eq_one_iff p

theorem capAlignedBoundaryGerm_in_ball (q : CapNormalSource x)
    (hq : q∈capBoundaryGermDomain x d) :
    capAlignedBoundaryGerm x d q.1 q.2∈Metric.closedBall (0 : E4) 1 := by
  rw [capAlignedBoundaryGerm_tube]
  exact (capBoundaryTube_ball_iff x d _ (capBoundaryGermDomain_tubeSource x d q hq)).mpr
    (capBoundaryCoordinates_time_nonneg x d q.1 hq.1)

theorem capAlignedBoundaryGerm_sphere_iff (q : CapNormalSource x)
    (hq : q∈capBoundaryGermDomain x d) :
    capAlignedBoundaryGerm x d q.1 q.2∈Metric.sphere (0 : E4) 1 ↔
      boundaryModel.IsBoundaryPoint q.1 := by
  rw [capAlignedBoundaryGerm_tube,
    capBoundaryTube_sphere_iff x d _ (capBoundaryGermDomain_tubeSource x d q hq)]
  exact capBoundaryCoordinates_time_zero_iff x d q.1 hq.1

/-- Boundary preservation is literal for the prescribed map, even before
restricting to the generated small normal radius. -/
theorem capRelativeNormalMap_boundary_sphere (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) (z : ℝ × ℝ) :
    capRelativeNormalMap x d p z∈Metric.sphere (0 : E4) 1 := by
  rw [(capRelativeNormalMap_boundary_germ x d p hp).self_of_nhds z,
    capAlignedBoundaryGerm_tube,
    (capBoundaryCoordinates_time_zero_iff x d p (capBoundaryRegion_contains_boundary x d p hp)).mpr hp,
    capBoundaryTube_time_zero]
  exact (KnotTubeMap.tubeMap d.representative
    ((capBoundaryCoordinates x d p).1.1,capBoundaryNormalTransition x d p z)).property

def capBallSafeNormalDomain : Set (CapNormalSource x) :=
  {q | capRelativeNormalMap x d q.1 q.2∈Metric.ball (0 : E4) 1} ∪
    ((capBoundaryOneRegion x d ×ˢ univ)∩capBoundaryGermDomain x d)

theorem capBallSafeNormalDomain_isOpen : IsOpen (capBallSafeNormalDomain x d) :=
  (Metric.isOpen_ball.preimage (capRelativeNormalMap_smooth x d).continuous).union
    (((capBoundaryOneRegion_isOpen x d).prod isOpen_univ).inter (capBoundaryGermDomain_isOpen x d))

theorem capBallSafeNormalDomain_zero (p : CapSurface x) :
    (p,0)∈capBallSafeNormalDomain x d := by
  rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint p with hp|hp
  · apply Or.inl
    change capRelativeNormalMap x d p 0∈Metric.ball (0 : E4) 1
    rw [capRelativeNormalMap_axis,Metric.mem_ball,dist_zero_right]
    exact ((sourceCap x d).norm_lt_one_iff p).mpr hp
  · exact Or.inr ⟨⟨capBoundaryOneRegion_contains_boundary x d p hp,mem_univ _⟩,
      capBoundaryGermDomain_zero x d p (capBoundaryRegion_contains_boundary x d p hp)⟩

theorem capBallSafeNormalDomain_ball (q : CapNormalSource x)
    (hq : q∈capBallSafeNormalDomain x d) :
    capRelativeNormalMap x d q.1 q.2∈Metric.closedBall (0 : E4) 1 := by
  rcases hq with hq|hq
  · exact Metric.ball_subset_closedBall hq
  · rw [capRelativeNormalMap_on_boundaryOneRegion x d q.1 hq.1.1 q.2]
    exact capAlignedBoundaryGerm_in_ball x d q hq.2

theorem capBallSafeNormalDomain_sphere_iff (q : CapNormalSource x)
    (hq : q∈capBallSafeNormalDomain x d) :
    capRelativeNormalMap x d q.1 q.2∈Metric.sphere (0 : E4) 1 ↔
      boundaryModel.IsBoundaryPoint q.1 := by
  rcases hq with hq|hq
  · constructor
    · intro hs
      have hl : ‖capRelativeNormalMap x d q.1 q.2‖<1 := by simpa using hq
      have he : ‖capRelativeNormalMap x d q.1 q.2‖=1 := by simpa using hs
      exact False.elim (by linarith)
    · intro hb
      exact capRelativeNormalMap_boundary_sphere x d q.1 hb q.2
  · rw [capRelativeNormalMap_on_boundaryOneRegion x d q.1 hq.1.1 q.2]
    exact capAlignedBoundaryGerm_sphere_iff x d q hq.2

theorem capRelativeNormalMap_exists_ball_radius :
    ∃ r : ℝ, 0<r ∧ ∀ p : CapSurface x, ∀ z : ℝ × ℝ,
      ‖z‖≤r → (p,z)∈capBallSafeNormalDomain x d :=
  compact_base_uniform_closed_radius (capBallSafeNormalDomain x d)
    (capBallSafeNormalDomain_isOpen x d) (capBallSafeNormalDomain_zero x d)

def capBallNormalRadius : ℝ :=
  min (capInjectiveNormalRadius x d) (capRelativeNormalMap_exists_ball_radius x d).choose

theorem capBallNormalRadius_pos : 0<capBallNormalRadius x d :=
  lt_min (capInjectiveNormalRadius_pos x d)
    (capRelativeNormalMap_exists_ball_radius x d).choose_spec.1

theorem capBallNormalRadius_safe (q : CapNormalSource x)
    (hq : q∈capClosedNormalDomain x (capBallNormalRadius x d)) :
    q∈capBallSafeNormalDomain x d :=
  (capRelativeNormalMap_exists_ball_radius x d).choose_spec.2 q.1 q.2
    (hq.trans (min_le_right _ _))

theorem capBallNormalRadius_injOn :
    InjOn (fun q : CapNormalSource x => capRelativeNormalMap x d q.1 q.2)
      (capClosedNormalDomain x (capBallNormalRadius x d)) := by
  apply (capRelativeNormalMap_injOn_closed x d).mono
  intro q hq
  change ‖q.2‖≤capBallNormalRadius x d at hq
  change ‖q.2‖≤capInjectiveNormalRadius x d
  exact hq.trans (min_le_left _ _)

theorem capBallNormalRadius_ball (q : CapNormalSource x)
    (hq : q∈capClosedNormalDomain x (capBallNormalRadius x d)) :
    capRelativeNormalMap x d q.1 q.2∈Metric.closedBall (0 : E4) 1 :=
  capBallSafeNormalDomain_ball x d q (capBallNormalRadius_safe x d q hq)

theorem capBallNormalRadius_sphere_iff (q : CapNormalSource x)
    (hq : q∈capClosedNormalDomain x (capBallNormalRadius x d)) :
    capRelativeNormalMap x d q.1 q.2∈Metric.sphere (0 : E4) 1 ↔
      boundaryModel.IsBoundaryPoint q.1 :=
  capBallSafeNormalDomain_sphere_iff x d q (capBallNormalRadius_safe x d q hq)

/-- The WHOLE original cap is exactly the zero-normal locus in this actual
tube. Cross-fiber injectivity excludes other divisor sheets. -/
theorem capBallNormalRadius_divisor_iff (q : CapNormalSource x)
    (hq : q∈capClosedNormalDomain x (capBallNormalRadius x d)) :
    capRelativeNormalMap x d q.1 q.2∈sourceCapDivisor x d ↔ q.2=0 := by
  constructor
  · rintro ⟨p,hp⟩
    have hp0 : (p,(0 : ℝ × ℝ))∈capClosedNormalDomain x (capBallNormalRadius x d) := by
      change ‖(0 : ℝ × ℝ)‖≤capBallNormalRadius x d
      simpa only [norm_zero] using le_of_lt (capBallNormalRadius_pos x d)
    have he := capBallNormalRadius_injOn x d hq hp0
      (hp.symm.trans (capRelativeNormalMap_axis x d p).symm)
    exact congrArg Prod.snd he
  · intro hz
    rw [hz,capRelativeNormalMap_axis]
    exact mem_range_self q.1

theorem capClosedNormalDomain_isCompact (r : ℝ) : IsCompact (capClosedNormalDomain x r) := by
  have he : capClosedNormalDomain x r=(univ : Set (CapSurface x)) ×ˢ Metric.closedBall (0 : ℝ × ℝ) r := by
    ext q
    simp [capClosedNormalDomain,Metric.mem_closedBall,dist_zero_right]
  rw [he]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

def capBallNormalTube : capClosedNormalDomain x (capBallNormalRadius x d) → ClosedBall4 :=
  fun q => ⟨capRelativeNormalMap x d q.val.1 q.val.2,capBallNormalRadius_ball x d q.val q.property⟩

theorem capBallNormalTube_continuous : Continuous (capBallNormalTube x d) :=
  ((capRelativeNormalMap_smooth x d).continuous.comp continuous_subtype_val).subtype_mk _

theorem capBallNormalTube_injective : Injective (capBallNormalTube x d) := by
  intro q r he
  apply Subtype.ext
  exact capBallNormalRadius_injOn x d q.property r.property (congrArg Subtype.val he)

theorem capBallNormalTube_isClosedEmbedding : IsClosedEmbedding (capBallNormalTube x d) := by
  letI : CompactSpace (capClosedNormalDomain x (capBallNormalRadius x d)) :=
    isCompact_iff_compactSpace.mp (capClosedNormalDomain_isCompact x (capBallNormalRadius x d))
  exact (capBallNormalTube_continuous x d).isClosedEmbedding (capBallNormalTube_injective x d)

#print axioms capBallNormalRadius_ball
#print axioms capBallNormalRadius_sphere_iff
#print axioms capBallNormalRadius_divisor_iff
#print axioms capBallNormalTube_isClosedEmbedding
end KnotHolonomy.ContractRevision20261109.SourceActualCapBallTube

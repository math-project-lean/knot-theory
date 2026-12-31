import KnotHolonomy.Family.KnotBoundaryTorus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The actual closed tube and compact topological exterior

The closed tube is the actual image of the proved closed radial domain.
The actual open tube's closure and frontier are derived, and its complement
is the actual compact exterior subset of S3. No manifold-with-boundary atlas
or preferred-longitude/linking identification is supplied as a hypothesis.

The actual torus source order (s,z) is (framed longitude, meridian). A future
bridge to a plane ordered (meridian, longitude) needs an explicit swap/sign
map, in addition to the separate preferred-longitude framing correction.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotExterior

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement

/-- The actual open radial domain is the product of the actual circle and open R2 disk. -/
theorem radialDomain_eq_prod_ball (r : ℝ) :
    radialDomain r = (univ : Set Circle) ×ˢ Metric.ball (0 : E2) r := by
  ext p
  simp [radialDomain, Metric.mem_ball, dist_zero_right]

/-- The actual closed radial domain is the product of the actual circle and closed R2 disk. -/
theorem closedRadialDomain_eq_prod_closedBall (r : ℝ) :
    closedRadialDomain r = (univ : Set Circle) ×ˢ Metric.closedBall (0 : E2) r := by
  ext p
  simp [closedRadialDomain, Metric.mem_closedBall, dist_zero_right]

/-- The actual closed radial domain is compact; no smooth closed-disk structure is used. -/
theorem closedRadialDomain_isCompact (r : ℝ) : IsCompact (closedRadialDomain r) := by
  rw [closedRadialDomain_eq_prod_closedBall]
  exact isCompact_univ.prod (isCompact_closedBall (0 : E2) r)

/-- The closed-radius domain is exactly the closure of the actual open-radius domain. -/
theorem closure_radialDomain (K : Representative) :
    closure (radialDomain (tubeRadius K)) = closedRadialDomain (tubeRadius K) := by
  rw [radialDomain_eq_prod_ball, closedRadialDomain_eq_prod_closedBall, closure_prod_eq,
    closure_univ, closure_ball (0 : E2) (tubeRadius_pos K).ne']

/-- The actual closed tube, defined as the literal image of the actual closed radial domain. -/
def closedTube (K : Representative) : Set S3 := tubeMap K '' closedRadialDomain (tubeRadius K)

/-- The actual closed tube is compact. -/
theorem closedTube_isCompact (K : Representative) : IsCompact (closedTube K) :=
  (closedRadialDomain_isCompact (tubeRadius K)).image (tubeMap_contMDiff K).continuous

/-- The actual closed tube is closed in the actual three-sphere. -/
theorem closedTube_isClosed (K : Representative) : IsClosed (closedTube K) :=
  (closedTube_isCompact K).isClosed

/-- The actual closed radial source subtype. -/
abbrev ClosedTubeSource (K : Representative) := ↥(closedRadialDomain (tubeRadius K))

instance closedTubeSource_compactSpace (K : Representative) : CompactSpace (ClosedTubeSource K) :=
  isCompact_iff_compactSpace.mp (closedRadialDomain_isCompact (tubeRadius K))

/-- The actual restricted closed tube map. -/
def closedTubeMap (K : Representative) : ClosedTubeSource K → S3 :=
  (closedRadialDomain (tubeRadius K)).domRestrict (tubeMap K)

/-- The actual closed tube map is continuous. -/
theorem closedTubeMap_continuous (K : Representative) : Continuous (closedTubeMap K) :=
  (tubeMap_contMDiff K).continuous.comp continuous_subtype_val

/-- The actual closed tube map is injective, by actual closed-radius cross-fiber injectivity. -/
theorem closedTubeMap_injective (K : Representative) : Injective (closedTubeMap K) := by
  intro p q hpq
  exact Subtype.ext (tubeMap_injOn_closed K p.2 q.2 hpq)

/-- The actual closed tube map is a closed topological embedding. -/
theorem closedTubeMap_isClosedEmbedding (K : Representative) : IsClosedEmbedding (closedTubeMap K) :=
  (closedTubeMap_continuous K).isClosedEmbedding (closedTubeMap_injective K)

/-- Its actual range is the actual closed tube. -/
theorem closedTubeMap_range (K : Representative) : range (closedTubeMap K) = closedTube K :=
  Set.range_domRestrict (tubeMap K) (closedRadialDomain (tubeRadius K))

/-- The actual closed tube homeomorphism, after proving actual compact embedding and its range. -/
def closedTubeHomeomorph (K : Representative) : ClosedTubeSource K ≃ₜ ↥(closedTube K) :=
  (closedTubeMap_isClosedEmbedding K).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (closedTubeMap_range K))

@[simp] theorem closedTubeHomeomorph_apply (K : Representative) (p : ClosedTubeSource K) :
    (closedTubeHomeomorph K p : S3) = tubeMap K p := rfl

/-- The actual open tube image lies in the actual closed tube. -/
theorem tubeImage_subset_closedTube (K : Representative) :
    (tubeImageOpen K : Set S3) ⊆ closedTube K :=
  Set.image_mono (tubeDomain_subset_closed K)

/-- The closure of the actual open tube is the actual closed tube, derived from actual continuity. -/
theorem closure_tubeImage (K : Representative) :
    closure (tubeImageOpen K : Set S3) = closedTube K := by
  apply subset_antisymm
  · exact closure_minimal (tubeImage_subset_closedTube K) (closedTube_isClosed K)
  · have h := image_closure_subset_closure_image (s := radialDomain (tubeRadius K))
      (tubeMap_contMDiff K).continuous
    rw [closure_radialDomain] at h
    exact h

/-- The actual normal-circle coordinates cover precisely the actual unit R2 circle. -/
theorem circleCoordinates_range : range circleCoordinates = Metric.sphere (0 : E2) 1 := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (circleCoordinates_norm z)
  · intro hv
    let z : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm v, by
      change Complex.orthonormalBasisOneI.repr.symm v ∈ Metric.sphere (0 : ℂ) 1
      apply mem_sphere_zero_iff_norm.mpr
      rw [Complex.orthonormalBasisOneI.repr.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp hv⟩
    refine ⟨z, ?_⟩
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v

/-- The actual radial circle coordinates cover precisely the selected positive-radius R2 circle. -/
theorem radialCoordinates_range (K : Representative) :
    range (radialCoordinates K) = Metric.sphere (0 : E2) (tubeRadius K) := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (radialCoordinates_norm K z)
  · intro hv
    have hn : ‖v‖ = tubeRadius K := mem_sphere_zero_iff_norm.mp hv
    have hw : (tubeRadius K)⁻¹ • v ∈ range circleCoordinates := by
      rw [circleCoordinates_range]
      apply mem_sphere_zero_iff_norm.mpr
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (tubeRadius_pos K),
        hn, (tubeRadius_pos K).ne']
    obtain ⟨z, hz⟩ := hw
    refine ⟨z, ?_⟩
    rw [radialCoordinates_apply, hz, smul_inv_smul₀ (tubeRadius_pos K).ne']

/-- The literal radial boundary in the actual source ambient manifold. -/
def radialBoundary (K : Representative) : Set Source := {p | ‖p.2‖ = tubeRadius K}

/-- The actual torus source parametrization covers precisely the actual radial boundary. -/
theorem boundarySource_range (K : Representative) : range (boundarySource K) = radialBoundary K := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact radialCoordinates_norm K q.2
  · intro hp
    have hv : p.2 ∈ range (radialCoordinates K) := by
      rw [radialCoordinates_range]
      exact mem_sphere_zero_iff_norm.mpr hp
    obtain ⟨z, hz⟩ := hv
    exact ⟨(p.1, z), Prod.ext rfl hz⟩

/-- The actual torus image is the literal actual tube-map image of the actual radial boundary. -/
theorem boundaryTorus_range (K : Representative) :
    range (boundaryTorus K) = tubeMap K '' radialBoundary K := by
  change range ((tubeMap K) ∘ boundarySource K) = _
  rw [Set.range_comp, boundarySource_range]

/-- The topological frontier of the actual open tube is exactly the actual embedded torus image. -/
theorem frontier_tubeImage (K : Representative) :
    frontier (tubeImageOpen K : Set S3) = range (boundaryTorus K) := by
  rw [(tubeImageOpen K).isOpen.frontier_eq, closure_tubeImage, boundaryTorus_range]
  ext y
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    have hp_le : ‖p.2‖ ≤ tubeRadius K := hp
    have hp_ge : tubeRadius K ≤ ‖p.2‖ := by
      apply le_of_not_gt
      intro hlt
      exact hn ⟨p, hlt, rfl⟩
    exact ⟨p, le_antisymm hp_le hp_ge, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hpn : ‖p.2‖ = tubeRadius K := hp
    have hpc : p ∈ closedRadialDomain (tubeRadius K) := hpn.le
    refine ⟨⟨p, hpc, rfl⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have hqo : ‖q.2‖ < tubeRadius K := hq
    have hqc : q ∈ closedRadialDomain (tubeRadius K) := hqo.le
    have heq : p = q := tubeMap_injOn_closed K hpc hqc hqp.symm
    have hlt : ‖p.2‖ < tubeRadius K := heq.symm ▸ hqo
    exact (lt_irrefl (tubeRadius K)) (hpn ▸ hlt)

/-- The actual exterior subset of S3 is the complement of the proved actual open tube. -/
def exteriorSet (K : Representative) : Set S3 := (tubeImageOpen K : Set S3)ᶜ

/-- The actual exterior subset is closed. -/
theorem exteriorSet_isClosed (K : Representative) : IsClosed (exteriorSet K) :=
  (tubeImageOpen K).isOpen.isClosed_compl

/-- The actual exterior subset is compact because the actual three-sphere is compact. -/
theorem exteriorSet_isCompact (K : Representative) : IsCompact (exteriorSet K) :=
  (exteriorSet_isClosed K).isCompact

/-- The actual compact topological exterior, with its genuine inherited subtype topology. -/
abbrev Exterior (K : Representative) := ↥(exteriorSet K)

instance exterior_compactSpace (K : Representative) : CompactSpace (Exterior K) :=
  isCompact_iff_compactSpace.mp (exteriorSet_isCompact K)

/-- The actual exterior is outside the actual knot image. -/
theorem exterior_not_mem_knotImage (K : Representative) (p : Exterior K) : (p : S3) ∉ range K := by
  intro hp
  exact p.2 (knotImage_subset_tubeImage K hp)

/-- The actual exterior inclusion into the genuine actual open complement. -/
def exteriorInclusion (K : Representative) (p : Exterior K) : Complement K :=
  ⟨p, exterior_not_mem_knotImage K p⟩

@[simp] theorem exteriorInclusion_coe (K : Representative) (p : Exterior K) :
    (exteriorInclusion K p : S3) = (p : S3) := rfl

/-- The actual exterior inclusion is continuous. -/
theorem exteriorInclusion_continuous (K : Representative) : Continuous (exteriorInclusion K) :=
  continuous_subtype_val.subtype_mk _

/-- The actual exterior inclusion is injective. -/
theorem exteriorInclusion_injective (K : Representative) : Injective (exteriorInclusion K) := by
  intro p q h
  exact Subtype.ext (congrArg (fun x : Complement K => (x : S3)) h)

/-- The actual exterior inclusion is a closed topological embedding. -/
theorem exteriorInclusion_isClosedEmbedding (K : Representative) : IsClosedEmbedding (exteriorInclusion K) :=
  (exteriorInclusion_continuous K).isClosedEmbedding (exteriorInclusion_injective K)

/-- The actual exterior's topological frontier is the actual torus image. -/
theorem frontier_exteriorSet (K : Representative) : frontier (exteriorSet K) = range (boundaryTorus K) := by
  rw [exteriorSet, frontier_compl, frontier_tubeImage]

/-- Every actual torus point lies outside the actual open tube. -/
theorem boundaryTorus_mem_exterior (K : Representative) (p : TorusSource) :
    boundaryTorus K p ∈ exteriorSet K := by
  have hp : boundaryTorus K p ∈ frontier (tubeImageOpen K : Set S3) := by
    rw [frontier_tubeImage]
    exact ⟨p, rfl⟩
  rw [(tubeImageOpen K).isOpen.frontier_eq] at hp
  exact hp.2

/-- The actual torus inclusion into the actual compact exterior. -/
def boundaryToExterior (K : Representative) (p : TorusSource) : Exterior K :=
  ⟨boundaryTorus K p, boundaryTorus_mem_exterior K p⟩

@[simp] theorem boundaryToExterior_coe (K : Representative) (p : TorusSource) :
    (boundaryToExterior K p : S3) = boundaryTorus K p := rfl

/-- The actual torus inclusion into the actual compact exterior is continuous. -/
theorem boundaryToExterior_continuous (K : Representative) : Continuous (boundaryToExterior K) :=
  (boundaryTorus_contMDiff K).continuous.subtype_mk _

/-- The actual exterior and complement torus inclusions agree as actual maps. -/
theorem exteriorInclusion_boundaryToExterior (K : Representative) (p : TorusSource) :
    exteriorInclusion K (boundaryToExterior K p) = boundaryToComplement K p := rfl

/-- The actual closed tube and actual exterior form a closed cover of the actual sphere. -/
theorem closedTube_union_exterior (K : Representative) : closedTube K ∪ exteriorSet K = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro p
  by_cases hp : p ∈ (tubeImageOpen K : Set S3)
  · exact Or.inl (tubeImage_subset_closedTube K hp)
  · exact Or.inr hp

/-- The intersection of the actual closed tube and exterior is the actual torus image. -/
theorem closedTube_inter_exterior (K : Representative) :
    closedTube K ∩ exteriorSet K = range (boundaryTorus K) := by
  change closedTube K \ (tubeImageOpen K : Set S3) = _
  rw [← closure_tubeImage, ← (tubeImageOpen K).isOpen.frontier_eq, frontier_tubeImage]

/-- A closed-tube point is on the actual knot precisely when its actual normal coordinate is zero. -/
theorem closedTubeMap_mem_knotImage_iff (K : Representative) (p : ClosedTubeSource K) :
    closedTubeMap K p ∈ range K ↔ (p : Source).2 = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have hz : (s, (0 : E2)) ∈ closedRadialDomain (tubeRadius K) := by
      change ‖(0 : E2)‖ ≤ tubeRadius K
      simpa using (tubeRadius_pos K).le
    have heq : tubeMap K (p : Source) = tubeMap K (s, (0 : E2)) :=
      hs.symm.trans (tubeMap_zero K s).symm
    exact congrArg (fun q : Source => q.2) (tubeMap_injOn_closed K p.2 hz heq)
  · intro hp
    have heq : (p : Source) = ((p : Source).1, (0 : E2)) := Prod.ext rfl hp
    exact ⟨(p : Source).1,
      (tubeMap_zero K (p : Source).1).symm.trans (congrArg (tubeMap K) heq).symm⟩

/-- A closed-tube point belongs to the actual exterior precisely at the actual boundary radius. -/
theorem closedTubeMap_mem_exterior_iff (K : Representative) (p : ClosedTubeSource K) :
    closedTubeMap K p ∈ exteriorSet K ↔ ‖(p : Source).2‖ = tubeRadius K := by
  constructor
  · intro hp
    have hle : ‖(p : Source).2‖ ≤ tubeRadius K := p.2
    have hge : tubeRadius K ≤ ‖(p : Source).2‖ := by
      apply le_of_not_gt
      intro hlt
      exact hp ⟨(p : Source), hlt, rfl⟩
    exact le_antisymm hle hge
  · intro hp
    have hr : (p : Source) ∈ range (boundarySource K) := by
      rw [boundarySource_range]
      exact hp
    obtain ⟨q, hq⟩ := hr
    have heq : closedTubeMap K p = boundaryTorus K q := (congrArg (tubeMap K) hq).symm
    rw [heq]
    exact boundaryTorus_mem_exterior K q

/-- The actual exterior is nonempty, witnessed by the actual torus point (1,1). -/
theorem exterior_nonempty (K : Representative) : Nonempty (Exterior K) :=
  ⟨boundaryToExterior K (1, 1)⟩

/-- An actual boundary point for subsequent based exterior constructions. -/
def boundaryPoint (K : Representative) : Exterior K := boundaryToExterior K (1, 1)
end KnotHolonomy.Family.KnotExterior



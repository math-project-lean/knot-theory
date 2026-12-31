import ActualMirrorSignedDisk12.SignedImages
import KnotHolonomy.Geometry.NeighborhoodNeatClaspNumber

/-! Literal reflection of actual neighborhood-proper and neighborhood-neat disks.
Every structural field is derived; no reflected regularity or endpoint is assumed. -/
noncomputable section
open Set Function
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace ActualMirrorSignedDisk12
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open OrthogonalDiskTransport NeighborhoodImmersedDisk NeighborhoodNeatClaspNumber
open ActualTranEqualBoxAmbient12

/-- The actual local derivative chain rule, without global smoothness assumptions. -/
theorem reflection_fderiv_at (f : E2 → E4) (p : E2) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (reflection ∘ f) p=
      reflection.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ f p) := by
  change fderiv ℝ (reflection.toContinuousLinearEquiv ∘ f) p=_
  rw [fderiv_comp p reflection.toContinuousLinearEquiv.differentiableAt hf,
    reflection.toContinuousLinearEquiv.fderiv]

/-- Actual determinant negation is local at the two actual source preimages. -/
theorem reflection_determinant_at (f : E2 → E4) (p q : E2)
    (hp : DifferentiableAt ℝ f p) (hq : DifferentiableAt ℝ f q) :
    doublePointDeterminant (reflection ∘ f) p q= -doublePointDeterminant f p q := by
  have hframe : sheetFrame (reflection ∘ f) p q=reflection ∘ sheetFrame f p q := by
    funext i
    fin_cases i <;> simp [sheetFrame,reflection_fderiv_at f p hp,
      reflection_fderiv_at f q hq,ContinuousLinearMap.comp_apply]
  rw [doublePointDeterminant_basis,hframe]
  change ambientBasis.det (reflection.toLinearMap ∘ sheetFrame f p q)=_
  rw [Module.Basis.det_comp,← doublePointDeterminant_basis]
  change ambientDeterminant reflection * doublePointDeterminant f p q=_
  rw [reflection_determinant,neg_one_mul]

theorem neighborhood_differentiableAt {K : Representative}
    (D : NeighborhoodProperImmersedDisk K) (p : E2) (hp : p∈closedD2) :
    DifferentiableAt ℝ D.map p :=
  (D.smooth.contDiffAt (D.smoothDomain_open.mem_nhds (D.closedD2_subset hp))).differentiableAt
    (by simp)

theorem neighborhood_transverse_det {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    ∀ p∈interiorD2, ∀ q∈interiorD2, p≠q → D.map p=D.map q →
      doublePointDeterminant D.map p q≠0 := by
  intro p hp q hq hpq heq
  exact (DoublePointTransversality.doublePointDeterminant_ne_zero_iff D.map p q).mpr
    (D.transverse p hp q hq hpq heq)

/-- Literal postcomposition on the full existing map, with the same open domain. -/
def reflectedNeighborhoodProper {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    NeighborhoodProperImmersedDisk (mirrorRepresentative K) where
  map := reflection ∘ D.map
  smoothDomain := D.smoothDomain
  smoothDomain_open := D.smoothDomain_open
  closedD2_subset := D.closedD2_subset
  smooth := reflection.toContinuousLinearEquiv.contDiff.comp_contDiffOn D.smooth
  regular p hp := by
    rw [reflection_fderiv_at D.map p (neighborhood_differentiableAt D p hp)]
    exact reflection.injective.comp (D.regular p hp)
  interior_mem p hp := by simpa only [comp_apply,reflection.norm_map] using D.interior_mem p hp
  boundary_eq z := by simp only [comp_apply,D.boundary_eq,mirror_ambientKnot]
  noTriple p hp q hq r hr hpq hpr :=
    D.noTriple p hp q hq r hr (reflection.injective hpq) (reflection.injective hpr)
  transverse p hp q hq hpq heq := by
    apply (DoublePointTransversality.doublePointDeterminant_ne_zero_iff _ p q).mp
    rw [reflection_determinant_at D.map p q
      (neighborhood_differentiableAt D p (interiorD2_subset_closedD2 hp))
      (neighborhood_differentiableAt D q (interiorD2_subset_closedD2 hq))]
    exact neg_ne_zero.mpr (neighborhood_transverse_det D p hp q hq hpq (reflection.injective heq))

@[simp] theorem reflectedNeighborhoodProper_map {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    (reflectedNeighborhoodProper D).map=reflection ∘ D.map := rfl

@[simp] theorem reflectedNeighborhoodProper_domain {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    (reflectedNeighborhoodProper D).smoothDomain=D.smoothDomain := rfl

theorem reflectedNeighborhoodProper_derivative {K : Representative} (D : NeighborhoodProperImmersedDisk K)
    (p : E2) (hp : p∈closedD2) :
    fderiv ℝ (reflectedNeighborhoodProper D).map p=
      reflection.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ D.map p) :=
  reflection_fderiv_at D.map p (neighborhood_differentiableAt D p hp)

theorem reflectedNeighborhoodProper_determinant {K : Representative} (D : NeighborhoodProperImmersedDisk K)
    (p q : E2) (hp : p∈closedD2) (hq : q∈closedD2) :
    doublePointDeterminant (reflectedNeighborhoodProper D).map p q= -doublePointDeterminant D.map p q :=
  reflection_determinant_at D.map p q (neighborhood_differentiableAt D p hp)
    (neighborhood_differentiableAt D q hq)

/-- Orthogonality preserves the actual positive outward normal pairing. -/
def reflectedNeighborhoodNeat {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    NeighborhoodNeatImmersedDisk (mirrorRepresentative K) where
  toNeighborhoodProperImmersedDisk := reflectedNeighborhoodProper D.toNeighborhoodProperImmersedDisk
  neat z := by
    change 0<⟪ambientKnot (mirrorRepresentative K) z,
      fderiv ℝ (reflection ∘ D.map) (circlePoint z) (circlePoint z)⟫_ℝ
    rw [mirror_ambientKnot,reflection_fderiv_at D.map (circlePoint z)
      (neighborhood_differentiableAt D.toNeighborhoodProperImmersedDisk _ (circlePoint_mem_closedD2 z))]
    change 0<⟪reflection (ambientKnot K z),reflection (fderiv ℝ D.map (circlePoint z) (circlePoint z))⟫_ℝ
    rw [reflection.inner_map_map]
    exact D.neat z

@[simp] theorem reflectedNeighborhoodNeat_map {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    (reflectedNeighborhoodNeat D).map=reflection ∘ D.map := rfl

theorem reflectedNeighborhood_positiveImages {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    positiveDoubleImages (reflectedNeighborhoodProper D).map=reflection '' negativeDoubleImages D.map :=
  reflection_positiveImages_of_determinant D.map (fun p hp q hq =>
    reflectedNeighborhoodProper_determinant D p q (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq))

theorem reflectedNeighborhood_negativeImages {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    negativeDoubleImages (reflectedNeighborhoodProper D).map=reflection '' positiveDoubleImages D.map :=
  reflection_negativeImages_of_determinant D.map (fun p hp q hq =>
    reflectedNeighborhoodProper_determinant D p q (interiorD2_subset_closedD2 hp) (interiorD2_subset_closedD2 hq))

theorem reflectedNeighborhood_doubleImages {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    doubleImages (reflectedNeighborhoodProper D).map=reflection '' doubleImages D.map :=
  doubleImages_transport reflection D.map

def neatNegativeDoublePointCount {K : Representative} (D : NeighborhoodNeatImmersedDisk K) : ℕ :=
  (negativeDoubleImages D.map).ncard

theorem neat_negativeImages_finite {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    (negativeDoubleImages D.map).Finite :=
  (neatDoubleImages_finite D).subset (negativeDoubleImages_subset D.map)

theorem neat_total_eq_positive_add_negative {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    neatTotalDoublePointCount D=neatPositiveDoublePointCount D+neatNegativeDoublePointCount D :=
  signedImages_ncard D.map D.noTriple (neighborhood_transverse_det D.toNeighborhoodProperImmersedDisk)
    (neatDoubleImages_finite D)

@[simp] theorem reflectedNeighborhoodNeat_positive {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    neatPositiveDoublePointCount (reflectedNeighborhoodNeat D)=neatNegativeDoublePointCount D := by
  unfold neatPositiveDoublePointCount neatNegativeDoublePointCount
  rw [show (reflectedNeighborhoodNeat D).map=(reflectedNeighborhoodProper D.toNeighborhoodProperImmersedDisk).map from rfl,
    reflectedNeighborhood_positiveImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem reflectedNeighborhoodNeat_negative {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    neatNegativeDoublePointCount (reflectedNeighborhoodNeat D)=neatPositiveDoublePointCount D := by
  unfold neatPositiveDoublePointCount neatNegativeDoublePointCount
  rw [show (reflectedNeighborhoodNeat D).map=(reflectedNeighborhoodProper D.toNeighborhoodProperImmersedDisk).map from rfl,
    reflectedNeighborhood_negativeImages,Set.ncard_image_of_injective _ reflection.injective]

@[simp] theorem reflectedNeighborhoodNeat_total {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    neatTotalDoublePointCount (reflectedNeighborhoodNeat D)=neatTotalDoublePointCount D := by
  unfold neatTotalDoublePointCount
  rw [reflectedNeighborhoodNeat_map,doubleImages_transport,Set.ncard_image_of_injective _ reflection.injective]

/-- The direct collared and neighborhood constructions agree as literal maps. -/
theorem ofCollared_reflection_map {K : Representative} (D : ImmersedDisk K) :
    (NeighborhoodNeatImmersedDisk.ofCollared (reflectedDisk D)).map=
      (reflectedNeighborhoodNeat (NeighborhoodNeatImmersedDisk.ofCollared D)).map :=
  reflectedDisk_map D

/-- The auxiliary negative set is the complement of positive images inside all
actual double images, because each genuine disk has transverse two-sheet pairs. -/
theorem neighborhood_negativeImages_eq_diff {K : Representative} (D : NeighborhoodProperImmersedDisk K) :
    negativeDoubleImages D.map=doubleImages D.map \ positiveDoubleImages D.map := by
  have hp := signedImages_partition D.map (neighborhood_transverse_det D)
  have hd := signedImages_disjoint D.map D.noTriple
  ext x
  constructor
  · intro hx
    exact ⟨negativeDoubleImages_subset D.map hx,fun hpos => (Set.disjoint_left.mp hd) hpos hx⟩
  · rintro ⟨hx,hn⟩
    rw [hp] at hx
    exact hx.resolve_left hn

theorem disk_negativeImages_eq_diff {K : Representative} (D : ImmersedDisk K) :
    negativeDoubleImages D.map=doubleImages D.map \ positiveDoubleImages D.map :=
  neighborhood_negativeImages_eq_diff (NeighborhoodProperImmersedDisk.ofCollared D)

/-- The existing actual collar straightening preserves negative images as well. -/
theorem straighten_negativeImages {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    negativeDoubleImages (NeatDiskCollarStraightening.straighten D).map=negativeDoubleImages D.map := by
  rw [disk_negativeImages_eq_diff,neighborhood_negativeImages_eq_diff D.toNeighborhoodProperImmersedDisk,
    NeatDiskCollarStraightening.straighten_doubleImages,NeatDiskCollarStraightening.straighten_positiveDoubleImages]

theorem straighten_negative_count {K : Representative} (D : NeighborhoodNeatImmersedDisk K) :
    negativeDoublePointCount (NeatDiskCollarStraightening.straighten D)=neatNegativeDoublePointCount D :=
  congrArg Set.ncard (straighten_negativeImages D)

end ActualMirrorSignedDisk12
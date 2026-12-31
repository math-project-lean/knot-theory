import KnotHolonomy.Family.KnotTubeRadiusExtension
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Actual outer collar of the existing compact knot exterior

The literal map is T(s,(r+t) • circleCoordinates z), with the frozen radius r.
Its image for t ≥ 0 lies in the existing exterior, and positive t lies in its
actual sphere interior. A proved larger tube radius gives an actual collar
homeomorphism onto an open neighborhood of the actual boundary in Exterior.
The source order remains (framed longitude, meridian).
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotExteriorCollar
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeRadiusExtension

/-- The actual positive outer width, measured from the frozen boundary radius. -/
def collarWidth (K : Representative) : ℝ := extendedRadius K - tubeRadius K

theorem collarWidth_pos (K : Representative) : 0 < collarWidth K :=
  sub_pos.mpr (tubeRadius_lt_extendedRadius K)

/-- The literal outer radial source map, defined smoothly on all real times. -/
def collarSource (K : Representative) (q : TorusSource × ℝ) : Source :=
  (q.1.1, (tubeRadius K + q.2) • circleCoordinates q.1.2)

/-- The literal outer radial map into the actual three-sphere. -/
def collarAmbient (K : Representative) (q : TorusSource × ℝ) : S3 :=
  tubeMap K (collarSource K q)

abbrev collarModel := torusModel.prod 𝓘(ℝ, ℝ)

theorem collarSource_contMDiff (K : Representative) :
    ContMDiff collarModel sourceModel ∞ (collarSource K) :=
  contMDiff_fst.fst.prodMk
    ((contMDiff_const.add contMDiff_snd).smul
      (circleCoordinates_contMDiff.comp contMDiff_fst.snd))

/-- The collar has an actual smooth ambient extension, before boundary charts are constructed. -/
theorem collarAmbient_contMDiff (K : Representative) :
    ContMDiff collarModel (𝓡 3) ∞ (collarAmbient K) :=
  (tubeMap_contMDiff K).comp (collarSource_contMDiff K)

theorem collarSource_norm (K : Representative) (q : TorusSource × ℝ) (ht : 0 ≤ q.2) :
    ‖(collarSource K q).2‖ = tubeRadius K + q.2 := by
  simp [collarSource, norm_smul, Real.norm_eq_abs,
    abs_of_pos (add_pos_of_pos_of_nonneg (tubeRadius_pos K) ht)]

theorem collarSource_mem_extendedClosed (K : Representative) (q : TorusSource × ℝ)
    (ht : q.2 ∈ Icc 0 (collarWidth K)) :
    collarSource K q ∈ closedRadialDomain (extendedRadius K) := by
  change ‖(collarSource K q).2‖ ≤ extendedRadius K
  rw [collarSource_norm K q ht.1]
  dsimp [collarWidth] at ht
  linarith [ht.2]

theorem collarSource_injOn_nonnegative (K : Representative) :
    InjOn (collarSource K) {q | 0 ≤ q.2} := by
  intro p hp q hq he
  have ht : p.2 = q.2 := by
    have hn := congrArg (fun a : Source => ‖a.2‖) he
    rw [collarSource_norm K p hp, collarSource_norm K q hq] at hn
    linarith
  have hs : p.1.1 = q.1.1 := congrArg (fun a : Source => a.1) he
  have hv : (tubeRadius K + q.2) • circleCoordinates p.1.2 =
      (tubeRadius K + q.2) • circleCoordinates q.1.2 := by
    simpa [collarSource, ht] using congrArg (fun a : Source => a.2) he
  have hz : p.1.2 = q.1.2 := circleCoordinates_injective
    (smul_right_injective E2 (add_pos_of_pos_of_nonneg (tubeRadius_pos K) hq).ne' hv)
  exact Prod.ext (Prod.ext hs hz) ht

@[simp] theorem collarAmbient_zero (K : Representative) (p : TorusSource) :
    collarAmbient K (p, 0) = boundaryTorus K p := by
  simp [collarAmbient, collarSource, boundaryTorus, boundarySource]

/-- Every actual outer collar point is outside the frozen actual open tube. -/
theorem collarAmbient_mem_exterior (K : Representative) (q : TorusSource × ℝ)
    (ht : q.2 ∈ Icc 0 (collarWidth K)) : collarAmbient K q ∈ exteriorSet K := by
  rintro ⟨p, hp, he⟩
  have hpc : p ∈ closedRadialDomain (extendedRadius K) :=
    (show ‖p.2‖ < tubeRadius K from hp).le.trans (tubeRadius_lt_extendedRadius K).le
  have hqc := collarSource_mem_extendedClosed K q ht
  have heq : p = collarSource K q := tubeMap_injOn_extendedClosed K hpc hqc he
  have hn : ‖p.2‖ = tubeRadius K + q.2 := by
    rw [heq, collarSource_norm K q ht.1]
  have hp' : ‖p.2‖ < tubeRadius K := hp
  linarith [ht.1]

/-- Positive actual outer time lies in the sphere interior of the frozen actual exterior. -/
theorem collarAmbient_mem_interior (K : Representative) (q : TorusSource × ℝ)
    (ht : q.2 ∈ Icc 0 (collarWidth K)) (htpos : 0 < q.2) :
    collarAmbient K q ∈ interior (exteriorSet K) := by
  rw [exteriorSet, interior_compl, closure_tubeImage]
  rintro ⟨p, hp, he⟩
  have hpc : p ∈ closedRadialDomain (extendedRadius K) :=
    (show ‖p.2‖ ≤ tubeRadius K from hp).trans (tubeRadius_lt_extendedRadius K).le
  have heq : p = collarSource K q := tubeMap_injOn_extendedClosed K hpc
    (collarSource_mem_extendedClosed K q ht) he
  have hn : ‖p.2‖ = tubeRadius K + q.2 := by
    rw [heq, collarSource_norm K q ht.1]
  have hp' : ‖p.2‖ ≤ tubeRadius K := hp
  linarith

abbrev ClosedCollarTime (K : Representative) := ↥(Icc (0 : ℝ) (collarWidth K))
abbrev ClosedCollarSource (K : Representative) := TorusSource × ClosedCollarTime K

/-- The actual compact closed outer collar, with its literal formula. -/
def closedCollar (K : Representative) (q : ClosedCollarSource K) : Exterior K :=
  ⟨collarAmbient K (q.1, (q.2 : ℝ)), collarAmbient_mem_exterior K _ q.2.2⟩

theorem closedCollar_continuous (K : Representative) : Continuous (closedCollar K) :=
  ((collarAmbient_contMDiff K).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem closedCollar_injective (K : Representative) : Injective (closedCollar K) := by
  intro p q he
  have hT := congrArg (fun a : Exterior K => (a : S3)) he
  have hc := tubeMap_injOn_extendedClosed K
    (collarSource_mem_extendedClosed K (p.1, (p.2 : ℝ)) p.2.2)
    (collarSource_mem_extendedClosed K (q.1, (q.2 : ℝ)) q.2.2) hT
  have hpq := collarSource_injOn_nonnegative K p.2.2.1 q.2.2.1 hc
  exact Prod.ext (congrArg (fun a : TorusSource × ℝ => a.1) hpq)
    (Subtype.ext (congrArg (fun a : TorusSource × ℝ => a.2) hpq))

/-- The closed collar is an actual closed topological embedding into Exterior. -/
theorem closedCollar_isClosedEmbedding (K : Representative) : IsClosedEmbedding (closedCollar K) :=
  (closedCollar_continuous K).isClosedEmbedding (closedCollar_injective K)

abbrev CollarTime (K : Representative) := ↥(Ico (0 : ℝ) (collarWidth K))
abbrev CollarSource (K : Representative) := TorusSource × CollarTime K

/-- Inclusion of the actual half-open outer collar source in the actual closed source. -/
def collarSourceInclusion (K : Representative) : CollarSource K → ClosedCollarSource K :=
  Prod.map id (Set.inclusion (fun _ ht => ⟨ht.1, ht.2.le⟩))

theorem collarSourceInclusion_isEmbedding (K : Representative) :
    IsEmbedding (collarSourceInclusion K) :=
  IsEmbedding.id.prodMap (IsEmbedding.inclusion _)

/-- The actual outer collar on `[0,epsilon)`. -/
def collar (K : Representative) : CollarSource K → Exterior K :=
  closedCollar K ∘ collarSourceInclusion K

@[simp] theorem collar_coe (K : Representative) (q : CollarSource K) :
    (collar K q : S3) = tubeMap K (q.1.1, (tubeRadius K + (q.2 : ℝ)) • circleCoordinates q.1.2) := rfl

theorem collar_continuous (K : Representative) : Continuous (collar K) :=
  (closedCollar_continuous K).comp (collarSourceInclusion_isEmbedding K).continuous

theorem collar_isEmbedding (K : Representative) : IsEmbedding (collar K) :=
  (closedCollar_isClosedEmbedding K).isEmbedding.comp (collarSourceInclusion_isEmbedding K)

/-- The actual collar neighborhood in the existing actual Exterior. -/
def collarNeighborhood (K : Representative) : Set (Exterior K) :=
  {p | (p : S3) ∈ (extendedImageOpen K : Set S3)}

theorem collarNeighborhood_isOpen (K : Representative) : IsOpen (collarNeighborhood K) :=
  (extendedImageOpen K).isOpen.preimage continuous_subtype_val

/-- The actual normal plane polar coordinates cover each positive-radius circle. -/
theorem exists_polar_coordinates (v : E2) (hv : v ≠ 0) :
    ∃ z : Circle, ‖v‖ • circleCoordinates z = v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ range circleCoordinates := by
    rw [circleCoordinates_range]
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_smul, hn.ne']
  obtain ⟨z, hz⟩ := hu
  exact ⟨z, by rw [hz, smul_inv_smul₀ hn.ne']⟩

/-- The actual collar fills precisely the actual open neighborhood of the boundary in Exterior. -/
theorem collar_range (K : Representative) : range (collar K) = collarNeighborhood K := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨collarSource K (q.1, (q.2 : ℝ)), ?_, rfl⟩
    change ‖(collarSource K (q.1, (q.2 : ℝ))).2‖ < extendedRadius K
    rw [collarSource_norm K _ q.2.2.1]
    have ht := q.2.2.2
    dsimp [collarWidth] at ht
    linarith
  · rintro ⟨a, ha, hap⟩
    have hle : tubeRadius K ≤ ‖a.2‖ := by
      by_contra hn
      exact p.2 ⟨a, lt_of_not_ge hn, hap⟩
    have hna : 0 < ‖a.2‖ := (tubeRadius_pos K).trans_le hle
    obtain ⟨z, hz⟩ := exists_polar_coordinates a.2 (norm_pos_iff.mp hna)
    let t : CollarTime K := ⟨‖a.2‖ - tubeRadius K,
      sub_nonneg.mpr hle, by
        change ‖a.2‖ - tubeRadius K < extendedRadius K - tubeRadius K
        exact sub_lt_sub_right ha _⟩
    refine ⟨((a.1, z), t), ?_⟩
    apply Subtype.ext
    change tubeMap K (a.1, (tubeRadius K + (t : ℝ)) • circleCoordinates z) = (p : S3)
    have ht : tubeRadius K + (t : ℝ) = ‖a.2‖ := by dsimp [t]; ring
    rw [ht, hz]
    exact hap

/-- The actual outer collar is an open embedding into the existing actual exterior. -/
theorem collar_isOpenEmbedding (K : Representative) : IsOpenEmbedding (collar K) :=
  ⟨collar_isEmbedding K, by rw [collar_range]; exact collarNeighborhood_isOpen K⟩

/-- The literal actual outer collar as a homeomorphism onto its actual neighborhood. -/
def collarHomeomorph (K : Representative) : CollarSource K ≃ₜ ↥(collarNeighborhood K) :=
  (collar_isEmbedding K).toHomeomorph.trans (Homeomorph.setCongr (collar_range K))

@[simp] theorem collarHomeomorph_apply (K : Representative) (q : CollarSource K) :
    (collarHomeomorph K q : Exterior K) = collar K q := rfl

/-- The original actual boundary is contained in the actual collar neighborhood. -/
theorem boundaryToExterior_mem_collarNeighborhood (K : Representative) (p : TorusSource) :
    boundaryToExterior K p ∈ collarNeighborhood K := by
  refine ⟨boundarySource K p, ?_, rfl⟩
  change ‖radialCoordinates K p.2‖ < extendedRadius K
  rw [radialCoordinates_norm]
  exact tubeRadius_lt_extendedRadius K

/-- Time zero of the actual exterior collar agrees with the existing actual boundary inclusion. -/
theorem collar_zero (K : Representative) (p : TorusSource) :
    collar K (p, ⟨0, le_rfl, collarWidth_pos K⟩) = boundaryToExterior K p := by
  apply Subtype.ext
  exact collarAmbient_zero K p

/-- Positive time in the actual collar lies in the ambient interior of the actual exterior. -/
theorem collar_positive_mem_interior (K : Representative) (q : CollarSource K)
    (ht : 0 < (q.2 : ℝ)) : (collar K q : S3) ∈ interior (exteriorSet K) :=
  collarAmbient_mem_interior K (q.1, (q.2 : ℝ)) ⟨q.2.2.1, q.2.2.2.le⟩ ht

end KnotHolonomy.Family.KnotExteriorCollar



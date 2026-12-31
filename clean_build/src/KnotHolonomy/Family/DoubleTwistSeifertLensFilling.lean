import KnotHolonomy.Family.DoubleTwistSeifertLensRadialCoordinates
import KnotHolonomy.Geometry.PositiveRadialDiskFilling
import KnotHolonomy.Geometry.StandardDiskSpaceImmersion
import KnotHolonomy.Geometry.OrientedSphereChart

/-!
# Actual radial fillings of the little double-twist Seifert circles

The radius and source direction are the proved literal coordinates of the
unchanged actual little circles. The genuine radial disk map is translated
into its physical plane; its complete closed image is bounded in the actual
open slab between adjacent crossing roots. No global-circle filling, banded
surface, genus, linking pairing or signature is inferred here.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.DoubleTwistSeifertLensFilling
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex DoubleTwistSeifertCircles
open DoubleTwistSeifertLensRadialCoordinates TwistCrossings
open KnotHolonomy.Geometry StandardDiskManifold StandardDiskAmbientSmooth
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The actual two-box adjacent-root labels of the little circles. -/
abbrev LensIndex (m : ℕ) := Fin 2 × Fin (2 * m - 1)

/-- The actual positive-radius ambient diffeomorphism, chosen by the frozen constructive radial helper. -/
def lensRadialDiffeomorph (m : ℕ) (hm : 0 < m) (c : LensIndex m) : E2 ≃ₘ[ℝ] E2 :=
  PositiveRadialDiskFilling.radialDiffeomorph (lensRadius m hm c.1 c.2)
    (lensRadius_contMDiff m hm c.1 c.2) (lensRadius_positive m hm c.1 c.2)

/-- Literal Euclidean disk coordinates, using the unchanged standard disk domain. -/
def lensRadialDisk (m : ℕ) (hm : 0 < m) (c : LensIndex m) : Disk → E2 :=
  PositiveRadialDiskFilling.nativeDiskMap (lensRadius m hm c.1 c.2)
    (lensRadius_contMDiff m hm c.1 c.2) (lensRadius_positive m hm c.1 c.2)

theorem lensRadialDisk_boundary (m : ℕ) (hm : 0 < m) (c : LensIndex m) (z : Circle) :
    lensRadialDisk m hm c (boundaryCircle z) = lensRadius m hm c.1 c.2 z • circlePoint z :=
  PositiveRadialDiskFilling.nativeDiskMap_boundary _ _ _ z

theorem lensRadialDisk_contMDiff (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (lensRadialDisk m hm c) :=
  PositiveRadialDiskFilling.nativeDiskMap_contMDiff _ _ _

theorem lensRadialDisk_isClosedEmbedding (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    IsClosedEmbedding (lensRadialDisk m hm c) :=
  PositiveRadialDiskFilling.nativeDiskMap_isClosedEmbedding _ _ _

theorem lensRadialDisk_range (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    range (lensRadialDisk m hm c) = PositiveRadialDiskFilling.closedRayDisk (lensRadius m hm c.1 c.2) :=
  PositiveRadialDiskFilling.nativeDiskMap_range _ _ _

/-- Literal centered physical planar filling. -/
def lensPlanarDisk (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) : Plane :=
  lensCenter m c.1 c.2 + planeCoordinateMap (lensRadialDisk m hm c u)

theorem lensPlanarDisk_contMDiff (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,Plane) ∞ (lensPlanarDisk m hm c) :=
  contMDiff_const.add (planeCoordinateMap.contMDiff.comp (lensRadialDisk_contMDiff m hm c))

theorem lensPlanarDisk_injective (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    Injective (lensPlanarDisk m hm c) := by
  intro u v heq
  apply (lensRadialDisk_isClosedEmbedding m hm c).injective
  exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective (add_left_cancel heq)

theorem lensPlanarDisk_isClosedEmbedding (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    IsClosedEmbedding (lensPlanarDisk m hm c) :=
  (lensPlanarDisk_contMDiff m hm c).continuous.isClosedEmbedding (lensPlanarDisk_injective m hm c)

private theorem circlePoint_coordinates (z : Circle) (r : ℝ) :
    planeCoordinateMap (r • circlePoint z) = ![r * (z : ℂ).re, r * (z : ℂ).im] := by
  have he := congrArg (fun x : E2 => planeCoordinateMap (r • x))
    (KnotBoundaryTorus.circleCoordinates_eq_re_im z)
  convert! he using 1
  ext i
  fin_cases i <;> simp [planeCoordinateMap, smul_eq_mul]

/-- Exact boundary matching in the proved actual inverse-direction source coordinates. -/
theorem lensPlanarDisk_boundary (m : ℕ) (hm : 0 < m) (c : LensIndex m) (z : Circle) :
    lensPlanarDisk m hm c (boundaryCircle z) =
      actualSeifertCircle m hm (some c) ((lensDirection m hm c.1 c.2).symm z) := by
  rw [lensPlanarDisk, lensRadialDisk_boundary, circlePoint_coordinates, actualLensCircle_radius_formula]
  ext i
  fin_cases i <;> rfl

/-- The original actual boundary source is matched via the actual direction diffeomorphism. -/
theorem lensPlanarDisk_boundary_source (m : ℕ) (hm : 0 < m) (c : LensIndex m) (z : Circle) :
    lensPlanarDisk m hm c (boundaryCircle (lensDirection m hm c.1 c.2 z)) = actualSeifertCircle m hm (some c) z := by
  rw [lensPlanarDisk_boundary, Diffeomorph.symm_apply_apply]

/-- Every point of the entire closed actual planar disk is in the actual open root slab. -/
theorem lensPlanarDisk_axial_bounds (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) :
    lensPlanarDisk m hm c u 0 ∈
      Ioo (physicalTranslation m c.1 0 + (c.2.val : ℝ) + 1 / 2)
        (physicalTranslation m c.1 0 + (c.2.val : ℝ) + 3 / 2) := by
  have hu : lensRadialDisk m hm c u ∈ PositiveRadialDiskFilling.closedRayDisk (lensRadius m hm c.1 c.2) := by
    rw [← lensRadialDisk_range]
    exact ⟨u, rfl⟩
  rcases hu with hu | ⟨z, r, hr0, hr, hu⟩
  · have hzero : lensRadialDisk m hm c u = 0 := mem_singleton_iff.mp hu
    rw [lensPlanarDisk, hzero, map_zero, add_zero]
    change physicalTranslation m c.1 0 + (c.2.val : ℝ) + 1 ∈ _
    constructor <;> linarith
  · rw [lensPlanarDisk, hu, circlePoint_coordinates]
    change lensCenter m c.1 c.2 0 + r * (z : ℂ).re ∈ _
    exact radialLensPoint_axial_bounds m hm c.1 c.2 z r hr0.le hr

/-- Literal standard planar linear inclusion in actual native Pi three-space. -/
def physicalPlaneLinear : E2 →L[ℝ] Space :=
  (ContinuousLinearMap.pi
    (![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] : Fin 3 → Plane →L[ℝ] ℝ)).comp planeCoordinateMap

@[simp] theorem physicalPlaneLinear_apply (x : E2) : physicalPlaneLinear x = ![x 0, x 1, 0] := by
  ext i
  fin_cases i <;> rfl

theorem physicalPlaneLinear_injective : Injective physicalPlaneLinear := by
  intro x y heq
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
  ext i
  fin_cases i
  · simpa only [physicalPlaneLinear_apply, Matrix.cons_val_zero] using! congrArg (fun w : Space => w 0) heq
  · simpa only [physicalPlaneLinear_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using! congrArg (fun w : Space => w 1) heq

/-- The actual physical lens center at any literal requested height. -/
def lensCenterAtHeight (m : ℕ) (c : LensIndex m) (h : ℝ) : Space := ![lensCenter m c.1 c.2 0, lensCenter m c.1 c.2 1, h]

/-- Globally smooth actual radial-map extension into the physical plane at height h. -/
def lensSpaceMap (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) : E2 → Space :=
  StandardDiskSpaceImmersion.affineLift (lensCenterAtHeight m c h) physicalPlaneLinear (lensRadialDiffeomorph m hm c)

theorem lensSpaceMap_smooth (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    ContDiff ℝ ∞ (lensSpaceMap m hm c h) :=
  contDiff_const.add (physicalPlaneLinear.contDiff.comp (lensRadialDiffeomorph m hm c).contDiff)

theorem lensSpaceMap_fderiv_injective (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (x : E2) :
    Injective (fderiv ℝ (lensSpaceMap m hm c h) x) := by
  apply StandardDiskSpaceImmersion.affineLift_fderiv_injective _ _ physicalPlaneLinear_injective _ x
    ((lensRadialDiffeomorph m hm c).contDiff.differentiable (by simp) x)
  exact PositiveRadialDiskFilling.radialDiffeomorph_fderiv_injective _ _ _ x

theorem lensSpaceMap_injective (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    Injective (lensSpaceMap m hm c h) := by
  intro x y heq
  apply (lensRadialDiffeomorph m hm c).injective
  exact physicalPlaneLinear_injective (add_left_cancel heq)

/-- Actual physical disk on the unchanged standard disk manifold, at literal height h. -/
def lensSpaceDisk (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) : Disk → Space :=
  StandardDiskSpaceImmersion.restriction (lensSpaceMap m hm c h)

theorem lensSpaceDisk_isSmoothEmbedding (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (lensSpaceDisk m hm c h) :=
  StandardDiskSpaceImmersion.global_restriction_isSmoothEmbedding _ (lensSpaceMap_smooth m hm c h)
    (fun u => lensSpaceMap_fderiv_injective m hm c h u) (fun _ _ _ _ heq => lensSpaceMap_injective m hm c h heq)

/-- Pointwise formula with the original literal planar filling and literal height. -/
theorem lensSpaceDisk_formula (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (u : Disk) :
    lensSpaceDisk m hm c h u = ![lensPlanarDisk m hm c u 0, lensPlanarDisk m hm c u 1, h] := by
  rw [lensSpaceDisk, StandardDiskSpaceImmersion.restriction_apply]
  change lensCenterAtHeight m c h + physicalPlaneLinear (lensRadialDisk m hm c u) = _
  rw [physicalPlaneLinear_apply]
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [lensCenterAtHeight]

theorem lensSpaceDisk_height (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (u : Disk) :
    lensSpaceDisk m hm c h u 2 = h := by
  rw [lensSpaceDisk_formula]
  rfl

theorem lensSpaceDisk_boundary (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (z : Circle) :
    lensSpaceDisk m hm c h (boundaryCircle z) =
      ![actualSeifertCircle m hm (some c) ((lensDirection m hm c.1 c.2).symm z) 0,
        actualSeifertCircle m hm (some c) ((lensDirection m hm c.1 c.2).symm z) 1, h] := by
  rw [lensSpaceDisk_formula, lensPlanarDisk_boundary]

theorem lensSpaceDisk_boundary_source (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (z : Circle) :
    lensSpaceDisk m hm c h (boundaryCircle (lensDirection m hm c.1 c.2 z)) =
      ![actualSeifertCircle m hm (some c) z 0, actualSeifertCircle m hm (some c) z 1, h] := by
  rw [lensSpaceDisk_formula, lensPlanarDisk_boundary_source]


/-- Actual distinct little-circle labels have disjoint open axial root slabs. -/
theorem rootSlab_label_unique (m : ℕ) (c d : LensIndex m) (x : ℝ)
    (hc : x ∈ Ioo (physicalTranslation m c.1 0 + (c.2.val : ℝ) + 1 / 2)
      (physicalTranslation m c.1 0 + (c.2.val : ℝ) + 3 / 2))
    (hd : x ∈ Ioo (physicalTranslation m d.1 0 + (d.2.val : ℝ) + 1 / 2)
      (physicalTranslation m d.1 0 + (d.2.val : ℝ) + 3 / 2)) : c = d := by
  rcases c with ⟨p, j⟩
  rcases d with ⟨q, k⟩
  by_cases hp : p = q
  · subst q
    by_cases hj : j = k
    · exact Prod.ext rfl hj
    · have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hreal : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        exfalso
        linarith [hc.2, hd.1]
      · have hreal : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        exfalso
        linarith [hd.2, hc.1]
  · have hjmax : (j.val : ℝ) + 2 ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show j.val + 2 ≤ 2 * m from by have h := j.isLt; omega)
    have hkmax : (k.val : ℝ) + 2 ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show k.val + 2 ≤ 2 * m from by have h := k.isLt; omega)
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    fin_cases p <;> fin_cases q
    · exact (hp rfl).elim
    · norm_num [physicalTranslation, width] at hc hd
      exfalso
      linarith [hc.2, hd.1]
    · norm_num [physicalTranslation, width] at hc hd
      exfalso
      linarith [hd.2, hc.1]
    · exact (hp rfl).elim

/-- Genuine injectivity of the whole disjoint family of CLOSED planar disks. -/
theorem lensPlanarDisks_joint_injective (m : ℕ) (hm : 0 < m) :
    Injective (fun q : LensIndex m × Disk => lensPlanarDisk m hm q.1 q.2) := by
  rintro ⟨c, u⟩ ⟨d, v⟩ heq
  change lensPlanarDisk m hm c u = lensPlanarDisk m hm d v at heq
  have hcd : c = d := rootSlab_label_unique m c d (lensPlanarDisk m hm c u 0)
    (lensPlanarDisk_axial_bounds m hm c u) (by rw [heq]; exact lensPlanarDisk_axial_bounds m hm d v)
  subst d
  exact Prod.ext rfl (lensPlanarDisk_injective m hm c heq)

/-- Actual physical disk collisions determine label, source and height, including the full closed boundary. -/
theorem lensSpaceDisk_collision_iff (m : ℕ) (hm : 0 < m) (c d : LensIndex m)
    (h k : ℝ) (u v : Disk) :
    lensSpaceDisk m hm c h u = lensSpaceDisk m hm d k v ↔ c = d ∧ u = v ∧ h = k := by
  constructor
  · intro heq
    have hheight : h = k := by
      simpa only [lensSpaceDisk_height] using congrArg (fun w : Space => w 2) heq
    have hplane : lensPlanarDisk m hm c u = lensPlanarDisk m hm d v := by
      rw [lensSpaceDisk_formula, lensSpaceDisk_formula] at heq
      ext i
      fin_cases i
      · simpa only [Matrix.cons_val_zero] using! congrArg (fun w : Space => w 0) heq
      · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using! congrArg (fun w : Space => w 1) heq
    have hpair : (c, u) = (d, v) := by
      apply lensPlanarDisks_joint_injective m hm
      exact hplane
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, hheight⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Whole closed physical disk images are disjoint for distinct actual little-circle labels, at any heights. -/
theorem lensSpaceDisk_ranges_disjoint (m : ℕ) (hm : 0 < m) (c d : LensIndex m)
    (h k : ℝ) (hcd : c ≠ d) : Disjoint (range (lensSpaceDisk m hm c h)) (range (lensSpaceDisk m hm d k)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨u, hu⟩ ⟨v, hv⟩
  exact hcd ((lensSpaceDisk_collision_iff m hm c d h k u v).mp (hu.trans hv.symm)).1

/-- The actual sphere-valued filling uses the proved positive standard-coordinate chart. -/
def lensSphereDisk (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) : Disk → OrientedSphereChart.S3 :=
  OrientedSphereChart.embedding ∘ lensSpaceDisk m hm c h

theorem lensSphereDisk_contMDiff (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (lensSphereDisk m hm c h) :=
  OrientedSphereChart.embedding.contMDiff.comp (lensSpaceDisk_isSmoothEmbedding m hm c h).contMDiff

/-- Literal target chart transport of an already proved actual normal form; no general immersion composition theorem is assumed. -/
theorem sphereLift_isImmersionAtOfComplement {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Disk → Space) (u : Disk)
    (hf : IsImmersionAtOfComplement F (𝓡∂ 2) 𝓘(ℝ,Space) ∞ f u) :
    IsImmersionAtOfComplement F (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) u := by
  let σ := stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole
  let C := OrientedSphereChart.targetCoordinates
  let c := ((σ.trans C.symm.toHomeomorph.toOpenPartialHomeomorph).trans hf.codChart).trans
    C.toHomeomorph.toOpenPartialHomeomorph
  have hσ : σ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ OrientedSphereChart.S3 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨KnotHolonomy.Unknotting.SphereChart.northPole, rfl⟩
  have hmem (y : Space) : OrientedSphereChart.embedding y ∈ σ.source := by
    rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
    exact σ.map_target (by simp [σ])
  have heval (y : Space) : σ (OrientedSphereChart.embedding y) = C y := by
    rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
    exact σ.right_inv (by simp [σ])
  have hsource (y : Space) : OrientedSphereChart.embedding y ∈ c.source ↔ y ∈ hf.codChart.source := by
    change (((OrientedSphereChart.embedding y ∈ σ.source ∧ σ (OrientedSphereChart.embedding y) ∈ univ) ∧
      C.symm (σ (OrientedSphereChart.embedding y)) ∈ hf.codChart.source) ∧
      hf.codChart (C.symm (σ (OrientedSphereChart.embedding y))) ∈ univ) ↔ _
    simp only [mem_univ, and_true, hmem y, heval y, ContinuousLinearEquiv.symm_apply_apply, true_and]
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ OrientedSphereChart.S3 := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ,Space) ∞ (C.symm ∘ σ) c.source :=
        C.symm.contDiff.contMDiff.comp_contMDiffOn
          ((contMDiffOn_of_mem_maximalAtlas hσ).mono (fun y hy => hy.1.1.1))
      have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ,Space) ∞ (hf.codChart ∘ C.symm ∘ σ) c.source :=
        (contMDiffOn_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).comp h1 (fun y hy => hy.1.2)
      exact C.contDiff.contMDiff.comp_contMDiffOn h2
    · have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ,Space) ∞ C.symm c.target := C.symm.contDiff.contMDiff.contMDiffOn
      have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ,Space) ∞ (hf.codChart.symm ∘ C.symm) c.target :=
        (contMDiffOn_symm_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).comp h1 (fun y hy => hy.2.1)
      have h3 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (C ∘ hf.codChart.symm ∘ C.symm) c.target :=
        C.contDiff.contMDiff.comp_contMDiffOn h2
      exact (contMDiffOn_symm_of_mem_maximalAtlas hσ).comp h3 (fun y hy => hy.2.2.2)
  have hmap : MapsTo (OrientedSphereChart.embedding ∘ f) hf.domChart.source c.source := by
    intro y hy
    exact (hsource (f y)).mpr (hf.mapsto_domChart_source_codChart_source hy)
  apply IsImmersionAtOfComplement.mk_of_charts (hf.equiv.trans C) hf.domChart c hf.mem_domChart_source
    (hmap hf.mem_domChart_source) hf.domChart_mem_maximalAtlas hc hmap
  intro x hx
  have hnormal := hf.writtenInCharts hx
  change hf.codChart (f ((hf.domChart.extend (𝓡∂ 2)).symm x)) = hf.equiv (x, 0) at hnormal
  change C (hf.codChart (C.symm (σ (OrientedSphereChart.embedding
    (f ((hf.domChart.extend (𝓡∂ 2)).symm x)))))) = C (hf.equiv (x, 0))
  rw [heval, ContinuousLinearEquiv.symm_apply_apply, hnormal]

/-- Genuine native S3 normal form at all source points, including every boundary point. -/
theorem lensSphereDisk_isImmersionOfComplement (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    IsImmersionOfComplement ℝ (𝓡∂ 2) (𝓡 3) ∞ (lensSphereDisk m hm c h) := by
  intro u
  exact sphereLift_isImmersionAtOfComplement _ u
    (StandardDiskSpaceImmersion.global_restriction_isImmersionAtOfComplement _
      (lensSpaceMap_smooth m hm c h) u (lensSpaceMap_fderiv_injective m hm c h u))

theorem lensSphereDisk_isSmoothEmbedding (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (lensSphereDisk m hm c h) :=
  ⟨(lensSphereDisk_isImmersionOfComplement m hm c h).isImmersion,
    OrientedSphereChart.chartMap_isEmbedding.comp (lensSpaceDisk_isSmoothEmbedding m hm c h).isEmbedding⟩

/-- Literal actual little Circle at its requested height, with the original source unchanged. -/
def lensBoundaryAtHeight (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (z : Circle) : OrientedSphereChart.S3 :=
  OrientedSphereChart.embedding ![actualSeifertCircle m hm (some c) z 0, actualSeifertCircle m hm (some c) z 1, h]

theorem lensSphereDisk_boundary (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (z : Circle) :
    lensSphereDisk m hm c h (boundaryCircle z) = lensBoundaryAtHeight m hm c h ((lensDirection m hm c.1 c.2).symm z) := by
  change OrientedSphereChart.embedding (lensSpaceDisk m hm c h (boundaryCircle z)) = _
  rw [lensSpaceDisk_boundary]
  rfl

theorem lensSphereDisk_boundary_source (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (z : Circle) :
    lensSphereDisk m hm c h (boundaryCircle (lensDirection m hm c.1 c.2 z)) = lensBoundaryAtHeight m hm c h z := by
  change OrientedSphereChart.embedding (lensSpaceDisk m hm c h (boundaryCircle (lensDirection m hm c.1 c.2 z))) = _
  rw [lensSpaceDisk_boundary_source]
  rfl

theorem lensSphereDisk_collision_iff (m : ℕ) (hm : 0 < m) (c d : LensIndex m)
    (h k : ℝ) (u v : Disk) :
    lensSphereDisk m hm c h u = lensSphereDisk m hm d k v ↔ c = d ∧ u = v ∧ h = k := by
  change OrientedSphereChart.chartMap (lensSpaceDisk m hm c h u) =
    OrientedSphereChart.chartMap (lensSpaceDisk m hm d k v) ↔ _
  rw [OrientedSphereChart.chartMap_injective.eq_iff, lensSpaceDisk_collision_iff]

/-- Actual whole CLOSED sphere-disk images are separated; no boundary-to-interior inference is used. -/
theorem lensSphereDisk_ranges_disjoint (m : ℕ) (hm : 0 < m) (c d : LensIndex m)
    (h k : ℝ) (hcd : c ≠ d) : Disjoint (range (lensSphereDisk m hm c h)) (range (lensSphereDisk m hm d k)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨u, hu⟩ ⟨v, hv⟩
  exact hcd ((lensSphereDisk_collision_iff m hm c d h k u v).mp (hu.trans hv.symm)).1

/-- The actual intrinsic-interior images are separated as a consequence of complete closed-image separation. -/
theorem lensSphereDisk_interior_images_disjoint (m : ℕ) (hm : 0 < m) (c d : LensIndex m)
    (h k : ℝ) (hcd : c ≠ d) :
    Disjoint (lensSphereDisk m hm c h '' (𝓡∂ 2).interior Disk)
      (lensSphereDisk m hm d k '' (𝓡∂ 2).interior Disk) :=
  (lensSphereDisk_ranges_disjoint m hm c d h k hcd).mono (image_subset_range _ _) (image_subset_range _ _)

/-- Actual positive radial source Jacobian in the fixed ordered real/imaginary disk coordinates. -/
theorem lensRadialDiffeomorph_sourceJacobian_pos (m : ℕ) (hm : 0 < m) (c : LensIndex m) (x : E2) :
    0 < RadialDiskReparametrization.sourceJacobian (lensRadialDiffeomorph m hm c) x :=
  PositiveRadialDiskFilling.radialDiffeomorph_sourceJacobian_pos _ _ _ x

/-- Exact actual positive-chart coordinates of the sphere-valued filling. -/
theorem lensSphereDisk_stereographic (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (u : Disk) :
    stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole (lensSphereDisk m hm c h u) =
      OrientedSphereChart.targetCoordinates (lensSpaceDisk m hm c h u) := by
  change stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole
    (OrientedSphereChart.chartMap (lensSpaceDisk m hm c h u)) = _
  rw [OrientedSphereChart.chartMap_stereographic]
  exact (stereographic' 3 KnotHolonomy.Unknotting.SphereChart.northPole).right_inv (by simp)

/-- Actual native sphere-valued differential is injective even at disk boundary points. -/
theorem lensSphereDisk_mfderiv_injective (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (u : Disk) :
    Injective (mfderiv (𝓡∂ 2) (𝓡 3) (lensSphereDisk m hm c h) u) :=
  (lensSphereDisk_isSmoothEmbedding m hm c h).isImmersion.mfderiv_injective (by simp) u

/-- Actual intrinsic sphere-valued differential has rank two on the entire unchanged closed disk. -/
theorem lensSphereDisk_rank_two (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (u : Disk) :
    Module.finrank ℝ (mfderiv (𝓡∂ 2) (𝓡 3) (lensSphereDisk m hm c h) u).range = 2 := by
  rw [LinearMap.finrank_range_of_inj (lensSphereDisk_mfderiv_injective m hm c h u)]
  exact tangent_dimension u

/-- Actual fixed-complement normal forms transport globally through the explicit positive sphere chart. -/
theorem positiveChart_isImmersionOfComplement (f : Disk → Space)
    (hf : IsImmersionOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ,Space) ∞ f) :
    IsImmersionOfComplement ℝ (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) :=
  fun u => sphereLift_isImmersionAtOfComplement f u (hf u)

/-- Genuine smooth embedding transport uses actual normal forms and actual topology. -/
theorem positiveChart_isSmoothEmbedding_of_complement (f : Disk → Space)
    (hf : IsImmersionOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ,Space) ∞ f) (hi : IsEmbedding f) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) :=
  ⟨(positiveChart_isImmersionOfComplement f hf).isImmersion, OrientedSphereChart.chartMap_isEmbedding.comp hi⟩

/-- An actual globally smooth regular/injective ambient disk extension gives a genuine native positive-chart sphere disk. -/
theorem positiveChart_restriction_isSmoothEmbedding (f : E2 → Space) (hf : ContDiff ℝ ∞ f)
    (hreg : ∀ u : Disk, Injective (fderiv ℝ f (inclusion u))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ StandardDiskSpaceImmersion.restriction f) :=
  positiveChart_isSmoothEmbedding_of_complement _
    (StandardDiskSpaceImmersion.global_restriction_isImmersionOfComplement f hf hreg)
    (StandardDiskSpaceImmersion.global_restriction_isSmoothEmbedding f hf hreg hinj).isEmbedding

/-- The ENTIRE actual sphere image below height h avoids every actual closed lens disk at height h. -/
theorem lensSphereDisk_disjoint_of_below_height (m : ℕ) (hm : 0 < m) (c : LensIndex m)
    (h : ℝ) (f : Disk → Space) (hf : ∀ u, f u 2 < h) :
    Disjoint (range (OrientedSphereChart.embedding ∘ f)) (range (lensSphereDisk m hm c h)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨u, hu⟩ ⟨v, hv⟩
  have he : f u = lensSpaceDisk m hm c h v := OrientedSphereChart.chartMap_injective (hu.trans hv.symm)
  have hh : f u 2 = h := by
    simpa only [lensSpaceDisk_height] using congrArg (fun x : Space => x 2) he
  have hb := hf u
  rw [hh] at hb
  exact lt_irrefl h hb

/-- The actual source immersion complement is retained, including a complement chosen by an existing native immersion proof. -/
theorem positiveChart_isImmersion (f : Disk → Space) (hf : IsImmersion (𝓡∂ 2) 𝓘(ℝ,Space) ∞ f) :
    IsImmersion (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) := by
  refine ⟨hf.complement, by infer_instance, by infer_instance, ?_⟩
  intro u
  exact sphereLift_isImmersionAtOfComplement f u (hf.isImmersionOfComplement_complement u)

/-- Native smooth embedding transport preserves the actual proved normal form, without assuming its sphere-valued conclusion. -/
theorem positiveChart_isSmoothEmbedding (f : Disk → Space) (hf : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ f) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ f) :=
  ⟨positiveChart_isImmersion f hf.isImmersion, OrientedSphereChart.chartMap_isEmbedding.comp hf.isEmbedding⟩

/-- An actual open-neighborhood regular/injective ambient extension gives a genuine native S3 disk with the SAME restriction. -/
theorem positiveChart_restriction_isSmoothEmbedding_on (f : E2 → Space) (U : Set E2) (hU : IsOpen U)
    (hDU : closedD2 ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ u : Disk, Injective (fderiv ℝ f (inclusion u))) (hinj : InjOn f closedD2) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (OrientedSphereChart.embedding ∘ StandardDiskSpaceImmersion.restriction f) :=
  positiveChart_isSmoothEmbedding _
    (StandardDiskSpaceImmersion.restriction_isSmoothEmbedding f U hU hDU hf hreg hinj)

/-- The literal phase cosine is nonzero at EVERY point of each complete closed little disk. -/
theorem lensPlanarDisk_cosine_ne_zero (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) :
    Real.cos (fullPhase m (lensPlanarDisk m hm c u 0 - physicalTranslation m c.1 0)) ≠ 0 := by
  apply cosine_ne_zero_between_adjacent m c.2
  have hx := lensPlanarDisk_axial_bounds m hm c u
  constructor <;> linarith [hx.1, hx.2]

/-- Literal absolute cosine on the actual complete closed planar disk footprint. -/
def closedLensCosine (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) : ℝ :=
  |Real.cos (fullPhase m (lensPlanarDisk m hm c u 0 - physicalTranslation m c.1 0))|

theorem closedLensCosine_continuous (m : ℕ) (hm : 0 < m) (c : LensIndex m) :
    Continuous (closedLensCosine m hm c) := by
  have hx : Continuous (fun u : Disk => lensPlanarDisk m hm c u 0 - physicalTranslation m c.1 0) :=
    ((continuous_apply 0).comp (lensPlanarDisk_contMDiff m hm c).continuous).sub continuous_const
  exact ((OrientedCrossingSmoothing.cosineCoordinate_smooth m).continuous.comp hx).abs

theorem closedLensCosine_pos (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) :
    0 < closedLensCosine m hm c u := abs_pos.mpr (lensPlanarDisk_cosine_ne_zero m hm c u)

/-- A genuine attained positive minimum over the finite union of ENTIRE closed disk footprints. -/
theorem exists_closedLensCosine_gap (m : ℕ) (hm : 0 < m) :
    ∃ g : ℝ, 0 < g ∧ ∀ (c : LensIndex m) (u : Disk), g ≤ closedLensCosine m hm c u := by
  let S : Set ℝ := ⋃ c : LensIndex m, range (closedLensCosine m hm c)
  have hS : IsCompact S := isCompact_iUnion (fun c => by
    simpa only [image_univ] using isCompact_univ.image (closedLensCosine_continuous m hm c))
  let c0 : LensIndex m := (0, ⟨0, by omega⟩)
  let u0 : Disk := ⟨0, by simp [closedD2]⟩
  have hSne : S.Nonempty := ⟨closedLensCosine m hm c0 u0, mem_iUnion.mpr ⟨c0, mem_range_self u0⟩⟩
  obtain ⟨g, hg⟩ := hS.exists_isLeast hSne
  have hgpos : 0 < g := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hg.1
    obtain ⟨u, hu⟩ := hc
    rw [← hu]
    exact closedLensCosine_pos m hm c u
  refine ⟨g, hgpos, fun c u => ?_⟩
  exact hg.2 (mem_iUnion.mpr ⟨c, mem_range_self u⟩)

/-- The actual selected positive full-footprint gap; no cap-radius estimate is assumed. -/
def footprintGap (m : ℕ) (hm : 0 < m) : ℝ := Classical.choose (exists_closedLensCosine_gap m hm)

theorem footprintGap_pos (m : ℕ) (hm : 0 < m) : 0 < footprintGap m hm :=
  (Classical.choose_spec (exists_closedLensCosine_gap m hm)).1

theorem footprintGap_le (m : ℕ) (hm : 0 < m) (c : LensIndex m) (u : Disk) :
    footprintGap m hm ≤ closedLensCosine m hm c u :=
  (Classical.choose_spec (exists_closedLensCosine_gap m hm)).2 c u

/-- An actual cosine-core support below half the gap avoids the complete CLOSED planar disk image. -/
theorem lensPlanarDisk_avoids_cosineCore (m : ℕ) (hm : 0 < m) (c : LensIndex m) (w : Plane)
    (hw : |Real.cos (fullPhase m (w 0 - physicalTranslation m c.1 0))| < footprintGap m hm / 2) :
    w ∉ range (lensPlanarDisk m hm c) := by
  rintro ⟨u, rfl⟩
  have hg := footprintGap_le m hm c u
  change footprintGap m hm ≤ |Real.cos (fullPhase m (lensPlanarDisk m hm c u 0 - physicalTranslation m c.1 0))| at hg
  linarith [footprintGap_pos m hm]

/-- The same actual support implication excludes every point of the complete physical closed disk, at any height. -/
theorem lensSpaceDisk_avoids_cosineCore (m : ℕ) (hm : 0 < m) (c : LensIndex m) (h : ℝ) (w : Space)
    (hw : |Real.cos (fullPhase m (w 0 - physicalTranslation m c.1 0))| < footprintGap m hm / 2) :
    w ∉ range (lensSpaceDisk m hm c h) := by
  rintro ⟨u, rfl⟩
  rw [lensSpaceDisk_formula] at hw
  simp only [Matrix.cons_val_zero] at hw
  have hg := footprintGap_le m hm c u
  change footprintGap m hm ≤ |Real.cos (fullPhase m (lensPlanarDisk m hm c u 0 - physicalTranslation m c.1 0))| at hg
  linarith [footprintGap_pos m hm]
end KnotHolonomy.Family.DoubleTwistSeifertLensFilling

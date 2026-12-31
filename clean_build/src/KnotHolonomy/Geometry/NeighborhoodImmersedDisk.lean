import KnotHolonomy.Geometry.NeighborhoodDiskExtension
import KnotHolonomy.Geometry.DoublePointTransversality
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Actual neighborhood-smooth proper and neat immersed disks

These coordinate types contain only actual regularity, boundary, and ordinary
self-transversality conditions. They do not assume finite double images or a
collar-straightening result. A frozen collared disk is actually neat, by one-sided
derivative uniqueness at its boundary. A genuine neighborhood-smooth disk also
has a globally smooth representative with exactly the same actual double-image
and positive-double-image sets. Intrinsic boundary charts and collar straightening
remain separate obligations.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry

/-- An actual proper disk smooth on one actual open Euclidean neighborhood.
Only ordinary transverse double points are allowed; finiteness is not assumed. -/
structure NeighborhoodProperImmersedDisk (K : Representative) where
  map : E2 → E4
  smoothDomain : Set E2
  smoothDomain_open : IsOpen smoothDomain
  closedD2_subset : closedD2 ⊆ smoothDomain
  smooth : ContDiffOn ℝ ∞ map smoothDomain
  regular : ∀ p ∈ closedD2, Function.Injective (fderiv ℝ map p)
  interior_mem : ∀ p ∈ interiorD2, ‖map p‖ < 1
  boundary_eq : ∀ z : Circle, map (circlePoint z) = ambientKnot K z
  noTriple : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ r ∈ interiorD2,
    map p = map q → map p = map r → p = q ∨ p = r ∨ q = r
  transverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
    p ≠ q → map p = map q →
      (fderiv ℝ map p).range ⊔ (fderiv ℝ map q).range = ⊤

/-- Neatness is the actual positive outward normal derivative at the boundary. -/
structure NeighborhoodNeatImmersedDisk (K : Representative)
    extends NeighborhoodProperImmersedDisk K where
  neat : ∀ z : Circle,
    0 < ⟪ambientKnot K z, fderiv ℝ map (circlePoint z) (circlePoint z)⟫_ℝ

variable {K : Representative}

/-- The actual boundary radial derivative follows from the one-sided literal
collar and uniqueness of differentiation within a nondegenerate closed interval. -/
theorem collared_boundary_radial_fderiv (D : ImmersedDisk K) (z : Circle) :
    fderiv ℝ D.map (circlePoint z) (circlePoint z) = ambientKnot K z := by
  have hOne : (1 : ℝ) ∈ Icc (1 - D.collarWidth) 1 := by
    constructor
    · linarith [D.collarWidth_pos]
    · rfl
  have hUnique : UniqueDiffWithinAt ℝ (Icc (1 - D.collarWidth) 1) 1 :=
    uniqueDiffOn_Icc (by linarith [D.collarWidth_pos]) 1 hOne
  have hActual : HasDerivAt (fun r : ℝ => D.map (r • circlePoint z))
      (fderiv ℝ D.map (circlePoint z) (circlePoint z)) 1 := by
    have hOuter : HasFDerivAt D.map (fderiv ℝ D.map (circlePoint z))
        ((fun r : ℝ => r • circlePoint z) 1) := by
      simpa only [one_smul] using
        (D.smooth.differentiable (by simp) (circlePoint z)).hasFDerivAt
    simpa only [Function.comp_def, id_eq, one_smul] using
      hOuter.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const (circlePoint z))
  have hRadial : HasDerivWithinAt (fun r : ℝ => r • ambientKnot K z)
      (ambientKnot K z) (Icc (1 - D.collarWidth) 1) 1 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (1 : ℝ)).smul_const (ambientKnot K z)).hasDerivWithinAt
  have hCollar : HasDerivWithinAt (fun r : ℝ => D.map (r • circlePoint z))
      (ambientKnot K z) (Icc (1 - D.collarWidth) 1) 1 :=
    hRadial.congr_of_mem (fun r hr => D.collar_eq r hr z) hOne
  exact (hActual.hasDerivWithinAt.derivWithin hUnique).symm.trans
    (hCollar.derivWithin hUnique)

/-- A frozen actual collared disk is a genuine proper neighborhood-smooth disk. -/
def NeighborhoodProperImmersedDisk.ofCollared (D : ImmersedDisk K) :
    NeighborhoodProperImmersedDisk K where
  map := D.map
  smoothDomain := univ
  smoothDomain_open := isOpen_univ
  closedD2_subset := subset_univ _
  smooth := D.smooth.contDiffOn
  regular := D.regular
  interior_mem := D.interior_mem
  boundary_eq := D.boundary_eq
  noTriple := D.noTriple
  transverse := fun p hp q hq hpq heq =>
    (DoublePointTransversality.doublePointDeterminant_ne_zero_iff D.map p q).mp
      (D.transverse p hp q hq hpq heq)

@[simp] theorem NeighborhoodProperImmersedDisk.ofCollared_map (D : ImmersedDisk K) :
    (NeighborhoodProperImmersedDisk.ofCollared D).map = D.map := rfl

/-- The actual collared-to-neat inclusion uses the proved actual radial derivative. -/
def NeighborhoodNeatImmersedDisk.ofCollared (D : ImmersedDisk K) :
    NeighborhoodNeatImmersedDisk K where
  toNeighborhoodProperImmersedDisk := NeighborhoodProperImmersedDisk.ofCollared D
  neat := by
    intro z
    change 0 < ⟪ambientKnot K z, fderiv ℝ D.map (circlePoint z) (circlePoint z)⟫_ℝ
    rw [collared_boundary_radial_fderiv D z, real_inner_self_eq_norm_sq, ambientKnot_norm]
    norm_num

@[simp] theorem NeighborhoodNeatImmersedDisk.ofCollared_map (D : ImmersedDisk K) :
    (NeighborhoodNeatImmersedDisk.ofCollared D).map = D.map := rfl

/-- Actual double-image sets only use the actual values on the standard disk. -/
theorem doubleImages_eq_of_eqOn_closedD2 {f g : E2 → E4} (hEq : EqOn f g closedD2) :
    doubleImages f = doubleImages g := by
  have hSub : ∀ {a b : E2 → E4}, EqOn a b closedD2 → doubleImages a ⊆ doubleImages b := by
    intro a b h x hx
    obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
    exact ⟨p, hp, q, hq, hpq,
      (h (interiorD2_subset_closedD2 hp)).symm.trans hpx,
      (h (interiorD2_subset_closedD2 hq)).symm.trans hqx⟩
  exact Subset.antisymm (hSub hEq) (hSub hEq.symm)

/-- Actual double-point determinants are unchanged when the two actual
Fréchet derivatives are unchanged. -/
theorem doublePointDeterminant_eq_of_fderiv_eq {f g : E2 → E4} {p q : E2}
    (hp : fderiv ℝ f p = fderiv ℝ g p) (hq : fderiv ℝ f q = fderiv ℝ g q) :
    doublePointDeterminant f p q = doublePointDeterminant g p q := by
  unfold doublePointDeterminant doublePointMatrix
  rw [hp, hq]

/-- Actual positive-double-image sets are preserved by actual value and
actual derivative equality on the disk, with the fixed ambient orientation. -/
theorem positiveDoubleImages_eq_of_eqOn_closedD2 {f g : E2 → E4}
    (hEq : EqOn f g closedD2) (hDeriv : EqOn (fderiv ℝ f) (fderiv ℝ g) closedD2) :
    positiveDoubleImages f = positiveDoubleImages g := by
  have hSub : ∀ {a b : E2 → E4}, EqOn a b closedD2 →
      EqOn (fderiv ℝ a) (fderiv ℝ b) closedD2 → positiveDoubleImages a ⊆ positiveDoubleImages b := by
    intro a b h hd x hx
    obtain ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩ := hx
    have hdet := doublePointDeterminant_eq_of_fderiv_eq
      (hd (interiorD2_subset_closedD2 hp)) (hd (interiorD2_subset_closedD2 hq))
    rw [hdet] at hpos
    exact ⟨p, hp, q, hq, hpq,
      (h (interiorD2_subset_closedD2 hp)).symm.trans hpx,
      (h (interiorD2_subset_closedD2 hq)).symm.trans hqx, hpos⟩
  exact Subset.antisymm (hSub hEq hDeriv) (hSub hEq.symm hDeriv.symm)

/-- Replace only the off-disk extension while proving all actual proper-disk
fields from equality of actual values and derivatives on the closed disk. -/
def NeighborhoodProperImmersedDisk.withGlobalMap (D : NeighborhoodProperImmersedDisk K)
    (F : E2 → E4) (hF : ContDiff ℝ ∞ F) (hEq : EqOn F D.map closedD2)
    (hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2) :
    NeighborhoodProperImmersedDisk K where
  map := F
  smoothDomain := univ
  smoothDomain_open := isOpen_univ
  closedD2_subset := subset_univ _
  smooth := hF.contDiffOn
  regular := by
    intro p hp
    rw [hDeriv hp]
    exact D.regular p hp
  interior_mem := by
    intro p hp
    rw [hEq (interiorD2_subset_closedD2 hp)]
    exact D.interior_mem p hp
  boundary_eq := fun z => (hEq (circlePoint_mem_closedD2 z)).trans (D.boundary_eq z)
  noTriple := by
    intro p hp q hq r hr hpq hpr
    exact D.noTriple p hp q hq r hr
      ((hEq (interiorD2_subset_closedD2 hp)).symm.trans
        (hpq.trans (hEq (interiorD2_subset_closedD2 hq))))
      ((hEq (interiorD2_subset_closedD2 hp)).symm.trans
        (hpr.trans (hEq (interiorD2_subset_closedD2 hr))))
  transverse := by
    intro p hp q hq hpq heq
    rw [hDeriv (interiorD2_subset_closedD2 hp), hDeriv (interiorD2_subset_closedD2 hq)]
    exact D.transverse p hp q hq hpq
      ((hEq (interiorD2_subset_closedD2 hp)).symm.trans
        (heq.trans (hEq (interiorD2_subset_closedD2 hq))))

@[simp] theorem NeighborhoodProperImmersedDisk.withGlobalMap_map
    (D : NeighborhoodProperImmersedDisk K) (F : E2 → E4) (hF : ContDiff ℝ ∞ F)
    (hEq : EqOn F D.map closedD2) (hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2) :
    (D.withGlobalMap F hF hEq hDeriv).map = F := rfl

/-- The same actual first-derivative equality preserves actual neatness. -/
def NeighborhoodNeatImmersedDisk.withGlobalMap (D : NeighborhoodNeatImmersedDisk K)
    (F : E2 → E4) (hF : ContDiff ℝ ∞ F) (hEq : EqOn F D.map closedD2)
    (hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2) :
    NeighborhoodNeatImmersedDisk K where
  toNeighborhoodProperImmersedDisk :=
    D.toNeighborhoodProperImmersedDisk.withGlobalMap F hF hEq hDeriv
  neat := by
    intro z
    change 0 < ⟪ambientKnot K z, fderiv ℝ F (circlePoint z) (circlePoint z)⟫_ℝ
    rw [hDeriv (circlePoint_mem_closedD2 z)]
    exact D.neat z

@[simp] theorem NeighborhoodNeatImmersedDisk.withGlobalMap_map
    (D : NeighborhoodNeatImmersedDisk K) (F : E2 → E4) (hF : ContDiff ℝ ∞ F)
    (hEq : EqOn F D.map closedD2) (hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2) :
    (D.withGlobalMap F hF hEq hDeriv).map = F := rfl

/-- A proper neighborhood-smooth disk has an actual globally C∞ representative
with unchanged actual values, derivatives, double images, and positive images. -/
theorem NeighborhoodProperImmersedDisk.exists_globalRepresentative
    (D : NeighborhoodProperImmersedDisk K) :
    ∃ G : NeighborhoodProperImmersedDisk K, ContDiff ℝ ∞ G.map ∧ HasCompactSupport G.map ∧
      EqOn G.map D.map closedD2 ∧ EqOn (fderiv ℝ G.map) (fderiv ℝ D.map) closedD2 ∧
      doubleImages G.map = doubleImages D.map ∧
      positiveDoubleImages G.map = positiveDoubleImages D.map := by
  obtain ⟨F, hF, hCompact, V, _, hDV, _, hEqV, hDerivV⟩ :=
    NeighborhoodDiskExtension.exists_global_smooth_extension_eq_near_closedD2_with_fderiv
      D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth
  have hEq : EqOn F D.map closedD2 := hEqV.mono hDV
  have hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2 := hDerivV.mono hDV
  exact ⟨D.withGlobalMap F hF hEq hDeriv, hF, hCompact, hEq, hDeriv,
    doubleImages_eq_of_eqOn_closedD2 hEq,
    positiveDoubleImages_eq_of_eqOn_closedD2 hEq hDeriv⟩

/-- The globally C∞ representative also preserves the actual neat boundary
condition, without introducing a radial collar assumption. -/
theorem NeighborhoodNeatImmersedDisk.exists_globalRepresentative
    (D : NeighborhoodNeatImmersedDisk K) :
    ∃ G : NeighborhoodNeatImmersedDisk K, ContDiff ℝ ∞ G.map ∧ HasCompactSupport G.map ∧
      EqOn G.map D.map closedD2 ∧ EqOn (fderiv ℝ G.map) (fderiv ℝ D.map) closedD2 ∧
      doubleImages G.map = doubleImages D.map ∧
      positiveDoubleImages G.map = positiveDoubleImages D.map := by
  obtain ⟨F, hF, hCompact, V, _, hDV, _, hEqV, hDerivV⟩ :=
    NeighborhoodDiskExtension.exists_global_smooth_extension_eq_near_closedD2_with_fderiv
      D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth
  have hEq : EqOn F D.map closedD2 := hEqV.mono hDV
  have hDeriv : EqOn (fderiv ℝ F) (fderiv ℝ D.map) closedD2 := hDerivV.mono hDV
  exact ⟨D.withGlobalMap F hF hEq hDeriv, hF, hCompact, hEq, hDeriv,
    doubleImages_eq_of_eqOn_closedD2 hEq,
    positiveDoubleImages_eq_of_eqOn_closedD2 hEq hDeriv⟩

end KnotHolonomy.Geometry.NeighborhoodImmersedDisk

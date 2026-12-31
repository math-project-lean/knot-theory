import Independent0702.RadialBoundaryPerturbation
import Independent0702.SupportedDiskDefiner
import Independent0702.ImmersionPersistence
import Independent0702.CompactCoincidencePersistence
import Independent0702.CompactImmersionRegularity
import Independent0702.CoreCoincidenceTransport
import KnotHolonomy.Geometry.IntrinsicImmersedDisk
import KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
import KnotHolonomy.Geometry.NeatDiskCollarStraightening

/-!
# Neatification of every intrinsic proper immersed disk

The actual map changes only outside a strict core containing every original
coincidence. Compact persistence excludes new outer coincidences, while the
supported scalar increases the actual outward boundary pairing by 2 epsilon.
The literal representative and both frozen signed-image definitions are kept.

SOURCE_ONLY: this author has not run Lean. Root owns native validation.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace Manifold

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Independent0702.NeighborhoodNeatification

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Geometry.StandardDiskManifold
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.ImmersedDiskFiniteness
open KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
open Independent0702.RadialBoundaryPerturbation
open Independent0702.SupportedDiskDefiner hiding E2

/-- Every original intrinsic proper disk admits an actual neighborhood-smooth
neat disk, fixing its literal knot and preserving both actual image sets. -/
theorem exists_neat_same_images (K : Representative)
    (D : IntrinsicProperImmersedDisk K) :
    ∃ N : NeighborhoodNeatImmersedDisk K,
      doubleImages N.map = intrinsicDoubleImages D.map ∧
      positiveDoubleImages N.map = intrinsicPositiveDoubleImages D.map := by
  classical
  let f : E2 → E4 := D.toNeighborhood.map
  have hf : ContDiff ℝ ∞ f := D.toNeighborhood_smooth
  have hft : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0 := by
    intro p hp q hq hpq heq
    exact (KnotHolonomy.Geometry.DoublePointTransversality.doublePointDeterminant_ne_zero_iff f p q).mpr
        (D.toNeighborhood.transverse p hp q hq hpq heq)
  obtain ⟨r₀, hr₀, hOldCore, hOldSep, _, _⟩ :=
    exists_boundary_separation K f hf D.toNeighborhood.regular
      D.toNeighborhood.boundary_eq D.toNeighborhood.interior_mem hft
  let a : ℝ := (r₀ + 1) / 2
  let b : ℝ := (a + 1) / 2
  have hra : r₀ < a := by dsimp [a]; linarith [hr₀.2]
  have ha1 : a < 1 := by dsimp [a]; linarith [hr₀.2]
  have ha : 0 < a := hr₀.1.trans hra
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  let ρ : E2 → ℝ := rho a b
  have hρ : ContDiff ℝ ∞ ρ := rho_contDiff a b
  let H : ℝ × E2 → E4 := fun q => radialPerturb q.1 ρ f q.2
  have hH : ContDiff ℝ ∞ H := contDiff_radialPerturb_joint hρ hf
  have hH0 : (fun p : E2 => H (0, p)) = f := by
    funext p
    exact congrFun (radialPerturb_zero ρ f) p
  have hregular0 : ∀ p ∈ closedD2,
      Injective (fderiv ℝ (fun x : E2 => H (0, x)) p) := by
    rw [hH0]
    exact D.toNeighborhood.regular
  have hRegular := CompactImmersionRegularity.compact_slice_fderiv_eventually_injective
    H hH closedD2_isCompact hregular0
  let X := {p : E2 // p ∈ closedD2}
  letI : CompactSpace X := isCompact_iff_compactSpace.mp closedD2_isCompact
  let A : Set X := {p | r₀ ≤ ‖(p : E2)‖}
  let HX : ℝ × X → E4 := fun q => H (q.1, (q.2 : E2))
  have hHX : Continuous HX :=
    hH.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hA : IsClosed A :=
    isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  have hOuter0 : ∀ p ∈ A, ∀ q : X, HX (0, p) = HX (0, q) → p = q := by
    intro p hp q heq
    apply Subtype.ext
    have heq' : f (p : E2) = f (q : E2) := by
      exact (congrFun hH0 (p : E2)).symm.trans (heq.trans (congrFun hH0 (q : E2)))
    exact hOldSep p ⟨p.property, hp⟩ q q.property heq'
  have hLocal : ∀ p : X, ∃ U : Set X, U ∈ 𝓝 p ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), InjOn (fun q => HX (ε, q)) U := by
    intro p
    obtain ⟨U, hU, hpU, hUinj⟩ :=
      ImmersionPersistence.exists_uniform_local_injOn H hH p (hregular0 p p.property)
    refine ⟨Subtype.val ⁻¹' U,
      (hU.preimage continuous_subtype_val).mem_nhds hpU, ?_⟩
    filter_upwards [hUinj] with ε hε
    intro q hq s hs hqs
    exact Subtype.ext (hε hq hs hqs)
  have hOuter := CompactCoincidencePersistence.eventually_outer_separated_of_local_injOn
    hHX hA hOuter0 hLocal
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hRegular.and hOuter)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεball : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact half_lt_self hδ
  have hGood := hsmall hεball
  let g : E2 → E4 := fun p => H (ε, p)
  have hg : ContDiff ℝ ∞ g := contDiff_radialPerturb hρ hf ε
  have hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ g p) := hGood.1
  have hSep : ∀ p ∈ closedD2, r₀ ≤ ‖p‖ → ∀ q ∈ closedD2,
      g p = g q → p = q := by
    intro p hp hpA q hq heq
    have he : (⟨p, hp⟩ : X) = ⟨q, hq⟩ := hGood.2 ⟨p, hp⟩ hpA ⟨q, hq⟩ heq
    exact congrArg Subtype.val he
  have hfCore : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → ‖p‖ < r₀ ∧ ‖q‖ < r₀ := by
    intro p hp q hq hpq heq
    exact hOldCore p (interiorD2_subset_closedD2 hp)
      q (interiorD2_subset_closedD2 hq) hpq heq
  have hgCore : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → g p = g q → ‖p‖ < r₀ ∧ ‖q‖ < r₀ := by
    intro p hp q hq hpq heq
    exact CoreCoincidenceTransport.coincidence_core_of_outer_separated
      hSep hp hq hpq heq
  have hVal : ∀ p : E2, ‖p‖ < a → g p = f p := by
    intro p hp
    exact radialPerturb_eq_of_rho_eq_zero (rho_eq_zero_of_norm_lt ha hab hp)
  have hJet : ∀ p : E2, ‖p‖ < a → fderiv ℝ g p = fderiv ℝ f p := by
    intro p hp
    have heq : g =ᶠ[𝓝 p] f := by
      filter_upwards [rho_eventuallyEq_zero ha hab hp] with q hq
      exact radialPerturb_eq_of_rho_eq_zero hq
    exact heq.fderiv_eq
  have hNoTriple := CoreCoincidenceTransport.noTriple
    hgCore hra hVal D.toNeighborhood.noTriple
  have hTransverse := CoreCoincidenceTransport.transverse
    hgCore hra hVal hJet D.toNeighborhood.transverse
  let N : NeighborhoodNeatImmersedDisk K :=
    { map := g
      smoothDomain := univ
      smoothDomain_open := isOpen_univ
      closedD2_subset := subset_univ _
      smooth := hg.contDiffOn
      regular := hregular
      interior_mem := by
        intro p hp
        have hp1 : ‖p‖ < 1 := by
          simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hp
        exact (norm_radialPerturb_le (ε := ε) (ρ := ρ) (f := f) (p := p)
          hε.le (rho_nonneg a b hp1.le)).trans_lt
          (D.toNeighborhood.interior_mem p hp)
      boundary_eq := by
        intro z
        exact (radialPerturb_eq_of_rho_eq_zero
          (rho_eq_zero_of_norm_eq_one a b (circlePoint_norm z))).trans
            (D.toNeighborhood.boundary_eq z)
      noTriple := hNoTriple
      transverse := hTransverse
      neat := by
        intro z
        have hB : f (circlePoint z) = ambientKnot K z := D.toNeighborhood.boundary_eq z
        have hnorm : ‖f (circlePoint z)‖ = 1 := by rw [hB, ambientKnot_norm]
        have hnormal : 0 ≤ ⟪ambientKnot K z,
            fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ := by
          change 0 ≤ ⟪ambientKnot K z,
            fderiv ℝ D.toNeighborhood.map (↑(boundaryCircle z) : E2) (circlePoint z)⟫_ℝ
          rw [D.toNeighborhood_derivative (boundaryCircle z)]
          exact D.boundaryNormalPairing_nonneg z
        have hinner : 0 ≤ ⟪f (circlePoint z),
            fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ := by
          simpa only [hB] using hnormal
        change 0 < ⟪ambientKnot K z,
          fderiv ℝ (radialPerturb ε ρ f) (circlePoint z) (circlePoint z)⟫_ℝ
        rw [← hB]
        exact inner_fderiv_radialPerturb_pos
          (hρ.differentiable (by simp) _) (hf.differentiable (by simp) _)
          (rho_eq_zero_of_norm_eq_one a b (circlePoint_norm z))
          (fderiv_rho_apply_self_of_norm_eq_one ha hab hb (circlePoint_norm z))
          hnorm hinner hε (by norm_num : (0 : ℝ) < 2) }
  refine ⟨N, ?_, ?_⟩
  · exact (CoreCoincidenceTransport.doubleImages_eq hfCore hgCore hra hVal).trans
      D.toNeighborhood_images.1.symm
  · exact (CoreCoincidenceTransport.positiveDoubleImages_eq
      hfCore hgCore hra hVal hJet).trans D.toNeighborhood_images.2.symm

end Independent0702.NeighborhoodNeatification





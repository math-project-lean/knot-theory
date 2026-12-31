import KnotHolonomy.Geometry.OrientedSphereChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.UniformSpace.Compact

/-! Fixed R-partial-3 to E4 compact transverse secant development.
No native execution before Root model gate and registration.
This source draft contains the algebraic, within-halfspace, chart and compactness
proofs for the full fixed-model public contract; native elaboration is pending.
Only the supplied smooth inclusion and continuous conormal are used. -/

noncomputable section
open Set Function Filter
open scoped _root_.Topology Manifold ContDiff Uniformity
open KnotHolonomy.Unknotting.SphereChart (E4)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Quantitative core: a small two-point linearization remainder and a nearby
conormal turn an injective-linear-model lower bound into an ambient chord bound. -/
private theorem conormal_chord_bound
    (L : E3 →L[ℝ] E4) (alpha beta : E4 →L[ℝ] ℝ)
    (d : E3) (w : E4) (K rho eta : ℝ)
    (hK : 0 ≤ K) (hrho : 0 ≤ rho) (heta : 0 ≤ eta)
    (hlower : ‖d‖ ≤ K * ‖L d‖)
    (herror : ‖w - L d‖ ≤ rho * ‖d‖)
    (hsmall : 2 * K * rho ≤ 1)
    (hscaled : 2 * K * ‖beta‖ * rho ≤ eta / 2)
    (halpha : ‖alpha - beta‖ ≤ eta / 2)
    (hann : beta.comp L = 0) :
    |alpha w| ≤ eta * ‖w‖ := by
  have htriangle : ‖L d‖ ≤ ‖w‖ + ‖w - L d‖ := by
    calc
      ‖L d‖ = ‖w - (w - L d)‖ := by congr 1; abel
      _ ≤ ‖w‖ + ‖w - L d‖ := norm_sub_le _ _
  have hsource : ‖d‖ ≤ 2 * K * ‖w‖ := by
    have hmul := mul_le_mul_of_nonneg_left htriangle hK
    have hmulerr := mul_le_mul_of_nonneg_left herror hK
    have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg d)
    nlinarith [norm_nonneg d]
  have hzero : beta (L d) = 0 := by
    have hz := congrArg (fun f : E3 →L[ℝ] ℝ => f d) hann
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] using hz
  have hsplit : alpha w = (alpha - beta) w + beta (w - L d) := by
    simp only [ContinuousLinearMap.sub_apply, map_sub, hzero]
    ring
  have hnalpha : ‖(alpha - beta) w‖ ≤ (eta / 2) * ‖w‖ := by
    exact ((alpha - beta).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right halpha (norm_nonneg w))
  have hnbeta : ‖beta (w - L d)‖ ≤ (eta / 2) * ‖w‖ := by
    calc
      ‖beta (w - L d)‖ ≤ ‖beta‖ * ‖w - L d‖ := beta.le_opNorm _
      _ ≤ ‖beta‖ * (rho * ‖d‖) :=
        mul_le_mul_of_nonneg_left herror (norm_nonneg beta)
      _ ≤ ‖beta‖ * (rho * (2 * K * ‖w‖)) := by
        gcongr
      _ = (2 * K * ‖beta‖ * rho) * ‖w‖ := by ring
      _ ≤ (eta / 2) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hscaled (norm_nonneg w)
  rw [hsplit, ← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (by nlinarith)


/-- Local C1-within calculation. The only set geometry used is convexity; the
actual application is the fixed Euclidean halfspace intersected with a ball. -/
private theorem local_within_conormal_secant
    (g : E3 → E4) (a : E3 → (E4 →L[ℝ] ℝ)) (S : Set E3) (q : E3)
    (hq : q ∈ S) (hS : Convex ℝ S) (hUnique : UniqueDiffWithinAt ℝ S q)
    (hg : ContDiffWithinAt ℝ 1 g S q) (ha : ContinuousWithinAt a S q)
    (hL : Function.Injective (fderivWithin ℝ g S q))
    (hann : (a q).comp (fderivWithin ℝ g S q) = 0)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ S, ∀ v ∈ S,
      dist u q < r → dist v q < r →
      |a u (g v - g u)| ≤ eta * ‖g v - g u‖ := by
  classical
  let L : E3 →L[ℝ] E4 := fderivWithin ℝ g S q
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  let rho : ℝ := min (1 / (2 * (K : ℝ)))
    (eta / (4 * (K : ℝ) * (‖a q‖ + 1)))
  have hrho : 0 < rho := by
    apply lt_min
    · positivity
    · positivity
  have hsmall : 2 * (K : ℝ) * rho ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (K : ℝ))).mp
      (min_le_left (1 / (2 * (K : ℝ)))
        (eta / (4 * (K : ℝ) * (‖a q‖ + 1))))
    dsimp only [rho]
    nlinarith
  have hscaled : 2 * (K : ℝ) * ‖a q‖ * rho ≤ eta / 2 := by
    have h := (le_div_iff₀ (by positivity :
        0 < 4 * (K : ℝ) * (‖a q‖ + 1))).mp
      (min_le_right (1 / (2 * (K : ℝ)))
        (eta / (4 * (K : ℝ) * (‖a q‖ + 1))))
    change rho * (4 * (K : ℝ) * (‖a q‖ + 1)) ≤ eta at h
    have hnonneg : 0 ≤ (K : ℝ) * rho := mul_nonneg hKpos.le hrho.le
    nlinarith [norm_nonneg (a q)]
  obtain ⟨U, hU, hUS, hAnalytic, D, hD, hDcont⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).mp hg
  simp only [insert_eq_of_mem hq] at hU hUS
  have hqU : q ∈ U := mem_of_mem_nhdsWithin hq hU
  have hDq : D q = L := (hD q hqU).fderivWithin hUnique |>.symm
  have hDsmall : ∀ᶠ u in 𝓝[S] q, ‖D u - L‖ < rho := by
    simpa only [dist_eq_norm, hDq] using
      (Metric.continuousWithinAt_iff'.mp hDcont.continuousWithinAt) rho hrho
  have hasmall : ∀ᶠ u in 𝓝[S] q, ‖a u - a q‖ < eta / 2 := by
    simpa only [dist_eq_norm] using
      (Metric.continuousWithinAt_iff'.mp ha) (eta / 2) (half_pos heta)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem hU (inter_mem hDsmall hasmall))
  let T : Set E3 := Metric.ball q r ∩ S
  have hT : Convex ℝ T := (convex_ball q r).inter hS
  have hDT : ∀ u ∈ T, HasFDerivWithinAt g (D u) T u := by
    intro u hu
    exact (hD u (hsub hu).1).mono inter_subset_right
  have hDnorm : ∀ u ∈ T, ‖D u - L‖ ≤ rho := by
    intro u hu
    exact (hsub hu).2.1.le
  refine ⟨r, hr, ?_⟩
  intro u hu v hv hur hvr
  have huT : u ∈ T := ⟨hur, hu⟩
  have hvT : v ∈ T := ⟨hvr, hv⟩
  have hrem : ‖(g v - g u) - L (v - u)‖ ≤ rho * ‖v - u‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hDT hDnorm hT huT hvT
  have hlower : ‖v - u‖ ≤ (K : ℝ) * ‖L (v - u)‖ := by
    simpa only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] using
      hanti.le_mul_dist (v - u) 0
  exact conormal_chord_bound L (a u) (a q) (v - u) (g v - g u)
    (K : ℝ) rho eta hKpos.le hrho.le heta.le hlower hrem hsmall hscaled
    (hsub huT).2.2.le hann

/-- Compactness converts genuine source-local pair estimates to a common
ambient chord radius. This lemma uses only the existing topological embedding. -/
private theorem compact_embedding_pair_uniform
    {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (p : X → E4) (hp : Topology.IsEmbedding p)
    (R : X → X → Prop)
    (hlocal : ∀ x0, ∃ U ∈ 𝓝 x0, ∀ x ∈ U, ∀ y ∈ U, R x y) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ x y, dist (p x) (p y) < delta → R x y := by
  classical
  have hballs : ∀ x0, ∃ r > 0, ∀ x y,
      dist (p x) (p x0) < r → dist (p y) (p x0) < r → R x y := by
    intro x0
    obtain ⟨U, hU, hRU⟩ := hlocal x0
    obtain ⟨r, hr, hsub⟩ :=
      (hp.isInducing.basis_nhds Metric.nhds_basis_ball).mem_iff.mp hU
    exact ⟨r, hr, fun x y hx hy => hRU x (hsub hx) y (hsub hy)⟩
  choose r hr hR using hballs
  let U : X → Set E4 := fun i => Metric.ball (p i) (r i)
  have hK : IsCompact (Set.range p) := isCompact_range hp.continuous
  obtain ⟨V, hV, hcoverV⟩ := lebesgue_number_lemma (U := U) hK
    (fun _ => Metric.isOpen_ball) (by
      rintro a ⟨x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
  obtain ⟨delta, hdelta, hdeltaV⟩ := Metric.mem_uniformity_dist.mp hV
  refine ⟨delta, hdelta, ?_⟩
  intro x y hxy
  obtain ⟨i, hi⟩ := hcoverV (p x) (Set.mem_range_self x)
  have hxV : p x ∈ UniformSpace.ball (p x) V :=
    hdeltaV (by simpa only [dist_self] using hdelta)
  have hyV : p y ∈ UniformSpace.ball (p x) V := hdeltaV hxy
  exact hR i x y (hi hxV) (hi hyV)

/-- Uniform conormal two-point secant estimate for the fixed original boundary
model. No local graph, tubular neighborhood, flow or desired secant provider is
an input; all local estimates come from the actual smooth physical inclusion. -/
theorem compact_transverse_secant
    {W0 : Type u} [TopologicalSpace W0]
    [ChartedSpace (EuclideanHalfSpace 3) W0]
    [IsManifold (𝓡∂ 3) ∞ W0] [CompactSpace W0]
    (p : W0 → E4)
    (hp : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ p)
    (hemb : Topology.IsEmbedding p)
    (hrank : ∀ z : W0, Function.Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) p z))
    (alpha : W0 → (E4 →L[ℝ] ℝ)) (halpha : Continuous alpha)
    (hann : ∀ z : W0, (alpha z).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) p z) = 0) :
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ z z' : W0, ‖p z' - p z‖ < delta →
        |alpha z (p z' - p z)| ≤ eta * ‖p z' - p z‖ := by
  intro eta heta
  have hlocal : ∀ z0 : W0, ∃ U ∈ 𝓝 z0,
      ∀ z ∈ U, ∀ z' ∈ U,
      |alpha z (p z' - p z)| ≤ eta * ‖p z' - p z‖ := by
    intro z0
    let phi := extChartAt (𝓡∂ 3) z0
    let q0 := phi z0
    let S : Set E3 := Set.range (𝓡∂ 3)
    let g : E3 → E4 := writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ,E4) z0 p
    let a : E3 → (E4 →L[ℝ] ℝ) := fun q => alpha (phi.symm q)
    let L : E3 →L[ℝ] E4 := fderivWithin ℝ g S q0
    have hmd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,E4) p z0 :=
      mdifferentiableAt_of_mfderiv_injective (hrank z0)
    have hL : mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) p z0 = L := by
      simpa only [L, g, S, q0, phi] using hmd.mfderiv_abuse
    have hLinj : Function.Injective L := by
      rw [← hL]
      exact hrank z0
    have hq0 : q0 ∈ S :=
      extChartAt_target_subset_range z0 (mem_extChartAt_target z0)
    have hS : Convex ℝ S := (𝓡∂ 3).convex_range
    have hUnique : UniqueDiffWithinAt ℝ S q0 := (𝓡∂ 3).uniqueDiffOn q0 hq0
    have hg : ContDiffWithinAt ℝ 1 g S q0 := by
      have h := (contMDiffAt_iff.mp (hp z0)).2
      exact h.of_le (by simp)
    have hqinv : phi.symm q0 = z0 := extChartAt_to_inv z0
    have ha : ContinuousWithinAt a S q0 := by
      exact (halpha.continuousAt.comp
        (continuousAt_extChartAt_symm (I := (𝓡∂ 3)) z0)).continuousWithinAt
    have hAnn : (a q0).comp L = 0 := by
      change (alpha (phi.symm q0)).comp L = 0
      rw [hqinv, ← hL]
      exact hann z0
    obtain ⟨r, hr, hsecant⟩ := local_within_conormal_secant
      g a S q0 hq0 hS hUnique hg ha hLinj hAnn eta heta
    have hsource : phi.source ∈ 𝓝 z0 := extChartAt_source_mem_nhds z0
    have hball : phi ⁻¹' Metric.ball q0 r ∈ 𝓝 z0 :=
      (continuousAt_extChartAt (I := (𝓡∂ 3)) z0).preimage_mem_nhds
        (Metric.ball_mem_nhds q0 hr)
    refine ⟨phi.source ∩ phi ⁻¹' Metric.ball q0 r, inter_mem hsource hball, ?_⟩
    intro z hz z' hz'
    have hqz : phi z ∈ S := extChartAt_target_subset_range z0 (phi.map_source hz.1)
    have hqz' : phi z' ∈ S := extChartAt_target_subset_range z0 (phi.map_source hz'.1)
    have hs := hsecant (phi z) hqz (phi z') hqz' hz.2 hz'.2
    have hgz : g (phi z) = p z := by
      change p (phi.symm (phi z)) = p z
      rw [phi.left_inv hz.1]
    have hgz' : g (phi z') = p z' := by
      change p (phi.symm (phi z')) = p z'
      rw [phi.left_inv hz'.1]
    have haz : a (phi z) = alpha z := by
      change alpha (phi.symm (phi z)) = alpha z
      rw [phi.left_inv hz.1]
    simpa only [hgz, hgz', haz] using hs
  obtain ⟨delta, hdelta, hglobal⟩ := compact_embedding_pair_uniform p hemb
    (fun z z' => |alpha z (p z' - p z)| ≤ eta * ‖p z' - p z‖) hlocal
  refine ⟨delta, hdelta, ?_⟩
  intro z z' hzz'
  apply hglobal z z'
  simpa only [dist_eq_norm, norm_sub_rev] using hzz'

end KnotHolonomy.ProofExecution20261021.Task0304CompactTransverseSecant

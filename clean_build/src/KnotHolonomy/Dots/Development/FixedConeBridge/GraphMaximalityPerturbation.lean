import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A proved small graph-perturbation maximality criterion

The starting complete subspace is required to be its own symplectic
annihilator.  The theorem proves maximality of a nearby symmetric image by
inverting its orthogonal projection onto that starting subspace.  No
unbounded-operator self-adjointness or native analytic baseline is declared
by this generic lemma; native applications must supply them separately.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subspace map within distance one of its inclusion has surjective
orthogonal projection onto the original complete subspace. -/
theorem surjective_projection_comp_of_norm_sub_lt_one
    (G : Submodule ℝ E) [CompleteSpace G] (F : G →L[ℝ] E)
    (hsmall : ‖F - G.subtypeL‖ < 1) :
    Surjective (G.orthogonalProjectionOnto.comp F) := by
  let P := G.orthogonalProjectionOnto
  let L := P.comp F
  have he : (1 : G →L[ℝ] G) - L = P.comp (G.subtypeL - F) := by
    ext g
    simp [P,L]
  have hn : ‖(1 : G →L[ℝ] G) - L‖ < 1 := by
    rw [he]
    calc
      ‖P.comp (G.subtypeL - F)‖ ≤ ‖P‖ * ‖G.subtypeL - F‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖G.subtypeL - F‖ :=
        mul_le_mul_of_nonneg_right G.orthogonalProjectionOnto_norm_le
          (norm_nonneg (G.subtypeL - F))
      _ < 1 := by
        rw [one_mul,norm_sub_rev G.subtypeL F]
        exact hsmall
  have hu : IsUnit L := by
    simpa only [sub_sub_cancel] using
      isUnit_one_sub_of_norm_lt_one (R := G →L[ℝ] G) (x := 1 - L) hn
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp hu).surjective

/-- An isometric quarter-turn has the actual skew inner-product identity. -/
theorem isometric_quarter_turn_inner_skew (J : E →ₗᵢ[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) (x y : E) :
    ⟪J x,y⟫_ℝ = -⟪x,J y⟫_ℝ := by
  have he := J.inner_map_map (J x) y
  rw [hJ x,inner_neg_left] at he
  exact he.symm

/-- Maximality is preserved by a symmetric graph perturbation smaller than
one in the Hilbert graph norm.  The starting maximality is explicit. -/
theorem small_symplectic_range_maximal
    (J : E →ₗᵢ[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (G : Submodule ℝ E) [CompleteSpace G]
    (hG : ∀ w : E, (∀ g : G, ⟪J (g : E),w⟫_ℝ = 0) ↔ w ∈ G)
    (F : G →L[ℝ] E)
    (hsym : ∀ g h : G, ⟪J (F g),F h⟫_ℝ = 0)
    (hsmall : ‖F - G.subtypeL‖ < 1)
    (w : E) (hw : ∀ g : G, ⟪J (F g),w⟫_ℝ = 0) :
    ∃ g : G, F g = w := by
  have hsurj := surjective_projection_comp_of_norm_sub_lt_one G F hsmall
  obtain ⟨g,hg⟩ := hsurj (G.orthogonalProjectionOnto w)
  change G.orthogonalProjectionOnto (F g) = G.orthogonalProjectionOnto w at hg
  let z := w - F g
  have hzproj : G.orthogonalProjectionOnto z = 0 := by
    simp only [z,map_sub,hg,sub_self]
  have hzorth : z ∈ Gᗮ := G.orthogonalProjectionOnto_eq_zero_iff.mp hzproj
  have hJz : J z ∈ G := by
    apply (hG (J z)).mp
    intro k
    rw [J.inner_map_map]
    exact (G.mem_orthogonal z).mp hzorth k k.property
  have hzw (h : G) : ⟪J (F h),z⟫_ℝ = 0 := by
    simp only [z,inner_sub_right,hw h,hsym h g,sub_self]
  have hJzw (h : G) : ⟪J z,F h⟫_ℝ = 0 := by
    have ho : ⟪z,J (F h)⟫_ℝ = 0 := inner_eq_zero_symm.mp (hzw h)
    rw [isometric_quarter_turn_inner_skew J hJ,ho,neg_zero]
  let k : G := ⟨J z,hJz⟩
  obtain ⟨h,hh⟩ := hsurj k
  change G.orthogonalProjectionOnto (F h) = k at hh
  have hinner : ⟪k,k⟫_ℝ = 0 := by
    have he := G.inner_orthogonalProjectionOnto_eq_of_mem_left k (F h)
    rw [hh] at he
    exact he.trans (hJzw h)
  have hk : k = 0 := inner_self_eq_zero.mp hinner
  have hzero : J z = 0 := congrArg (fun t : G => (t : E)) hk
  have hz : z = 0 := J.injective (by simpa only [map_zero] using hzero)
  exact ⟨g,(sub_eq_zero.mp hz).symm⟩

end KnotHolonomy.Dots.Development.FixedConeBridge

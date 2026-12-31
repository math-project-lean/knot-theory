import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeTangleStability
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization

/-!
# Assemble tracked exterior crossings with actual source and plane motions

Actual finite node tracking is constructed separately. This module uses the
literal node equalities, all-pair completeness on the selected exterior, and
an actual smooth family of source diffeomorphisms tracking those nodes.
It derives the fixed selected-fibre geometry required for relative planar
extension. The resulting actual plane motion freezes the entire exterior.

No global base Diagram, fixed Reidemeister witness, or assumed planar motion
is used. The existence of the partial node tracking and source motion is
explicitly a separate dependency.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorFreezingAssembly

open RelativeTangleStability DiagramReparametrization

abbrev CircleDiffeomorphism := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle


/-- A bijection fixing a set pointwise preserves that set and its complement. -/
theorem mem_fixed_set_iff (e : CircleDiffeomorphism) (U : Set Circle)
    (hfix : ∀ x ∈ U, e x = x) (x : Circle) :
    e x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx
    have he : e x = x := e.injective (hfix (e x) hx)
    rwa [he] at hx
  · intro hx
    rwa [hfix x hx]

/-- Restrict the fixed neighborhood to the intended critical source window.
Its complement contains the whole exterior of that original window. -/
def exterior (U V : Set Circle) : Set Circle := (U ∩ V)ᶜ

theorem exterior_isCompact {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) :
    IsCompact (exterior U V) :=
  (hU.inter hV).isClosed_compl.isCompact

theorem outside_window_subset_exterior (U V : Set Circle) : Vᶜ ⊆ exterior U V :=
  fun _ hx h => hx h.2

theorem exterior_disjoint_core {A U V : Set Circle} (hAU : A ⊆ U) (hAV : A ⊆ V) :
    exterior U V ⊆ Aᶜ := by
  intro x hx ha
  exact hx ⟨hAU ha, hAV ha⟩

/-- The whole required exterior stays in place under the actual source motion;
no quantitative bound on the source displacement is needed. -/
theorem source_preserves_exterior (e : CircleDiffeomorphism) (U V : Set Circle)
    (hfix : ∀ x ∈ U, e x = x) (x : Circle) :
    e x ∈ exterior U V ↔ x ∈ exterior U V := by
  change (¬ e x ∈ U ∩ V) ↔ ¬ x ∈ U ∩ V
  exact not_congr (mem_fixed_set_iff e (U ∩ V) (fun y hy => hfix y hy.1) x)
/-- The actual source-reparametrized family, with the original real time. -/
def sourceFamily (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (q : ℝ × Circle) : Plane := F (q.1, ρ q.1 q.2)

theorem sourceFamily_contMDiff
    {F : ℝ × Circle → Plane} {ρ : ℝ → CircleDiffeomorphism}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => ρ q.1 q.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (sourceFamily F ρ) :=
  hF.comp (contMDiff_fst.prodMk hρ)

/-- Once an actual source diffeomorphism tracks the moving crossing nodes,
the selected exterior fibre has fixed source partners. The proof derives
uniqueness and transversality from the actual pair classification and chain
rule, rather than taking the relative extension hypotheses as input. -/
theorem regularFibreGeometry_of_tracking
    {ι : Type*} (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (p : ℝ → ι → Circle) (partner : ι → ι)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hpinj : ∀ t, Injective (p t))
    (hpair : ∀ t i, F (t, p t i) = F (t, p t (partner i)))
    (htrans : ∀ t i, LinearIndependent ℝ
      ![angularTangent (fun x => F (t, x)) (p t i),
        angularTangent (fun x => F (t, x)) (p t (partner i))])
    (htrack : ∀ t i, ρ t (p 0 i) = p t i)
    (C : Set Circle)
    (hreg : ∀ t x, x ∈ C →
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t, y)) (ρ t x))
    (hcomplete : ∀ t x y, x ∈ C → ρ t x ≠ y →
      F (t, ρ t x) = F (t, y) →
      ∃ i, ρ t x = p t i ∧ y = p t (partner i)) :
    ∀ t x, x ∈ C → RegularFibreGeometry (sourceFamily F ρ) t x := by
  intro t x hx
  by_cases hb : ∃ b, x ≠ b ∧ sourceFamily F ρ (t, x) = sourceFamily F ρ (t, b)
  · obtain ⟨b, hxb, heq⟩ := hb
    have hrhob : ρ t x ≠ ρ t b := fun h => hxb ((ρ t).injective h)
    obtain ⟨i, hxi, hbi⟩ := hcomplete t x (ρ t b) hx hrhob heq
    have hxbase : x = p 0 i := (ρ t).injective (hxi.trans (htrack t i).symm)
    have hbbase : b = p 0 (partner i) := (ρ t).injective (hbi.trans (htrack t (partner i)).symm)
    right
    refine ⟨b, hxb, ?_, ?_, ?_⟩
    · intro s
      simp only [sourceFamily, hxbase, hbbase, htrack]
      exact hpair s i
    · intro y hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · right
        have hne : ρ t x ≠ ρ t y := fun h => hyx ((ρ t).injective h).symm
        obtain ⟨j, hxj, hyj⟩ := hcomplete t x (ρ t y) hx hne hy.symm
        have hij : i = j := hpinj t (hxi.symm.trans hxj)
        subst j
        exact (ρ t).injective (hyj.trans hbi.symm)
    · have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (fun y => F (t, y)) :=
        hF.comp (contMDiff_const.prodMk contMDiff_id)
      change LinearIndependent ℝ
        ![angularTangent ((fun y => F (t, y)) ∘ ρ t) x,
          angularTangent ((fun y => F (t, y)) ∘ ρ t) b]
      rw [angularTangent_comp hs, angularTangent_comp hs]
      apply (LinearIndependent.pair_smul_smul_iff
        (isUnit_iff_ne_zero.mpr (angularScale_ne_zero (ρ t) x))
        (isUnit_iff_ne_zero.mpr (angularScale_ne_zero (ρ t) b))).mpr
      simpa only [hxi, hbi] using htrans t i
  · left
    refine ⟨(hreg t x hx).comp (((ρ t).isLocalDiffeomorph x).isDiffImmersionAt (by simp)), ?_⟩
    intro y hy
    by_contra hyx
    exact hb ⟨y, Ne.symm hyx, hy.symm⟩

theorem sourceFamily_left
    (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (hF : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hρ : ∀ t, t ≤ 0 → ρ t = ρ 0) :
    ∀ t, t ≤ 0 → ∀ x, sourceFamily F ρ (t, x) = sourceFamily F ρ (0, x) := by
  intro t ht x
  dsimp only [sourceFamily]
  rw [hρ t ht]
  exact hF t ht _

theorem sourceFamily_right
    (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (hF : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x))
    (hρ : ∀ t, 1 ≤ t → ρ t = ρ 1) :
    ∀ t, 1 ≤ t → ∀ x, sourceFamily F ρ (t, x) = sourceFamily F ρ (1, x) := by
  intro t ht x
  dsimp only [sourceFamily]
  rw [hρ t ht]
  exact hF t ht _

/-- The actual source and plane motions put both endpoints on one common
exterior. On a protected source core whose original image stays in the
protected plane core, the original family is retained exactly. -/
theorem exists_tracked_exterior_freezing
    {ι : Type*} (F : ℝ × Circle → Plane) (ρ : ℝ → CircleDiffeomorphism)
    (p : ℝ → ι → Circle) (partner : ι → ι)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => ρ q.1 q.2))
    (hpinj : ∀ t, Injective (p t))
    (hpair : ∀ t i, F (t, p t i) = F (t, p t (partner i)))
    (htrans : ∀ t i, LinearIndependent ℝ
      ![angularTangent (fun x => F (t, x)) (p t i),
        angularTangent (fun x => F (t, x)) (p t (partner i))])
    (htrack : ∀ t i, ρ t (p 0 i) = p t i)
    (C : Set Circle) (hC : IsCompact C)
    (hreg : ∀ t x, x ∈ C →
      IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (fun y => F (t, y)) (ρ t x))
    (hcomplete : ∀ t x y, x ∈ C → ρ t x ≠ y →
      F (t, ρ t x) = F (t, y) →
      ∃ i, ρ t x = p t i ∧ y = p t (partner i))
    (B : Set Plane) (hB : IsClosed B)
    (havoid : ∀ t x, x ∈ C → F (t, ρ t x) ∉ B)
    (A : Set Circle) (hprotect : ∀ t x, x ∈ A → ρ t x = x)
    (hzero : ∀ x, ρ 0 x = x)
    (hFleft : ∀ t, t ≤ 0 → ∀ x, F (t, x) = F (0, x))
    (hFright : ∀ t, 1 ≤ t → ∀ x, F (t, x) = F (1, x))
    (hρleft : ∀ t, t ≤ 0 → ρ t = ρ 0)
    (hρright : ∀ t, 1 ≤ t → ρ t = ρ 1) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane, ∃ K : Set Plane,
      IsCompact K ∧
      (∀ t : unitInterval, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t : unitInterval, ∀ x ∈ C,
        (Φ.timeSlice t).symm (F ((t : ℝ), ρ (t : ℝ) x)) = F (0, x)) ∧
      ∀ t : unitInterval, ∀ x ∈ A, F ((t : ℝ), x) ∈ B →
        (Φ.timeSlice t).symm (F ((t : ℝ), ρ (t : ℝ) x)) = F ((t : ℝ), x) := by
  have hG := sourceFamily_contMDiff hF hρ
  have hgeom := regularFibreGeometry_of_tracking F ρ p partner hF hpinj hpair
    htrans htrack C hreg hcomplete
  obtain ⟨Φ, K, hK, hfixed, hcore, hfollow⟩ :=
    exists_relative_planeDiffeotopy (sourceFamily F ρ) hG C hC B hB hgeom havoid
      (sourceFamily_left F ρ hFleft hρleft) (sourceFamily_right F ρ hFright hρright)
  refine ⟨Φ, K, hK, hfixed, ?_, ?_⟩
  · intro t x hx
    change (Φ.timeSlice t).symm (sourceFamily F ρ ((t : ℝ), x)) = F (0, x)
    rw [← hfollow t x hx, ← TauCeti.Diffeotopy.timeSlice_apply,
      (Φ.timeSlice t).symm_apply_apply]
    simp only [sourceFamily, hzero]
  · intro t x hx hxB
    rw [hprotect (t : ℝ) x hx]
    apply (Φ.timeSlice t).injective
    change Φ.timeSlice t ((Φ.timeSlice t).symm (F ((t : ℝ), x))) =
      Φ.timeSlice t (F ((t : ℝ), x))
    rw [(Φ.timeSlice t).apply_symm_apply]
    exact (hcore t (F ((t : ℝ), x)) hxB).symm

end KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorFreezingAssembly


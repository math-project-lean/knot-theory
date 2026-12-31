import KnotHolonomy.Unknotting.DiagramEquivalence.GenericHomotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteEvents

/-!
# Actual finite crossing movies from arbitrary smooth homotopies

An explicit finite-dimensional perturbation, together with the proved Sard
argument, produces good coefficients. The actual event set is proved finite by
compactness in FiniteEvents. Here those results are combined without an assumed
movie, event list, event count, or generic-homotopy existence hypothesis.

Every slice is an actual differential immersion, the endpoint slices are
unchanged genuine smooth embeddings, and each event has exactly one unordered
pair of distinct circle points. Its three frame vectors are actual derivatives:
relative time velocity, first angular velocity, and negative second angular
velocity. Their linear independence is derived from actual pair transversality.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace KnotHolonomy.Unknotting.DiagramEquivalence

namespace GenericFiniteMovie
open FinitePerturbation


/-- The actual spatial perturbation as a jointly defined circle homotopy. -/
def perturbedFamily (H : GenericHomotopy.Homotopy) (a : GenericHomotopy.Param) : GenericHomotopy.Homotopy :=
  fun z => GenericHomotopy.perturb H a z.1 z.2

@[simp] theorem perturbedFamily_zero (H : GenericHomotopy.Homotopy) (a : GenericHomotopy.Param) (z : Circle) :
    perturbedFamily H a (0, z) = H (0, z) := GenericHomotopy.perturb_zero H a z

@[simp] theorem perturbedFamily_one (H : GenericHomotopy.Homotopy) (a : GenericHomotopy.Param) (z : Circle) :
    perturbedFamily H a (1, z) = H (1, z) := GenericHomotopy.perturb_one H a z

theorem perturbedFamily_contMDiff {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : GenericHomotopy.Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (perturbedFamily H a) := by
  apply contMDiff_pi_space.mpr
  intro i
  exact ((contMDiff_pi_space.mp hH) i).add
    ((GenericHomotopy.beta_contDiff.contMDiff.comp contMDiff_fst).mul
      ((eval_slice_contMDiff (a i)).comp contMDiff_snd))

/-- The two ordinary angle coordinates and the finite two-angle tuple are
related by an explicit continuous linear equivalence. -/
def pairConfigEquiv : (ℝ × (ℝ × ℝ)) ≃L[ℝ] GenericHomotopy.AngleConfig 2 :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.finTwoArrow ℝ ℝ).symm).toContinuousLinearEquiv

@[simp] theorem pairConfigEquiv_fst (z : ℝ × (ℝ × ℝ)) : (pairConfigEquiv z).1 = z.1 := rfl
@[simp] theorem pairConfigEquiv_zero (z : ℝ × (ℝ × ℝ)) : (pairConfigEquiv z).2 0 = z.2.1 := rfl
@[simp] theorem pairConfigEquiv_one (z : ℝ × (ℝ × ℝ)) : (pairConfigEquiv z).2 1 = z.2.2 := rfl

private theorem pairConfig_mem_domain {z : ℝ × (ℝ × ℝ)}
    (ht : z.1 ∈ Ioo (0 : ℝ) 1) (hne : Circle.exp z.2.1 ≠ Circle.exp z.2.2) :
    pairConfigEquiv z ∈ GenericHomotopy.domain 2 := by
  refine ⟨ht, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The proven generic pair condition is transversality of the actual pair
map used to count the events, after this explicit coordinate equivalence. -/
theorem goodAngles_pair_transverse {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : GenericHomotopy.Param} (ha : GenericHomotopy.GoodAngles H a) (z : ℝ × (ℝ × ℝ))
    (ht : z.1 ∈ Ioo (0 : ℝ) 1) (hne : Circle.exp z.2.1 ≠ Circle.exp z.2.2)
    (hz : anglePairDifference (perturbedFamily H a) z = 0) :
    Surjective (fderiv ℝ (anglePairDifference (perturbedFamily H a)) z) := by
  let g : GenericHomotopy.AngleConfig 2 → Space := fun x => GenericHomotopy.pair H (a, x)
  have hg : ContDiff ℝ ∞ g := (GenericHomotopy.pair_contDiff hH).comp (contDiff_const.prodMk contDiff_id)
  have heq : anglePairDifference (perturbedFamily H a) = g ∘ pairConfigEquiv := rfl
  have hz' : GenericHomotopy.pair H (a, pairConfigEquiv z) = 0 := hz
  have hs := ha.2.1 (pairConfigEquiv z) (pairConfig_mem_domain ht hne) hz'
  have hd := (hg.differentiable (by simp) (pairConfigEquiv z)).hasFDerivAt.comp z
    pairConfigEquiv.hasFDerivAt
  rw [← heq] at hd
  rw [hd.fderiv]
  exact hs.comp pairConfigEquiv.surjective

/-- Endpoint embeddings supply the endpoint regularity missing from the
interior Sard tests; every closed-interval slice is a differential immersion. -/
theorem goodAngles_regular_closed {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (h₀ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (0, x)))
    (h₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (1, x)))
    {a : GenericHomotopy.Param} (ha : GenericHomotopy.GoodAngles H a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun y => perturbedFamily H a (t, y)) x := by
  by_cases ht₀ : t = 0
  · subst t
    simpa only [perturbedFamily_zero] using h₀.isImmersion.isDiffImmersionAt (by simp) x
  by_cases ht₁ : t = 1
  · subst t
    simpa only [perturbedFamily_one] using h₁.isImmersion.isDiffImmersionAt (by simp) x
  exact GenericHomotopy.goodAngles_regular hH ha ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), lt_of_le_of_ne ht.2 ht₁⟩ x

/-- Excluding triples and two disjoint collision pairs forces any two actual
collision pairs to agree up to exchanging their branches. -/
theorem unordered_pair_unique_of_noTriple_noTwoPairs
    {X Y : Type*} (f : X → Y)
    (hthree : ∀ z : Fin 3 → X, Injective z → ¬ (f (z 0) = f (z 1) ∧ f (z 0) = f (z 2)))
    (hfour : ∀ z : Fin 4 → X, Injective z → ¬ (f (z 0) = f (z 1) ∧ f (z 2) = f (z 3)))
    {p q r s : X} (hpq : p ≠ q) (hrs : r ≠ s) (hfpq : f p = f q) (hfrs : f r = f s) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  classical
  have hfiber : ∀ x, f p = f x → x = p ∨ x = q := by
    intro x hfx
    by_cases hxp : x = p
    · exact Or.inl hxp
    by_cases hxq : x = q
    · exact Or.inr hxq
    exfalso
    apply hthree ![p, q, x] ?_ ⟨hfpq, hfx⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  by_cases hpr : f p = f r
  · have hr := hfiber r hpr
    have hs := hfiber s (hpr.trans hfrs)
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp_all
  · have hpr' : p ≠ r := fun h => hpr (congrArg f h)
    have hps : p ≠ s := fun h => hpr ((congrArg f h).trans hfrs.symm)
    have hqr : q ≠ r := fun h => hpr (hfpq.trans (congrArg f h))
    have hqs : q ≠ s := fun h => hpr ((hfpq.trans (congrArg f h)).trans hfrs.symm)
    exfalso
    apply hfour ![p, q, r, s] ?_ ⟨hfpq, hfrs⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- The actual relative time velocity, first angular velocity, and negative
second angular velocity of a pair of branches. -/
def eventFrame (F : GenericHomotopy.Homotopy) (z : ℝ × (ℝ × ℝ)) : Fin 3 → Space :=
  ![deriv (fun t : ℝ => F (t, Circle.exp z.2.1) - F (t, Circle.exp z.2.2)) z.1,
    deriv (fun θ : ℝ => F (z.1, Circle.exp θ)) z.2.1,
    -deriv (fun θ : ℝ => F (z.1, Circle.exp θ)) z.2.2]

/-- The three frame vectors are actual derivatives, and their independence
follows from the proven generic pair transversality. -/
theorem goodAngles_eventFrame_independent {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : GenericHomotopy.Param} (ha : GenericHomotopy.GoodAngles H a)
    {z : ℝ × (ℝ × ℝ)} (ht : z.1 ∈ Ioo (0 : ℝ) 1)
    (hne : Circle.exp z.2.1 ≠ Circle.exp z.2.2)
    (hz : anglePairDifference (perturbedFamily H a) z = 0) :
    LinearIndependent ℝ (eventFrame (perturbedFamily H a) z) := by
  have heq : eventFrame (perturbedFamily H a) z =
      GenericHomotopy.pairFrame H a (pairConfigEquiv z) := by
    funext i
    fin_cases i
    · change eventFrame (perturbedFamily H a) z 0 = GenericHomotopy.pairFrame H a (pairConfigEquiv z) 0
      simpa only [eventFrame, Matrix.cons_val_zero, perturbedFamily,
        pairConfigEquiv_fst, pairConfigEquiv_zero, pairConfigEquiv_one] using
        (GenericHomotopy.hasDerivAt_pair_time hH a (pairConfigEquiv z)).deriv
    · change eventFrame (perturbedFamily H a) z 1 = GenericHomotopy.pairFrame H a (pairConfigEquiv z) 1
      rw [GenericHomotopy.pairFrame_first_branch hH]
      simpa [eventFrame, perturbedFamily] using
        (GenericHomotopy.hasDerivAt_angular hH a z.1 z.2.1).deriv
    · change eventFrame (perturbedFamily H a) z 2 = GenericHomotopy.pairFrame H a (pairConfigEquiv z) 2
      rw [GenericHomotopy.pairFrame_second_branch hH]
      simpa [eventFrame, perturbedFamily] using
        congrArg Neg.neg (GenericHomotopy.hasDerivAt_angular hH a z.1 z.2.2).deriv
  rw [heq]
  exact GenericHomotopy.goodAngles_pairFrame_independent ha (pairConfig_mem_domain ht hne) hz

/-- Every interior collision pair is the same unordered pair. -/
theorem goodAngles_unordered_pair_unique {H : GenericHomotopy.Homotopy}
    {a : GenericHomotopy.Param} (ha : GenericHomotopy.GoodAngles H a) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {p q r s : Circle}
    (hpq : p ≠ q) (hrs : r ≠ s)
    (heq : perturbedFamily H a (t, p) = perturbedFamily H a (t, q))
    (heq' : perturbedFamily H a (t, r) = perturbedFamily H a (t, s)) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) :=
  unordered_pair_unique_of_noTriple_noTwoPairs (GenericHomotopy.perturb H a t)
    (GenericHomotopy.goodAngles_noTriple ha ht) (GenericHomotopy.goodAngles_noTwoPairs ha ht)
    hpq hrs heq heq'

/-- A finite crossing movie is a jointly smooth actual circle homotopy, with
regular slices, genuine embedded endpoints, finitely many actual collisions,
one unordered collision pair per event, and an independent actual event frame.
Its existence is proved below from arbitrary smooth H with embedded endpoints. -/
structure FiniteCrossingMovie (F : GenericHomotopy.Homotopy) : Prop where
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F
  regular : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Space) (fun y => F (t, y)) x
  endpoint_zero : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (0, x))
  endpoint_one : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (1, x))
  finite_events : (orderedDoubleEvents F).Finite
  unique_event_pair : ∀ t ∈ doubleEventTimes F, ∃ p q : Circle,
    p ≠ q ∧ F (t, p) = F (t, q) ∧
      ∀ r s : Circle, r ≠ s → F (t, r) = F (t, s) →
        (r = p ∧ s = q) ∨ (r = q ∧ s = p)
  frame_independent : ∀ z : ℝ × (ℝ × ℝ), z.1 ∈ Icc (0 : ℝ) 1 →
    Circle.exp z.2.1 ≠ Circle.exp z.2.2 → anglePairDifference F z = 0 →
      LinearIndependent ℝ (eventFrame F z)

theorem FiniteCrossingMovie.finite_times {F : GenericHomotopy.Homotopy}
    (hF : FiniteCrossingMovie F) : (doubleEventTimes F).Finite :=
  hF.finite_events.image Prod.fst

theorem FiniteCrossingMovie.embedding_of_not_event {F : GenericHomotopy.Homotopy}
    (hF : FiniteCrossingMovie F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ∉ doubleEventTimes F) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (t, x)) :=
  isSmoothEmbedding_of_not_mem_doubleEventTimes hF.smooth (hF.regular t ht) ht hne

/-- Every coefficient satisfying the proved generic tests yields an actual
finite crossing movie. Finiteness and uniqueness are conclusions, not inputs. -/
theorem goodAngles_finiteCrossingMovie {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (h₀ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (0, x)))
    (h₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (1, x)))
    {a : GenericHomotopy.Param} (ha : GenericHomotopy.GoodAngles H a) :
    FiniteCrossingMovie (perturbedFamily H a) := by
  have hs := perturbedFamily_contMDiff hH a
  have hr := goodAngles_regular_closed hH h₀ h₁ ha
  have he₀ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun x => perturbedFamily H a (0, x)) := by simpa only [perturbedFamily_zero] using h₀
  have he₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun x => perturbedFamily H a (1, x)) := by simpa only [perturbedFamily_one] using h₁
  have hi₀ := he₀.isEmbedding.injective
  have hi₁ := he₁.isEmbedding.injective
  refine ⟨hs, hr, he₀, he₁,
    finite_orderedDoubleEvents hs hr hi₀ hi₁ (goodAngles_pair_transverse hH ha), ?_, ?_⟩
  · intro t ht
    obtain ⟨htI, p, q, hpq, heq⟩ := mem_doubleEventTimes_iff.mp ht
    have hint : t ∈ Ioo (0 : ℝ) 1 :=
      orderedDoubleEvents_time_mem_Ioo hi₀ hi₁ (z := (t, p, q)) ⟨htI, hpq, heq⟩
    exact ⟨p, q, hpq, heq, fun r s hrs heq' =>
      goodAngles_unordered_pair_unique ha hint hpq hrs heq heq'⟩
  · intro z ht hne hz
    have hint : z.1 ∈ Ioo (0 : ℝ) 1 :=
      orderedDoubleEvents_time_mem_Ioo hi₀ hi₁
        (z := (z.1, Circle.exp z.2.1, Circle.exp z.2.2))
        ⟨ht, hne, sub_eq_zero.mp hz⟩
    exact goodAngles_eventFrame_independent hH ha hint hne hz

/-- Every jointly smooth circle homotopy with genuine embedded endpoint slices
admits an endpoint-fixed perturbation that is an actual finite crossing movie.
The good coefficients come from the proved finite-dimensional Sard argument. -/
theorem exists_endpoint_fixed_finiteCrossingMovie {H : GenericHomotopy.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (h₀ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (0, x)))
    (h₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (1, x))) :
    ∃ a : GenericHomotopy.Param, FiniteCrossingMovie (perturbedFamily H a) ∧
      (∀ z, perturbedFamily H a (0, z) = H (0, z)) ∧
      (∀ z, perturbedFamily H a (1, z) = H (1, z)) := by
  obtain ⟨a, ha⟩ := GenericHomotopy.exists_goodAngles hH
  exact ⟨a, goodAngles_finiteCrossingMovie hH h₀ h₁ ha,
    perturbedFamily_zero H a, perturbedFamily_one H a⟩

/-- In particular, any two genuine smooth embeddings of the circle in R³ are
joined by an actual finite crossing movie. The initial homotopy is constructed
by linear interpolation, so no movie or generic-homotopy existence is assumed. -/
theorem exists_finiteCrossingMovie_between {f g : Circle → Space}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ g) :
    ∃ F : GenericHomotopy.Homotopy, FiniteCrossingMovie F ∧
      (∀ z, F (0, z) = f z) ∧ (∀ z, F (1, z) = g z) := by
  let H : GenericHomotopy.Homotopy := fun z => (1 - z.1) • f z.2 + z.1 • g z.2
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H := by
    apply contMDiff_pi_space.mpr
    intro i
    exact ((contMDiff_const.sub contMDiff_fst).mul
      (((contMDiff_pi_space.mp hf.contMDiff) i).comp contMDiff_snd)).add
      (contMDiff_fst.mul (((contMDiff_pi_space.mp hg.contMDiff) i).comp contMDiff_snd))
  have h₀ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => H (0, z)) := by
    simpa [H] using hf
  have h₁ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => H (1, z)) := by
    simpa [H] using hg
  obtain ⟨a, ha, hzero, hone⟩ := exists_endpoint_fixed_finiteCrossingMovie hH h₀ h₁
  refine ⟨perturbedFamily H a, ha, ?_, ?_⟩
  · intro z
    exact (hzero z).trans (by simp [H])
  · intro z
    exact (hone z).trans (by simp [H])

end GenericFiniteMovie
end KnotHolonomy.Unknotting.DiagramEquivalence




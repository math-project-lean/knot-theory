import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteMoveAssembly

/-!
# Actual isolated event windows from arbitrarily close paired anchors

The finite actual critical-time set isolates a two-sided source-time window.
Actual spatial embeddings and exact compatible regular-time Diagrams connect
all regular times on each side. A supplied arbitrarily close pair of actual
Diagram anchors then connects the two sides. This generic assembly helper
constructs neither an event nor the paired anchor equivalences.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ActualEventWindowBridge

open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
attribute [local instance] Classical.propDecidable

/-- A finite actual set has a closed isolated window inside the given open
interval. Only the specified central time may occur in that window. -/
theorem exists_isolated_window {S : Set ℝ} (hS : S.Finite)
    {l c r : ℝ} (hl : l < c) (hr : c < r) :
    ∃ ε : ℝ, 0 < ε ∧ l < c-ε ∧ c+ε < r ∧
      ∀ t ∈ Icc (c-ε) (c+ε), t ∈ S → t=c := by
  have ho : IsOpen (Ioo l r ∩ (S \ {c})ᶜ) :=
    isOpen_Ioo.inter ((hS.sdiff : (S \ {c}).Finite).isClosed.isOpen_compl)
  have hc : c ∈ Ioo l r ∩ (S \ {c})ᶜ := ⟨⟨hl,hr⟩,by simp⟩
  obtain ⟨η,hη,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  refine ⟨η/2,by positivity,?_,?_,?_⟩
  · exact (he (show c-η/2 ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)]; linarith)).1.1
  · exact (he (show c+η/2 ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]; linarith)).1.2
  · intro t ht hs
    have hm := he (show t ∈ Metric.ball c η by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
    by_contra hn
    exact hm.2 ⟨hs,by simpa using hn⟩

/-- The literal joint spatial perturbation, with its actual third coordinate. -/
def actualSpaceMovie (H : Homotopy) (a : Param) (q : ℝ × Circle) : Space :=
  perturb H a q.1 q.2

/-- Joint smoothness of the actual perturbation, without a cusp-specific dependency. -/
theorem actualSpaceMovie_contMDiff {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (actualSpaceMovie H a) := by
  have hv : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact hH.add ((beta_contDiff.contMDiff.comp contMDiff_fst).smul (hv.comp contMDiff_snd))

/-- Actual embeddings and exact compatible regular-time Diagrams connect
any two times in an open interval avoiding the literal critical-time set. -/
theorem freeEquiv_on_eventless_open_interval {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (D : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ x, (D t).curve x = planeFamily H a t x)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (D t) (fun x => perturb H a t x 2))
    {l r : ℝ} (hinside : Ioo l r ⊆ Icc (0 : ℝ) 1)
    (hno : ∀ t ∈ Ioo l r, t ∉ criticalTimes H a)
    {u v : ℝ} (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) : FreeEquiv (D u) (D v) := by
  have bridge (u v : ℝ) (hu : u ∈ Ioo l r) (hv : v ∈ Ioo l r) (huv : u ≤ v) :
      FreeEquiv (D u) (D v) := by
    have hsub : Icc u v ⊆ Ioo l r := fun t ht =>
      ⟨lt_of_lt_of_le hu.1 ht.1,lt_of_le_of_lt ht.2 hv.2⟩
    apply RegularDiagramMovie.freeEquiv_on_closed_interval
      (actualSpaceMovie H a) D (actualSpaceMovie_contMDiff hH a) huv
    · intro t ht
      exact hemb t (hinside (hsub ht))
    · intro t ht
      exact hcurve t (hinside (hsub ht)) (hno t (hsub ht))
    · intro t ht
      exact hheight t (hinside (hsub ht)) (hno t (hsub ht))
  rcases le_total u v with huv | hvu
  · exact bridge u v hu hv huv
  · exact (bridge v u hv hu hvu).symm

/-- Arbitrarily close actual left/right Diagram anchors imply the exact
punctured-window bridge used by FiniteMoveAssembly. Finiteness and event-free
side intervals are proved from the actual generic movie; anchor existence
and its FreeEquiv remain the explicitly supplied geometric premise. -/
theorem exists_punctured_freeEquiv_of_arbitrarily_close_anchors
    {H : Homotopy} {a : Param}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t₀ : ℝ) (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t))
    (D : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      ∀ x, (D t).curve x = planeFamily H a t x)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (D t) (fun x => perturb H a t x 2))
    (hanchors : ∀ ε : ℝ, 0 < ε → ∃ l r : ℝ,
      l ∈ Ioo (t₀-ε) t₀ ∧ r ∈ Ioo t₀ (t₀+ε) ∧ FreeEquiv (D l) (D r)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v,
      u ∈ Icc (0 : ℝ) 1 → u ∉ criticalTimes H a →
      v ∈ Icc (0 : ℝ) 1 → v ∉ criticalTimes H a →
      u ∈ Ioo (t₀-ε) t₀ → v ∈ Ioo t₀ (t₀+ε) → FreeEquiv (D u) (D v) := by
  obtain ⟨ε,hε,hleft,hright,hisolated⟩ :=
    exists_isolated_window (finite_criticalTimes hH hg h0 h1) ht.1 ht.2
  obtain ⟨l,r,hl,hr,hlr⟩ := hanchors ε hε
  have hinside : Ioo (t₀-ε) (t₀+ε) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hno (t : ℝ) (ht : t ∈ Ioo (t₀-ε) (t₀+ε)) (hne : t ≠ t₀) :
      t ∉ criticalTimes H a := fun hs => hne (hisolated t ⟨ht.1.le,ht.2.le⟩ hs)
  have hleftInside : Ioo (t₀-ε) t₀ ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact hinside ⟨ht.1,by linarith [ht.2]⟩
  have hrightInside : Ioo t₀ (t₀+ε) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact hinside ⟨by linarith [ht.1],ht.2⟩
  have hleftNo (t : ℝ) (ht : t ∈ Ioo (t₀-ε) t₀) : t ∉ criticalTimes H a :=
    hno t ⟨ht.1,by linarith [ht.2]⟩ (ne_of_lt ht.2)
  have hrightNo (t : ℝ) (ht : t ∈ Ioo t₀ (t₀+ε)) : t ∉ criticalTimes H a :=
    hno t ⟨by linarith [ht.1],ht.2⟩ (ne_of_gt ht.1)
  refine ⟨ε,hε,?_⟩
  intro u v _ _ _ _ hu hv
  exact (freeEquiv_on_eventless_open_interval hH hemb D hcurve hheight
    hleftInside hleftNo hu hl).trans (hlr.trans
      (freeEquiv_on_eventless_open_interval hH hemb D hcurve hheight
        hrightInside hrightNo hr hv))

end KnotHolonomy.Unknotting.DiagramEquivalence.ActualEventWindowBridge
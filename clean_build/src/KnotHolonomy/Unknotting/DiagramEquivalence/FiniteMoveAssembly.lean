import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie

/-!
# Conditional finite assembly of regular intervals and critical-event bridges

Diagrams are indexed only by regular times, so no diagram is chosen at a bad
projection time. The inputs are equivalences on closed intervals avoiding a
finite bad set and genuine punctured-neighborhood bridges at its critical
times. Finite-set interval induction concatenates precisely those inputs.

The local critical bridges remain explicit hypotheses. This module does not
construct RI, RII, or RIII normal forms and does not establish completeness.
The spatial wrapper discharges the regular-interval hypotheses using the proved
RegularDiagramMovie theorem, while retaining the local critical obligations.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.FiniteMoveAssembly

/-- A diagram is needed only at a time in the interval outside the bad set. -/
abbrev RegularTime (S : Set ℝ) (a b : ℝ) := {t : ℝ // t ∈ Icc a b ∧ t ∉ S}

/-- Interior bad times leave the left endpoint regular. -/
def leftEndpoint {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hinside : S ⊆ Ioo a b) :
    RegularTime S a b :=
  ⟨a, ⟨le_rfl, hab⟩, fun ha => (lt_irrefl a) (hinside ha).1⟩

/-- Interior bad times leave the right endpoint regular. -/
def rightEndpoint {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hinside : S ⊆ Ioo a b) :
    RegularTime S a b :=
  ⟨b, ⟨hab, le_rfl⟩, fun hb => (lt_irrefl b) (hinside hb).2⟩

private theorem exists_isolated_window {S : Set ℝ} (hS : S.Finite)
    {l c r : ℝ} (hl : l < c) (hr : c < r) :
    ∃ δ : ℝ, 0 < δ ∧ l < c - δ ∧ c + δ < r ∧
      ∀ t ∈ Icc (c - δ) (c + δ), t ∈ S → t = c := by
  have ho : IsOpen (Ioo l r ∩ (S \ {c})ᶜ) :=
    isOpen_Ioo.inter ((hS.sdiff : (S \ {c}).Finite).isClosed.isOpen_compl)
  have hc : c ∈ Ioo l r ∩ (S \ {c})ᶜ := ⟨⟨hl, hr⟩, by simp⟩
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  refine ⟨ε / 2, by positivity, ?_, ?_, ?_⟩
  · exact (he (show c - ε / 2 ∈ Metric.ball c ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)).1.1
  · exact (he (show c + ε / 2 ∈ Metric.ball c ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)).1.2
  · intro t ht hs
    have hm := he (show t ∈ Metric.ball c ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    by_contra hne
    exact hm.2 ⟨hs, by simpa using hne⟩

private theorem interval_induction {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (D : RegularTime S a b → Diagram)
    (hgap : ∀ u v : RegularTime S a b, u.val ≤ v.val →
      (∀ t ∈ Ioo u.val v.val, t ∉ S) → FreeEquiv (D u) (D v))
    (hjump : ∀ u v : RegularTime S a b, ∀ c ∈ S, u.val < c → c < v.val →
      ∃ l r : RegularTime S a b, u.val ≤ l.val ∧ l.val < c ∧ c < r.val ∧ r.val ≤ v.val ∧
        FreeEquiv (D l) (D r))
    (u v : RegularTime S a b) (huv : u.val ≤ v.val) : FreeEquiv (D u) (D v) := by
  have aux : ∀ (T : Set ℝ), T.Finite → ∀ u v : RegularTime S a b, u.val ≤ v.val →
      S ∩ Ioo u.val v.val ⊆ T → FreeEquiv (D u) (D v) := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty =>
      intro u v huv hsub
      apply hgap u v huv
      intro t ht hs
      exact hsub ⟨hs, ht⟩
    | @insert c T hc hT ih =>
      intro u v huv hsub
      by_cases hactive : c ∈ S ∩ Ioo u.val v.val
      · obtain ⟨l, r, hul, hlc, hcr, hrv, hlr⟩ := hjump u v c hactive.1 hactive.2.1 hactive.2.2
        have hleft : S ∩ Ioo u.val l.val ⊆ T := by
          intro t ht
          have hm := hsub ⟨ht.1, ht.2.1, lt_trans ht.2.2 (lt_trans hlc hactive.2.2)⟩
          rcases mem_insert_iff.mp hm with htc | hm
          · exfalso
            linarith [ht.2.2]
          · exact hm
        have hright : S ∩ Ioo r.val v.val ⊆ T := by
          intro t ht
          have hm := hsub ⟨ht.1, lt_trans (lt_trans hactive.2.1 hcr) ht.2.1, ht.2.2⟩
          rcases mem_insert_iff.mp hm with htc | hm
          · exfalso
            linarith [ht.2.1]
          · exact hm
        exact (ih u l hul hleft).trans (hlr.trans (ih r v hrv hright))
      · apply ih u v huv
        intro t ht
        rcases mem_insert_iff.mp (hsub ht) with htc | hm
        · subst t
          exact False.elim (hactive ht)
        · exact hm
  exact aux S hS u v huv inter_subset_left

/-- Finite assembly with no diagram values at critical times. The closed-gap
and punctured critical bridges are explicit geometric obligations, not conclusions
assumed for the entire interval. -/
theorem freeEquiv_between_regular_times {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (D : RegularTime S a b → Diagram)
    (hregular : ∀ u v : RegularTime S a b, u.val ≤ v.val →
      (∀ t ∈ Icc u.val v.val, t ∉ S) → FreeEquiv (D u) (D v))
    (hcritical : ∀ c ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : RegularTime S a b,
        u.val ∈ Ioo (c - ε) c → v.val ∈ Ioo c (c + ε) → FreeEquiv (D u) (D v))
    (u v : RegularTime S a b) (huv : u.val ≤ v.val) : FreeEquiv (D u) (D v) := by
  apply interval_induction hS D (u := u) (v := v) (huv := huv)
  · intro u v huv hno
    apply hregular u v huv
    intro t ht
    by_cases hu : t = u.val
    · simpa only [hu] using u.property.2
    by_cases hv : t = v.val
    · simpa only [hv] using v.property.2
    exact hno t ⟨lt_of_le_of_ne ht.1 (Ne.symm hu), lt_of_le_of_ne ht.2 hv⟩
  · intro u v c hc huc hcv
    obtain ⟨ε, hε, hbridge⟩ := hcritical c hc
    obtain ⟨δ, hδ, hl, hr, hisol⟩ := exists_isolated_window hS
      (show max u.val (c - ε) < c by exact max_lt_iff.mpr ⟨huc, by linarith⟩)
      (show c < min v.val (c + ε) by exact lt_min_iff.mpr ⟨hcv, by linarith⟩)
    have hul : u.val < c - δ := lt_of_le_of_lt (le_max_left _ _) hl
    have hcl : c - ε < c - δ := lt_of_le_of_lt (le_max_right _ _) hl
    have hrv : c + δ < v.val := lt_of_lt_of_le hr (min_le_left _ _)
    have hrc : c + δ < c + ε := lt_of_lt_of_le hr (min_le_right _ _)
    have hlc : c - δ < c := by linarith
    have hcr : c < c + δ := by linarith
    have hli : c - δ ∈ Icc a b :=
      ⟨le_trans u.property.1.1 hul.le, le_trans (lt_trans hlc hcv).le v.property.1.2⟩
    have hri : c + δ ∈ Icc a b :=
      ⟨le_trans u.property.1.1 (lt_trans huc hcr).le, le_trans hrv.le v.property.1.2⟩
    have hln : c - δ ∉ S := by
      intro hs
      have he := hisol _ ⟨le_rfl, by linarith⟩ hs
      linarith
    have hrn : c + δ ∉ S := by
      intro hs
      have he := hisol _ ⟨by linarith, le_rfl⟩ hs
      linarith
    let l : RegularTime S a b := ⟨c - δ, hli, hln⟩
    let r : RegularTime S a b := ⟨c + δ, hri, hrn⟩
    exact ⟨l, r, hul.le, hlc, hcr, hrv.le, hbridge l r ⟨hcl, hlc⟩ ⟨hcr, hrc⟩⟩

/-- Endpoint assembly when all finitely many critical times are strictly interior. -/
theorem freeEquiv_endpoints {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (hab : a ≤ b) (hinside : S ⊆ Ioo a b)
    (D : RegularTime S a b → Diagram)
    (hregular : ∀ u v : RegularTime S a b, u.val ≤ v.val →
      (∀ t ∈ Icc u.val v.val, t ∉ S) → FreeEquiv (D u) (D v))
    (hcritical : ∀ c ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v : RegularTime S a b,
        u.val ∈ Ioo (c - ε) c → v.val ∈ Ioo c (c + ε) → FreeEquiv (D u) (D v)) :
    FreeEquiv (D (leftEndpoint hab hinside)) (D (rightEndpoint hab hinside)) :=
  freeEquiv_between_regular_times hS D hregular hcritical _ _ hab

/-- Convenience wrapper for a real-indexed family. Its values on S are never
used; only the regular-time restriction enters the assembly proof. -/
theorem freeEquiv_endpoints_real (D : ℝ → Diagram) {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (hab : a ≤ b) (hinside : S ⊆ Ioo a b)
    (hregular : ∀ u v, u ∈ Icc a b → u ∉ S → v ∈ Icc a b → v ∉ S → u ≤ v →
      (∀ t ∈ Icc u v, t ∉ S) → FreeEquiv (D u) (D v))
    (hcritical : ∀ c ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v, u ∈ Icc a b → u ∉ S → v ∈ Icc a b → v ∉ S →
        u ∈ Ioo (c - ε) c → v ∈ Ioo c (c + ε) → FreeEquiv (D u) (D v)) :
    FreeEquiv (D a) (D b) := by
  apply freeEquiv_endpoints hS hab hinside (fun t : RegularTime S a b => D t.val)
  · intro u v huv hno
    exact hregular u.val v.val u.property.1 u.property.2 v.property.1 v.property.2 huv hno
  · intro c hc
    obtain ⟨ε, hε, hbridge⟩ := hcritical c hc
    exact ⟨ε, hε, fun u v hu hv =>
      hbridge u.val v.val u.property.1 u.property.2 v.property.1 v.property.2 hu hv⟩

/-- The actual spatial regular-movie theorem supplies all event-free interval
bridges. Actual critical-event local FreeEquiv bridges remain explicit inputs. -/
theorem freeEquiv_endpoints_spatial
    (H : ℝ × Circle → PlanarLift.Space) (D : ℝ → Diagram)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ H)
    {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a ≤ b) (hinside : S ⊆ Ioo a b)
    (hemb : ∀ t ∈ Icc a b,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ (fun x => H (t, x)))
    (hcurve : ∀ t ∈ Icc a b, t ∉ S → ∀ x, (D t).curve x = RegularDiagramMovie.planarFamily H (t, x))
    (hheight : ∀ t ∈ Icc a b, t ∉ S →
      CompatibleHeight (D t) (fun x => RegularDiagramMovie.heightFamily H (t, x)))
    (hcritical : ∀ c ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ u v, u ∈ Icc a b → u ∉ S → v ∈ Icc a b → v ∉ S →
        u ∈ Ioo (c - ε) c → v ∈ Ioo c (c + ε) → FreeEquiv (D u) (D v)) :
    FreeEquiv (D a) (D b) := by
  apply freeEquiv_endpoints_real D hS hab hinside ?_ hcritical
  intro u v hu _ hv _ huv hno
  have hsub : Icc u v ⊆ Icc a b := fun t ht =>
    ⟨le_trans hu.1 ht.1, le_trans ht.2 hv.2⟩
  exact RegularDiagramMovie.freeEquiv_on_closed_interval H D hH huv
    (fun t ht => hemb t (hsub ht))
    (fun t ht => hcurve t (hsub ht) (hno t ht))
    (fun t ht => hheight t (hsub ht) (hno t ht))

end KnotHolonomy.Unknotting.DiagramEquivalence.FiniteMoveAssembly

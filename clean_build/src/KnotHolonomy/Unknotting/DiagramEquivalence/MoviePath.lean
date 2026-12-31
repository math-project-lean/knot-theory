import KnotHolonomy.Unknotting.DiagramEquivalence.MovieCrossing
import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy
import KnotHolonomy.Unknotting.PathCost

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.MoviePath
open KnotType GenericFiniteMovie FinitePerturbation MovieCrossing
local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

abbrev GoodTime (F : GenericHomotopy.Homotopy) :=
  {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ doubleEventTimes F}

def sliceClass {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F) (t : GoodTime F) : Knot :=
  mk (representative hF t.val t.property.1 t.property.2)

/-- An event-free interval has an actual compactly supported Euclidean ambient
motion, whose chart extension is an actual sphere diffeotopy. -/
theorem sliceClass_eq_of_no_events {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (a b : GoodTime F) (hab : a.val ≤ b.val)
    (hno : ∀ t ∈ Ioo a.val b.val, t ∉ doubleEventTimes F) :
    sliceClass hF a = sliceClass hF b := by
  have hn (t : ℝ) (ht : t ∈ Icc a.val b.val) : t ∉ doubleEventTimes F := by
    by_cases hta : t = a.val
    · simpa only [hta] using a.property.2
    by_cases htb : t = b.val
    · simpa only [htb] using b.property.2
    exact hno t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  let G : ℝ × Circle → Space := fun z => F (a.val + (b.val - a.val) * z.1, z.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ G :=
    hF.smooth.comp ((contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
  have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      a.val + (b.val - a.val) * s ∈ Icc a.val b.val := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hemb : ∀ s ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => G (s, x)) := by
    intro s hs
    have hst := ht s hs
    exact hF.embedding_of_not_event
      ⟨le_trans a.property.1.1 hst.1, le_trans hst.2 b.property.1.2⟩ (hn _ hst)
  obtain ⟨Φ, K, hK, hfix, hmove⟩ := exists_circle_endpoint_diffeotopy G hg hemb
  let Ψ := chartDiffeotopy SphereChart.northPole Φ K hK hfix
  apply (mk_eq_mk_iff _ _).mpr
  apply AmbientEquiv.of_diffeotopy Ψ
  intro x
  change Ψ.final (SphereChart.embedding (F (a.val, x))) = SphereChart.embedding (F (b.val, x))
  have hc : Ψ.final (SphereChart.embedding (F (a.val, x))) =
      SphereChart.embedding (Φ.final (F (a.val, x))) :=
    chartDiffeotopy_apply_embedding SphereChart.northPole Φ K hK hfix 1 (F (a.val, x))
  rw [hc]
  apply congrArg SphereChart.embedding
  simpa [G] using hmove x

/-- Finite exceptional times can be crossed by finitely many local bridges,
while event-free intervals identify their endpoint values. -/
private theorem finite_interval_reachable {Y : Type*} (R : Y → Y → Prop)
    (S : Set ℝ) (hS : S.Finite)
    (f : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S} → Y)
    (hgap : ∀ (a b : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S}), a.val ≤ b.val → (∀ t ∈ Ioo a.val b.val, t ∉ S) →
      Relation.ReflTransGen R (f a) (f b))
    (hjump : ∀ (a b : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S}), ∀ c ∈ S, a.val < c → c < b.val →
      ∃ (u v : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S}), a.val ≤ u.val ∧ u.val < c ∧ c < v.val ∧ v.val ≤ b.val ∧
        Relation.ReflTransGen R (f u) (f v))
    (a b : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S}) (hab : a.val ≤ b.val) :
    Relation.ReflTransGen R (f a) (f b) := by
  have aux : ∀ (T : Set ℝ), T.Finite → ∀ (a b : {t : ℝ // t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S}), a.val ≤ b.val →
      S ∩ Ioo a.val b.val ⊆ T → Relation.ReflTransGen R (f a) (f b) := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty =>
      intro a b hab hsub
      apply hgap a b hab
      intro t ht he
      exact hsub ⟨he, ht⟩
    | @insert c T hc hT ih =>
      intro a b hab hsub
      by_cases hactive : c ∈ S ∩ Ioo a.val b.val
      · obtain ⟨u, v, hau, huc, hcv, hvb, huv⟩ := hjump a b c hactive.1 hactive.2.1 hactive.2.2
        have hleft : S ∩ Ioo a.val u.val ⊆ T := by
          intro t ht
          have hm := hsub ⟨ht.1, ht.2.1, lt_trans ht.2.2 (lt_trans huc hactive.2.2)⟩
          rcases mem_insert_iff.mp hm with htc | hm
          · exfalso
            linarith [ht.2.2]
          · exact hm
        have hright : S ∩ Ioo v.val b.val ⊆ T := by
          intro t ht
          have hm := hsub ⟨ht.1, lt_trans (lt_trans hactive.2.1 hcv) ht.2.1, ht.2.2⟩
          rcases mem_insert_iff.mp hm with htc | hm
          · exfalso
            linarith [ht.2.1]
          · exact hm
        exact (ih a u hau hleft).trans (huv.trans (ih v b hvb hright))
      · apply ih a b hab
        intro t ht
        rcases mem_insert_iff.mp (hsub ht) with htc | hm
        · subst t
          exact False.elim (hactive ht)
        · exact hm
  exact aux S hS a b hab inter_subset_left

/-- Every two good times of an actual finite crossing movie are joined by a
finite path in the existing geometric Crossing relation on actual knot types. -/
theorem movie_reachable {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (a b : GoodTime F) (hab : a.val ≤ b.val) :
    Relation.ReflTransGen Crossing (sliceClass hF a) (sliceClass hF b) := by
  apply finite_interval_reachable Crossing (doubleEventTimes F) hF.finite_times (sliceClass hF)
    (a := a) (b := b) (hab := hab)
  · intro u v huv hno
    rw [sliceClass_eq_of_no_events hF u v huv hno]
  · intro a b c hc hac hcb
    obtain ⟨ε, hε, hau, hvb, hisol⟩ := exists_isolated_window hF hac hcb
    have hwindow : Icc (c - ε) (c + ε) ⊆ Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨le_trans a.property.1.1 (le_trans hau.le ht.1),
        le_trans ht.2 (le_trans hvb.le b.property.1.2)⟩
    have hleftI : c - ε ∈ Icc (c - ε) (c + ε) := ⟨le_rfl, by linarith⟩
    have hrightI : c + ε ∈ Icc (c - ε) (c + ε) := ⟨by linarith, le_rfl⟩
    have hnleft : c - ε ∉ doubleEventTimes F := by
      intro he
      have h := hisol _ hleftI he
      linarith
    have hnright : c + ε ∉ doubleEventTimes F := by
      intro he
      have h := hisol _ hrightI he
      linarith
    let u : GoodTime F := ⟨c - ε, hwindow hleftI, hnleft⟩
    let v : GoodTime F := ⟨c + ε, hwindow hrightI, hnright⟩
    obtain ⟨hcross⟩ := exists_crossingHomotopy_of_isolated_window hF hc hε hwindow hisol
      (representative hF u.val u.property.1 u.property.2)
      (representative hF v.val v.property.1 v.property.2) (fun _ => rfl) (fun _ => rfl)
    refine ⟨u, v, hau.le, ?_, ?_, hvb.le, Relation.ReflTransGen.single (Crossing.of_homotopy hcross)⟩
    · change c - ε < c
      linarith
    · change c < c + ε
      linarith

/-- The lifted endpoints of every actual finite crossing movie are connected
by a finite geometric crossing path. -/
theorem movie_endpoints_reachable {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F) :
    Relation.ReflTransGen Crossing
      (mk (liftRepresentative (fun x => F (0, x)) hF.endpoint_zero))
      (mk (liftRepresentative (fun x => F (1, x)) hF.endpoint_one)) := by
  have hn₀ : (0 : ℝ) ∉ doubleEventTimes F := by
    intro he
    obtain ⟨_, p, q, hpq, heq⟩ := mem_doubleEventTimes_iff.mp he
    exact hpq (hF.endpoint_zero.isEmbedding.injective heq)
  have hn₁ : (1 : ℝ) ∉ doubleEventTimes F := by
    intro he
    obtain ⟨_, p, q, hpq, heq⟩ := mem_doubleEventTimes_iff.mp he
    exact hpq (hF.endpoint_one.isEmbedding.injective heq)
  let a : GoodTime F := ⟨0, by norm_num, hn₀⟩
  let b : GoodTime F := ⟨1, by norm_num, hn₁⟩
  exact movie_reachable hF a b (by norm_num [a, b])

/-- Any two actual R3 circle embeddings have sphere lifts joined by a finite
path of the existing actual geometric crossing relation. -/
theorem lifts_reachable {f g : Circle → Space}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ g) :
    Relation.ReflTransGen Crossing (mk (liftRepresentative f hf)) (mk (liftRepresentative g hg)) := by
  obtain ⟨F, hF, hzero, hone⟩ := exists_finiteCrossingMovie_between hf hg
  have h₀ : liftRepresentative (fun x => F (0, x)) hF.endpoint_zero = liftRepresentative f hf := by
    apply DFunLike.ext
    intro x
    exact congrArg SphereChart.embedding (hzero x)
  have h₁ : liftRepresentative (fun x => F (1, x)) hF.endpoint_one = liftRepresentative g hg := by
    apply DFunLike.ext
    intro x
    exact congrArg SphereChart.embedding (hone x)
  simpa only [h₀, h₁] using movie_endpoints_reachable hF

/-- The preceding reachability supplies an actual finite path with a natural
number of geometric crossing edges. -/
theorem exists_exactPath_lifts {f g : Circle → Space}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ g) :
    ∃ n, ExactPath Crossing n (mk (liftRepresentative f hf)) (mk (liftRepresentative g hg)) :=
  (exists_exactPath_iff Crossing _ _).mpr (lifts_reachable hf hg)

end KnotHolonomy.Unknotting.DiagramEquivalence.MoviePath





import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped _root_.Topology ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStratifiedLiftPairsAdmitCountablyManyActualBufferedChanges

universe u v

-- Shrink in the common source and the preimage of the chosen injectivity window.
private theorem buffered_radius
    (e : OpenPartialHomeomorph E4 E4)
    (B W : Set E4) (hB : IsOpen B) (hW : IsOpen W)
    (x : E4) (hx : x ∈ B) (hsource : x ∈ e.source)
    (himage : e x ∈ W ∩ B) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall x r ⊆ Metric.ball x (2 * r) ∧
      closure (Metric.ball x (2 * r)) ⊆ B ∩ e.source ∧
      e '' closure (Metric.ball x (2 * r)) ⊆ W ∩ B := by
  let U : Set E4 := B ∩ (e.source ∩ e ⁻¹' (W ∩ B))
  have hopen : IsOpen U :=
    hB.inter (e.isOpen_inter_preimage (hW.inter hB))
  have hpoint : x ∈ U := ⟨hx, hsource, himage⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen x hpoint
  let r := δ / 4
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hsmall : 2 * r < δ := by
    dsimp [r]
    linarith
  have hclosed : Metric.closedBall x (2 * r) ⊆ U :=
    (Metric.closedBall_subset_ball hsmall).trans hsub
  have hbuffer : closure (Metric.ball x (2 * r)) ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans hclosed
  refine ⟨r, hr, Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro z hz
    have hzU := hbuffer hz
    exact ⟨hzU.1, hzU.2.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbuffer hz).2.2

-- The second coordinate is fixed by injectivity only on the indicated stratum.
private theorem graph_rectangle
    {X : Type u} (p q : E4 → X) (axis : X → Prop)
    (e : OpenPartialHomeomorph E4 E4)
    (B W : Set E4) (hB : IsOpen B) (hW : IsOpen W)
    (x y : E4) (hy : y ∈ W ∩ B)
    (hinj : InjOn q {z | z ∈ W ∩ B ∧ (axis (q z) ↔ axis (q y))})
    (r : ℝ) (hr : 0 < r)
    (hinner : Metric.closedBall x r ⊆ Metric.ball x (2 * r))
    (houter : closure (Metric.ball x (2 * r)) ⊆ B ∩ e.source)
    (himage : e '' closure (Metric.ball x (2 * r)) ⊆ W ∩ B)
    (hlift : ∀ z ∈ e.source, p z = q (e z)) :
    ∃ U : Set (E4 × E4), IsOpen U ∧ (x, y) ∈ U ∧
      ∀ t ∈ U, p t.1 = q t.2 → (axis (q t.2) ↔ axis (q y)) →
        t.1 ∈ interior (Metric.closedBall x r) ∧ e t.1 = t.2 := by
  let U : Set (E4 × E4) := Metric.ball x r ×ˢ (W ∩ B)
  have hU : IsOpen U := Metric.isOpen_ball.prod (hW.inter hB)
  have hxy : (x, y) ∈ U := ⟨Metric.mem_ball_self hr, hy⟩
  refine ⟨U, hU, hxy, ?_⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩ heq hstratum
  have hins : Metric.ball x r ⊆ interior (Metric.closedBall x r) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  have hzclosed : z ∈ closure (Metric.ball x (2 * r)) :=
    subset_closure (hinner (Metric.ball_subset_closedBall hz))
  have hzsource : z ∈ e.source := (houter hzclosed).2
  have hzw : q (e z) = q w := (hlift z hzsource).symm.trans heq
  have hwindow : e z ∈ W ∩ B := himage ⟨z, hzclosed, rfl⟩
  have hsame : axis (q (e z)) ↔ axis (q y) := by
    rw [hzw]
    exact hstratum
  let fiber : Set E4 := {w' | w' ∈ W ∩ B ∧ (axis (q w') ↔ axis (q y))}
  have hzfiber : e z ∈ fiber := ⟨hwindow, hsame⟩
  have hwfiber : w ∈ fiber := ⟨hw, hstratum⟩
  have hezw : e z = w :=
    hinj hzfiber hwfiber hzw
  exact ⟨hins hz, hezw⟩

-- Choose whole labels by projecting a countable subfamily of the open rectangles.
-- The relation itself need not be open, and may be empty.
private theorem select_on_relation
    {I : Type v} (P : I → Prop) (reads : I → E4 × E4 → Prop)
    (R : Set (E4 × E4))
    (hloc : ∀ t ∈ R, ∃ i : I, ∃ U : Set (E4 × E4),
      P i ∧ IsOpen U ∧ t ∈ U ∧ ∀ s ∈ R, s ∈ U → reads i s) :
    ∃ D : Set I, D.Countable ∧ (∀ i ∈ D, P i) ∧
      ∀ t ∈ R, ∃ i ∈ D, reads i t := by
  classical
  have hchoose : ∀ t : R, ∃ i : I, ∃ U : Set (E4 × E4),
      P i ∧ IsOpen U ∧ t.val ∈ U ∧ ∀ s ∈ R, s ∈ U → reads i s :=
    fun t => hloc t.val t.property
  let label : R → I := fun t => Classical.choose (hchoose t)
  have hwindow : ∀ t : R, ∃ U : Set (E4 × E4),
      P (label t) ∧ IsOpen U ∧ t.val ∈ U ∧
        ∀ s ∈ R, s ∈ U → reads (label t) s :=
    fun t => Classical.choose_spec (hchoose t)
  let U : R → Set (E4 × E4) := fun t => Classical.choose (hwindow t)
  have h : ∀ t : R,
      P (label t) ∧ IsOpen (U t) ∧ t.val ∈ U t ∧
        ∀ s ∈ R, s ∈ U t → reads (label t) s :=
    fun t => Classical.choose_spec (hwindow t)
  have hopen : ∀ t : R, IsOpen (U t) := fun t => (h t).2.1
  obtain ⟨T, hcount, hequal⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U hopen
  let D := label '' T
  have hcountD : D.Countable := hcount.image label
  refine ⟨D, hcountD, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact (h t).1
  · intro t ht
    let t₀ : R := ⟨t, ht⟩
    have htU : t ∈ ⋃ s : R, U s :=
      mem_iUnion.mpr ⟨t₀, (h t₀).2.2.1⟩
    have htT : t ∈ ⋃ s ∈ T, U s := by
      rw [hequal]
      exact htU
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp htT
    have hlabel : label s ∈ D := ⟨s, hs, rfl⟩
    have hreads : reads (label s) t :=
      (h s).2.2.2 t ht hts
    exact ⟨label s, hlabel, hreads⟩

-- Use neither measurability nor any topological assumption on the axis.
private theorem select_both_strata
    {I : Type v} (P : I → Prop) (reads : I → E4 × E4 → Prop)
    (R : Set (E4 × E4)) (S : E4 × E4 → Prop)
    (hloc : ∀ t ∈ R, ∃ i : I, ∃ U : Set (E4 × E4),
      P i ∧ IsOpen U ∧ t ∈ U ∧
        ∀ s ∈ R, s ∈ U → (S s ↔ S t) → reads i s) :
    ∃ D : Set I, D.Countable ∧ (∀ i ∈ D, P i) ∧
      ∀ t ∈ R, ∃ i ∈ D, reads i t := by
  let layer := fun b : Prop => {t | t ∈ R ∧ (S t ↔ b)}
  have hsingle : ∀ b : Prop,
      ∃ D : Set I, D.Countable ∧ (∀ i ∈ D, P i) ∧
        ∀ t ∈ layer b, ∃ i ∈ D, reads i t := by
    intro b
    apply select_on_relation P reads (layer b)
    intro t ht
    obtain ⟨i, U, hi, hopen, hmem, hread⟩ := hloc t ht.1
    refine ⟨i, U, hi, hopen, hmem, ?_⟩
    intro s hs hsU
    have hst : S s ↔ S t := hs.2.trans ht.2.symm
    exact hread s hs.1 hsU hst
  obtain ⟨D₁, hc₁, hp₁, hread₁⟩ := hsingle True
  obtain ⟨D₂, hc₂, hp₂, hread₂⟩ := hsingle False
  refine ⟨D₁ ∪ D₂, hc₁.union hc₂, ?_, ?_⟩
  · intro i hi
    rcases hi with hi | hi
    · exact hp₁ i hi
    · exact hp₂ i hi
  · intro t ht
    by_cases h : S t
    · have hmem : t ∈ layer True := ⟨ht, iff_true_intro h⟩
      obtain ⟨i, hi, hit⟩ := hread₁ t hmem
      exact ⟨i, Or.inl hi, hit⟩
    · have hmem : t ∈ layer False := ⟨ht, iff_false_intro h⟩
      obtain ⟨i, hi, hit⟩ := hread₂ t hmem
      exact ⟨i, Or.inr hi, hit⟩

-- Finiteness is needed only after projection to the compact source.
private theorem finite_source_selection
    {I : Type v} (D : Set I) (K : I → Set E4)
    (C : Set E4) (hC : IsCompact C)
    (hcover : ∀ x ∈ C, ∃ i ∈ D, x ∈ interior (K i)) :
    ∃ J : Finset I, (↑J : Set I) ⊆ D ∧
      ∀ x ∈ C, ∃ i ∈ J, x ∈ interior (K i) := by
  classical
  let U := fun i => interior (K i)
  have hopen : ∀ i ∈ D, IsOpen (U i) := fun _ _ => isOpen_interior
  have hsub : C ⊆ ⋃ i ∈ D, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  obtain ⟨T, hTD, hfin, hT⟩ := hC.elim_finite_subcover_image hopen hsub
  let J := hfin.toFinset
  have hmembers : ∀ i, i ∈ J ↔ i ∈ T := fun _ => hfin.mem_toFinset
  have hJD : (↑J : Set I) ⊆ D := by
    intro i hi
    exact hTD ((hmembers i).mp hi)
  refine ⟨J, hJD, ?_⟩
  intro x hx
  have hxT : x ∈ ⋃ i ∈ T, U i := hT hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxT
  have hiJ : i ∈ J := (hmembers i).mpr hi
  exact ⟨i, hiJ, hxi⟩

theorem one_countable_family_of_genuine_local_graphs_reads_every_pair_and_finitely_covers_each_compact_source :
  ∀ {X : Type u} {A : Type v} (p q : E4 → X) (axis : X → Prop)
    (F : A → OpenPartialHomeomorph E4 E4) (good : A → Prop),
    let B : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
    (∀ y ∈ B, ∃ W : Set E4, IsOpen W ∧ y ∈ W ∧
      InjOn q {z | z ∈ W ∩ B ∧ (axis (q z) ↔ axis (q y))}) →
    (∀ x ∈ B, ∀ y ∈ B, p x = q y →
      ∃ a : A, good a ∧ x ∈ (F a).source ∧ F a x = y ∧
        ∀ z ∈ (F a).source, p z = q (F a z)) →
    let O := fun i : A × E4 × ℝ => Metric.ball i.2.1 (2 * i.2.2)
    let K := fun i : A × E4 × ℝ => Metric.closedBall i.2.1 i.2.2
    ∃ D : Set (A × E4 × ℝ), D.Countable ∧
      (∀ i ∈ D, good i.1 ∧ 0 < i.2.2 ∧ IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i ∧
        closure (O i) ⊆ B ∩ (F i.1).source ∧ F i.1 '' closure (O i) ⊆ B ∧
        ∀ z ∈ (F i.1).source, p z = q (F i.1 z)) ∧
      (∀ x ∈ B, ∀ y ∈ B, p x = q y →
        ∃ i ∈ D, x ∈ interior (K i) ∧ F i.1 x = y) ∧
      ∀ C : Set E4, IsCompact C → C ⊆ B → (∀ x ∈ C, ∃ y ∈ B, p x = q y) →
        ∃ J : Finset (A × E4 × ℝ), (↑J : Set (A × E4 × ℝ)) ⊆ D ∧
          ∀ x ∈ C, ∃ i ∈ J, x ∈ interior (K i) := by
  intro X A p q axis F good B hinj hchange O K
  let P : A × E4 × ℝ → Prop := fun i =>
    good i.1 ∧ 0 < i.2.2 ∧ IsOpen (O i) ∧ IsCompact (K i) ∧ K i ⊆ O i ∧
      closure (O i) ⊆ B ∩ (F i.1).source ∧ F i.1 '' closure (O i) ⊆ B ∧
      ∀ z ∈ (F i.1).source, p z = q (F i.1 z)
  let reads : A × E4 × ℝ → E4 × E4 → Prop := fun i t =>
    t.1 ∈ interior (K i) ∧ F i.1 t.1 = t.2
  let R : Set (E4 × E4) := {t | t.1 ∈ B ∧ t.2 ∈ B ∧ p t.1 = q t.2}
  let S : E4 × E4 → Prop := fun t => axis (q t.2)
  have hB : IsOpen B := Metric.isOpen_ball

  -- Keep the original label while shrinking only its geometric window.
  have hlocal : ∀ t ∈ R, ∃ i : A × E4 × ℝ, ∃ U : Set (E4 × E4),
      P i ∧ IsOpen U ∧ t ∈ U ∧
        ∀ s ∈ R, s ∈ U → (S s ↔ S t) → reads i s := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    obtain ⟨W, hW, hyW, hq⟩ := hinj y hy
    obtain ⟨a, ha, hxsource, hvalue, hlift⟩ := hchange x hx y hy hxy
    have hywin : y ∈ W ∩ B := ⟨hyW, hy⟩
    have hxwin : F a x ∈ W ∩ B := by
      rw [hvalue]
      exact hywin
    obtain ⟨r, hr, hinner, houter, himage⟩ :=
      buffered_radius (F a) B W hB hW x hx hxsource hxwin
    let i : A × E4 × ℝ := (a, x, r)
    have hopen : IsOpen (O i) := Metric.isOpen_ball
    have hKO : K i ⊆ O i := hinner
    have hsource : closure (O i) ⊆ B ∩ (F i.1).source := houter
    have hcompact : IsCompact (K i) := isCompact_closedBall x r
    have himageB : F a '' closure (O i) ⊆ B := by
      intro w hw
      exact (himage hw).2
    have hi : P i :=
      ⟨ha, hr, hopen, hcompact, hKO, hsource, himageB, hlift⟩
    obtain ⟨U, hU, hmem, hgraph⟩ :=
      graph_rectangle p q axis (F a) B W hB hW x y hywin hq
        r hr hinner houter himage hlift
    refine ⟨i, U, hi, hU, hmem, ?_⟩
    intro s hs hsU hsame
    exact hgraph s hsU hs.2.2 hsame

  obtain ⟨D, hcount, hvalid, hcover⟩ :=
    select_both_strata P reads R S hlocal
  have hpairs : ∀ x ∈ B, ∀ y ∈ B, p x = q y →
      ∃ i ∈ D, x ∈ interior (K i) ∧ F i.1 x = y := by
    intro x hx y hy hxy
    have hmem : (x, y) ∈ R := ⟨hx, hy, hxy⟩
    exact hcover (x, y) hmem
  refine ⟨D, hcount, hvalid, hpairs, ?_⟩
  intro C hC hCB htarget
  apply finite_source_selection D K C hC
  intro x hx
  obtain ⟨y, hy, hxy⟩ := htarget x hx
  obtain ⟨i, hi, hinside, _⟩ := hpairs x (hCB hx) y hy hxy
  exact ⟨i, hi, hinside⟩

end KnotHolonomy.ProofExecution20261113.OriginalStratifiedLiftPairsAdmitCountablyManyActualBufferedChanges

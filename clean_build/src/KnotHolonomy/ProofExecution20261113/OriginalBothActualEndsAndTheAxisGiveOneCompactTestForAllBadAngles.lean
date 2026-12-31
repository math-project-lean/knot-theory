import KnotHolonomy.ProofExecution20261113.OriginalOneKnotPoleMakesTheUniformEndLimitIndependentOfTheSpatialChartBounds

noncomputable section

open Set Filter Manifold
open scoped _root_.Topology Manifold ContDiff EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1500000

open OriginalOneKnotPoleMakesTheUniformEndLimitIndependentOfTheSpatialChartBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

variable {K : Representative} {disk : ImmersedDisk K}

/-- A slice at positive time uses the ambient inclusion even at knot points. -/
private theorem continuous_slice (G : Completion.Geometry disk)
    (e : Bool) (t : Completion.PositiveTime)
    (c : Completion.Ambient disk → ℝ) (hc : Continuous c) :
    Continuous (fun x : UnitS3 => c (ASDGeometry.openEndMap (d := disk) e (x, t))) := by
  have he : Continuous (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.continuous
    · exact G.outerOpenEnd_openEmbedding.continuous
  have hs : Continuous (fun x : UnitS3 => (x, t)) :=
    continuous_id.prodMk continuous_const
  exact hc.comp (he.comp hs)

/-- Uniformity is needed on the entire sphere. The actual equality of the
slice with the ambient function is only required beyond the given radius. -/
private theorem far_slice (disk : ImmersedDisk K) (e : Bool)
    (c : Completion.Ambient disk → ℝ) (a : ℝ → UnitS3 → ℝ)
    (R : ℝ) (hR : 1 ≤ R)
    (ha : ∀ t (ht : R ≤ t) x, a t x = c (ASDGeometry.openEndMap (d := disk) e
      (x, ⟨t, by change 0 < t; linarith⟩)))
    (hu : TendstoUniformly a (fun _ => 1) atTop) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p : UnitS3 × Completion.PositiveTime,
      T ≤ p.2.val → 1 / 2 < c (ASDGeometry.openEndMap (d := disk) e p) := by
  have hnear : ∀ᶠ t in atTop, ∀ x, dist (1 : ℝ) (a t x) < 1 / 2 :=
    Metric.tendstoUniformly_iff.mp hu (1 / 2) (by norm_num)
  obtain ⟨S, hS⟩ := eventually_atTop.1 hnear
  refine ⟨max R S, hR.trans (le_max_left _ _), ?_⟩
  rintro ⟨x, t⟩ ht
  have htR : R ≤ t.val := (le_max_left R S).trans ht
  have htS : S ≤ t.val := (le_max_right R S).trans ht
  have hdist := hS t.val htS x
  rw [Real.dist_eq] at hdist
  have hgt : 1 / 2 < a t.val x := by
    linarith [(abs_lt.mp hdist).2]
  rw [ha t.val htR x] at hgt
  exact hgt

/-- With a single additional unit of height, both weak lower bounds
on time hold strictly above the common cut in the completion. -/
private theorem common_height (disk : ImmersedDisk K)
    (c : Completion.Ambient disk → ℝ)
    (he : ∀ e : Bool, ∃ T : ℝ, 1 ≤ T ∧ ∀ p : UnitS3 × Completion.PositiveTime,
      T ≤ p.2.val → 1 / 2 < c (ASDGeometry.openEndMap (d := disk) e p)) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c p := by
  obtain ⟨A, hA, hinner⟩ := he false
  obtain ⟨B, _, houter⟩ := he true
  let S := max A B
  have hS : 1 ≤ S := hA.trans (le_max_left A B)
  refine ⟨S + 1, by linarith, ?_⟩
  intro p hp
  have hgt : S < actualCompletedHeight disk p := by linarith
  obtain ⟨e, z, hz, hzp⟩ :=
    actual_completed_height_above_core_is_on_an_original_end disk S (by linarith) p hgt
  rw [← hzp]
  cases e
  · exact hinner z ((le_max_left A B).trans hz.le)
  · exact houter z ((le_max_right A B).trans hz.le)

/-- A closed ambient sublevel inside a compact height sublevel. -/
private theorem compact_ambient (disk : ImmersedDisk K)
    (c : Completion.Ambient disk → ℝ) (hc : Continuous c)
    (T : ℝ) (hT : 1 ≤ T)
    (hfar : ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c p) :
    IsCompact {p | c p ≤ 0} := by
  have hbody : IsCompact {p | actualCompletedHeight disk p ≤ T} :=
    actualCompletedHeight_sublevel_isCompact disk T (by linarith)
  have hclosed : IsClosed {p | c p ≤ 0} := isClosed_le hc continuous_const
  refine hbody.of_isClosed_subset hclosed ?_
  intro p hp
  change c p ≤ 0 at hp
  change actualCompletedHeight disk p ≤ T
  by_contra! h
  linarith [hfar p h.le]

/-- The ambient closed set misses the entire completed surface. Hence
its lift to the complement has exactly that set as its image. -/
private theorem compact_lift (G : Completion.Geometry disk)
    (c : Completion.Ambient disk → ℝ)
    (haxis : ∀ s, c (Completion.surfaceMap disk s) = 1)
    (hcompact : IsCompact {p | c p ≤ 0}) :
    IsCompact {q : ASDGeometry.Complement G | c q.val ≤ 0} := by
  let P := ASDGeometry.Complement G
  let i : P → Completion.Ambient disk := fun q => q.val
  let B : Set P := {q | c q.val ≤ 0}
  have hi : Topology.IsInducing i := ⟨rfl⟩
  have heq : i '' B = {p | c p ≤ 0} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      change c p ≤ 0 at hp
      have havoid : p ∉ range (Completion.surfaceMap disk) := by
        rintro ⟨s, rfl⟩
        rw [haxis s] at hp
        norm_num at hp
      exact ⟨⟨p, havoid⟩, hp, rfl⟩
  change IsCompact B
  rw [hi.isCompact_iff, heq]
  exact hcompact

/-- A single plateau works simultaneously at all points of B. -/
private theorem compact_plateau (G : Completion.Geometry disk)
    (B : Set (ASDGeometry.Complement G)) (hB : IsCompact B) :
    ∃ χ : ASDGeometry.Complement G → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ q ∈ B, χ =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ q ∈ B, χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0) := by
  let P := ASDGeometry.Complement G
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  obtain ⟨A, hA, hBA, _, hAc⟩ :=
    exists_open_between_and_isCompact_closure hB isOpen_univ (subset_univ B)
  obtain ⟨W, hW, hBW, hWA, _⟩ :=
    exists_open_between_and_isCompact_closure hB hA hBA
  obtain ⟨χ, hχ, _, hsupport, hone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓡 4) (n := (⊤ : ENat))
      hA isClosed_closure hWA
  have hcompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [tsupport, hsupport]
    exact hAc
  have hgerm : ∀ q ∈ B, χ =ᶠ[𝓝 q] fun _ => 1 := by
    intro q hq
    filter_upwards [hW.mem_nhds (hBW hq)] with y hy
    exact (hone y).mp (subset_closure hy)
  refine ⟨χ, hχ, hcompact, hgerm, ?_⟩
  intro q hq
  have hg := hgerm q hq
  have hv : χ q = 1 := hg.eq_of_nhds
  refine ⟨hv, ?_⟩
  have hmf := hg.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  unfold mvfderiv
  rw [hmf, mfderiv_const, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- No continuity of the supported field is needed. -/
private theorem support_in_plateau (G : Completion.Geometry disk)
    (c : Completion.Ambient disk → ℝ)
    (hB : IsCompact {q : ASDGeometry.Complement G | c q.val ≤ 0})
    {Z : Type} [Zero Z] (f : ASDGeometry.Complement G → Z)
    (hf : ∀ q, 0 < c q.val → f q = 0) :
    tsupport f ⊆ {q | c q.val ≤ 0} ∧ HasCompactSupport f := by
  have hsub : Function.support f ⊆ {q | c q.val ≤ 0} := by
    intro q hq
    exact le_of_not_gt fun hpos => hq (hf q hpos)
  have ht : tsupport f ⊆ {q | c q.val ≤ 0} :=
    closure_minimal hsub hB.isClosed
  exact ⟨ht, hB.of_isClosed_subset isClosed_closure ht⟩

/-- A smooth regularization of the inverse factor. Turning the denominator
into one on the zero side avoids any division at the antipodal angle. -/
private theorem regularized_inverse :
    ∃ h : ℝ → ℝ,
      ContDiff ℝ ∞ h ∧
      (∀ x, x ≤ -1 / 2 → h x = 0) ∧
      (∀ x, 0 ≤ x → h x = (1 + x)⁻¹) ∧
      (∀ x, |h x| ≤ 2) := by
  let t : ℝ → ℝ := fun x => Real.smoothTransition (2 * x + 1)
  have ht : ContDiff ℝ ∞ t :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hzero (x : ℝ) (hx : x ≤ -1 / 2) : t x = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith : 2 * x + 1 ≤ 0)
  have hone (x : ℝ) (hx : 0 ≤ x) : t x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * x + 1)
  have hn (x : ℝ) : 0 ≤ t x := Real.smoothTransition.nonneg _
  have hl (x : ℝ) : t x ≤ 1 := Real.smoothTransition.le_one _
  let D : ℝ → ℝ := fun x => 1 + t x * x
  have hD : ContDiff ℝ ∞ D := contDiff_const.add (ht.mul contDiff_id)
  have hlower (x : ℝ) : 1 / 2 ≤ D x := by
    change 1 / 2 ≤ 1 + t x * x
    by_cases h : x ≤ -1 / 2
    · rw [hzero x h]
      norm_num
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hn x)
    linarith [hl x]
  have hp (x : ℝ) : 0 < D x := by linarith [hlower x]
  refine ⟨fun x => t x / D x, ht.div hD (fun x => (hp x).ne'), ?_, ?_, ?_⟩
  · intro x hx
    change t x / D x = 0
    rw [hzero x hx, zero_div]
  · intro x hx
    simp only [D, hone x hx, one_mul, one_div]
  · intro x
    rw [abs_of_nonneg (div_nonneg (hn x) (hp x).le), div_le_iff₀ (hp x)]
    linarith [hl x, hlower x]

/-- One compact test for every field supported at nonpositive angles,
with a smooth scalar inverse common to both ends. -/
theorem both_actual_ends_and_the_axis_give_one_compact_test_for_all_bad_angles :
    ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ c : Completion.Ambient disk → ℝ, Continuous c →
    (∀ s, c (Completion.surfaceMap disk s) = 1) →
    (∀ e : Bool,
      let L := ASDGeometry.endKnot (K := K) e
      let O : Set UnitS3 := (range (fun z : Circle => L z))ᶜ
      let Y := EndBase K e
      let σ := fun y : Y => stereographic' 3 (L (1 : Circle)) y.val
      ∃ a d : ℝ → UnitS3 → ℝ, ∃ R δ C : ℝ, ∃ hR : 1 ≤ R,
        0 < δ ∧ 0 ≤ C ∧
        (∀ t (ht : R ≤ t) x, a t x = c (ASDGeometry.openEndMap (d := disk) e
          (x, ⟨t, by change 0 < t; linarith⟩))) ∧
        (∀ t, R ≤ t → ∀ z ∉ O, a t z = 1) ∧
        (∀ x ∈ O, ∀ t, R ≤ t →
          HasDerivAt (fun s => a s x) (d t x) t ∧
          ‖d t x‖ ≤ C * Real.exp (-δ * t)) ∧
        (∀ x : Y, ∃ r Cx : ℝ, 0 < r ∧ 0 ≤ Cx ∧
          ∀ t, R ≤ t → ∃ f : Model 3 → ℝ,
            (∀ y : Y, σ y ∈ Metric.ball (σ x) r → f (σ y) = a t y.val) ∧
            (∀ u ∈ Metric.ball (σ x) r,
              DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ Cx * Real.exp (-δ * t)))) →
    let B : Set P := {q | c q.val ≤ 0}
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c p) ∧
    IsCompact B ∧
    (∃ χ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ q ∈ B, χ =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ q ∈ B, χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0) ∧
      (∀ {Z : Type} [Zero Z] (f : P → Z), (∀ q, 0 < c q.val → f q = 0) →
        tsupport f ⊆ B ∧ HasCompactSupport f)) ∧
    (∃ h : ℝ → ℝ,
      ContDiff ℝ ∞ h ∧
      (∀ x, x ≤ -1 / 2 → h x = 0) ∧
      (∀ x, 0 ≤ x → h x = (1 + x)⁻¹) ∧
      (∀ x, |h x| ≤ 2)) := by
  intro K disk G P c hc haxis hends B
  have hboth : ∀ e : Bool, ∃ T : ℝ, 1 ≤ T ∧ ∀ p : UnitS3 × Completion.PositiveTime,
      T ≤ p.2.val → 1 / 2 < c (ASDGeometry.openEndMap (d := disk) e p) := by
    intro e
    obtain ⟨a, d, R, δ, C, hR, hδ, hC, ha, hclosed, htime, hspace⟩ := hends e
    have hcont (t : ℝ) (ht : R ≤ t) : Continuous (a t) := by
      let s : Completion.PositiveTime := ⟨t, by change 0 < t; linarith⟩
      have heq : a t = fun x => c (ASDGeometry.openEndMap (d := disk) e (x, s)) :=
        funext (ha t ht)
      rw [heq]
      exact continuous_slice G e s c hc
    have hu := one_knot_pole_makes_the_uniform_end_limit_independent_of_the_spatial_chart_bounds
      G e a d R δ C hδ hC hcont hclosed htime hspace
    exact far_slice disk e c a R hR ha hu.2.1
  obtain ⟨T, hT, hfar⟩ := common_height disk c hboth
  have hamb := compact_ambient disk c hc T hT hfar
  have hB : IsCompact B := compact_lift G c haxis hamb
  obtain ⟨χ, hχ, hs, hg, hd⟩ := compact_plateau G B hB
  refine ⟨⟨T, hT, hfar⟩, hB, ⟨χ, hχ, hs, hg, hd, ?_⟩, regularized_inverse⟩
  intro Z inst f hf
  exact support_in_plateau G c hB f hf

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ c : Completion.Ambient disk → ℝ, Continuous c →
    (∀ s, c (Completion.surfaceMap disk s) = 1) →
    (∀ e : Bool,
      let L := ASDGeometry.endKnot (K := K) e
      let O : Set UnitS3 := (range (fun z : Circle => L z))ᶜ
      let Y := EndBase K e
      let σ := fun y : Y => stereographic' 3 (L (1 : Circle)) y.val
      ∃ a d : ℝ → UnitS3 → ℝ, ∃ R δ C : ℝ, ∃ hR : 1 ≤ R,
        0 < δ ∧ 0 ≤ C ∧
        (∀ t (ht : R ≤ t) x, a t x = c (ASDGeometry.openEndMap (d := disk) e
          (x, ⟨t, by change 0 < t; linarith⟩))) ∧
        (∀ t, R ≤ t → ∀ z ∉ O, a t z = 1) ∧
        (∀ x ∈ O, ∀ t, R ≤ t →
          HasDerivAt (fun s => a s x) (d t x) t ∧
          ‖d t x‖ ≤ C * Real.exp (-δ * t)) ∧
        (∀ x : Y, ∃ r Cx : ℝ, 0 < r ∧ 0 ≤ Cx ∧
          ∀ t, R ≤ t → ∃ f : Model 3 → ℝ,
            (∀ y : Y, σ y ∈ Metric.ball (σ x) r → f (σ y) = a t y.val) ∧
            (∀ u ∈ Metric.ball (σ x) r,
              DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ Cx * Real.exp (-δ * t)))) →
    let B : Set P := {q | c q.val ≤ 0}
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c p) ∧
    IsCompact B ∧
    (∃ χ : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ q ∈ B, χ =ᶠ[𝓝 q] fun _ => 1) ∧
      (∀ q ∈ B, χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0) ∧
      (∀ {Z : Type} [Zero Z] (f : P → Z), (∀ q, 0 < c q.val → f q = 0) →
        tsupport f ⊆ B ∧ HasCompactSupport f)) ∧
    (∃ h : ℝ → ℝ,
      ContDiff ℝ ∞ h ∧
      (∀ x, x ≤ -1 / 2 → h x = 0) ∧
      (∀ x, 0 ≤ x → h x = (1 + x)⁻¹) ∧
      (∀ x, |h x| ≤ 2)) := both_actual_ends_and_the_axis_give_one_compact_test_for_all_bad_angles

end KnotHolonomy.ProofExecution20261113.OriginalBothActualEndsAndTheAxisGiveOneCompactTestForAllBadAngles

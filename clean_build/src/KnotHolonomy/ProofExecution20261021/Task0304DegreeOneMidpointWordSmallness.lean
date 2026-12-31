import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Degree-one midpoint words on the actual lifted singular simplex

Only the actual one-simplex is used. The existing leftTop/rightTop maps are
composed in the same order as precompSimplex_comp. Their interval coordinate
contracts by one half at each letter. The compact metric space in the proof is
unitInterval; no metric instance or all-degree mesh framework is installed on
the actual simplex domain.

The final statement concerns a finite family of the existing universe-lifted
singularSimplex X 1 and EVERY word of length at least N. It neither changes the
actual ULift rational coefficient object nor proves an sd1-power word expansion,
a small-chain predicate, or a chain splitting theorem.
-/
noncomputable section
open CategoryTheory Convexity Set Filter
open scoped Simplicial Topology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304DegreeOneMidpointWordSmallness
open KnotHolonomy.Task0304SingularMidpointSimplexGeometry
open KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne

set_option autoImplicit false

/-- Ordered words in the SAME two actual lifted one-simplex maps. -/
def wordTop (w : List Bool) :
    (SimplexCategory.toTop.{u}).obj ⦋1⦌ ⟶ (SimplexCategory.toTop.{u}).obj ⦋1⦌ :=
  match w with
  | [] => 𝟙 _
  | false :: w => leftTop ≫ wordTop w
  | true :: w => rightTop ≫ wordTop w

private abbrev D1 : Type u := (SimplexCategory.toTop.{u}).obj ⦋1⦌

private noncomputable def d1Interval : D1.{u} ≃ₜ unitInterval :=
  (Homeomorph.ulift.{u, 0}).trans StdSimplex.homeomorphI

private def coordinate (x : D1.{u}) : ℝ := (d1Interval x : ℝ)

private theorem coordinate_left (x : D1.{u}) :
    coordinate (leftTop x) = coordinate x / 2 := by
  change (StdSimplex.homeomorphI (left x.down)).val =
    (StdSimplex.homeomorphI x.down).val / 2
  simp [left] <;> rfl

private theorem coordinate_right (x : D1.{u}) :
    coordinate (rightTop x) = (1 + coordinate x) / 2 := by
  change (StdSimplex.homeomorphI (right x.down)).val =
    (1 + (StdSimplex.homeomorphI x.down).val) / 2
  simp [right] <;> rfl

private theorem word_coordinate_distance (w : List Bool) (x y : D1.{u}) :
    |coordinate (wordTop w x) - coordinate (wordTop w y)| =
      (1 / 2 : ℝ) ^ w.length * |coordinate x - coordinate y| := by
  induction w generalizing x y with
  | nil => simp [wordTop]
  | cons b w ih =>
    cases b with
    | false =>
      change |coordinate (wordTop w (leftTop x)) -
          coordinate (wordTop w (leftTop y))| =
        (1 / 2 : ℝ) ^ (w.length + 1) * |coordinate x - coordinate y|
      rw [ih (leftTop x) (leftTop y), coordinate_left, coordinate_left]
      have hhalf : abs (coordinate x / 2 - coordinate y / 2) =
          (1 / 2 : ℝ) * abs (coordinate x - coordinate y) := by
        rw [← sub_div, abs_div]
        norm_num <;> ring
      rw [hhalf, pow_succ]
      ring
    | true =>
      change |coordinate (wordTop w (rightTop x)) -
          coordinate (wordTop w (rightTop y))| =
        (1 / 2 : ℝ) ^ (w.length + 1) * |coordinate x - coordinate y|
      rw [ih (rightTop x) (rightTop y), coordinate_right, coordinate_right]
      have hdiff : (1 + coordinate x) / 2 - (1 + coordinate y) / 2 =
          (coordinate x - coordinate y) / 2 := by ring
      rw [hdiff, abs_div, pow_succ]
      norm_num <;> ring

private theorem word_coordinate_bound (w : List Bool) (x y : D1.{u}) :
    |coordinate (wordTop w x) - coordinate (wordTop w y)| ≤
      (1 / 2 : ℝ) ^ w.length := by
  rw [word_coordinate_distance]
  have hx := (d1Interval x).property
  have hy := (d1Interval y).property
  have hdiff : |coordinate x - coordinate y| ≤ 1 := by
    apply abs_le.2
    constructor
    · change -(1 : ℝ) ≤ (d1Interval x : ℝ) - (d1Interval y : ℝ)
      linarith [hx.1, hy.2]
    · change (d1Interval x : ℝ) - (d1Interval y : ℝ) ≤ 1
      linarith [hx.2, hy.1]
  calc
    (1 / 2 : ℝ) ^ w.length * |coordinate x - coordinate y| ≤
        (1 / 2 : ℝ) ^ w.length * 1 :=
      mul_le_mul_of_nonneg_left hdiff (pow_nonneg (by norm_num) _)
    _ = (1 / 2 : ℝ) ^ w.length := mul_one _

/-- A common depth for a finite actual degree-one family, valid for ALL longer words. -/
theorem finite_family_eventually_midpoint_words_small
    (X : TopCat.{u}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    (F : Finset (singularSimplex X 1)) :
    ∃ N : ℕ, ∀ σ ∈ F, ∀ w : List Bool, N ≤ w.length →
      Set.range (precompSimplex (wordTop w) σ).down ⊆ U ∨
      Set.range (precompSimplex (wordTop w) σ).down ⊆ V := by
  classical
  have hfamily : ∀ σ ∈ F, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ w : List Bool, w.length = n →
        Set.range (precompSimplex (wordTop w) σ).down ⊆ U ∨
        Set.range (precompSimplex (wordTop w) σ).down ⊆ V := by
    intro σ hσ
    let p : unitInterval → X := fun r => σ.down (d1Interval.symm r)
    have hp : Continuous p := σ.down.hom.continuous.comp d1Interval.symm.continuous
    let W : Bool → Set unitInterval := fun b => if b then p ⁻¹' V else p ⁻¹' U
    have hWopen : ∀ b : Bool, IsOpen (W b) := by
      intro b
      cases b with
      | false => simpa [W] using hU.preimage hp
      | true => simpa [W] using hV.preimage hp
    have hWcover : ⋃ b : Bool, W b = Set.univ := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hr : p r ∈ U ∪ V := by rw [hcover]; trivial
      rcases hr with hr | hr
      · exact ⟨false, by simpa [W] using hr⟩
      · exact ⟨true, by simpa [W] using hr⟩
    obtain ⟨ε, hε, hsmall⟩ := CompactSpace.lebesgue_number_lemma W hWopen hWcover
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hevent : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ^ n < ε :=
      hpow.eventually (Iio_mem_nhds hε)
    filter_upwards [hevent] with n hn
    intro w hw
    let S : Set unitInterval := Set.range (fun x : D1.{u} => d1Interval (wordTop w x))
    have hSnonempty : S.Nonempty := Set.range_nonempty _
    have hdiam : Metric.diam S ≤ (1 / 2 : ℝ) ^ w.length := by
      apply Metric.diam_le_of_forall_dist_le (pow_nonneg (by norm_num) _)
      rintro r ⟨x, rfl⟩ s ⟨y, rfl⟩
      simpa [coordinate, Real.dist_eq, Subtype.dist_eq] using word_coordinate_bound w x y
    have hdiamε : Metric.diam S ≤ ε := hdiam.trans (by simpa only [hw] using hn.le)
    obtain ⟨b, hb⟩ := hsmall S hSnonempty hdiamε
    cases b with
    | false =>
      left
      rintro y ⟨x, rfl⟩
      change σ.down (wordTop w x) ∈ U
      have hi := hb (show d1Interval (wordTop w x) ∈ S from ⟨x, rfl⟩)
      simpa [W, p] using hi
    | true =>
      right
      rintro y ⟨x, rfl⟩
      change σ.down (wordTop w x) ∈ V
      have hi := hb (show d1Interval (wordTop w x) ∈ S from ⟨x, rfl⟩)
      simpa [W, p] using hi
  have hcommon : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ σ ∈ F, ∀ w : List Bool, w.length = n →
        Set.range (precompSimplex (wordTop w) σ).down ⊆ U ∨
        Set.range (precompSimplex (wordTop w) σ).down ⊆ V :=
    (Filter.eventually_all_finset F).2 hfamily
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hcommon
  refine ⟨N, ?_⟩
  intro σ hσ w hw
  exact hN w.length hw σ hσ w rfl

end KnotHolonomy.ProofExecution20261021.Task0304DegreeOneMidpointWordSmallness

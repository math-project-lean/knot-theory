import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
C0306-311 / finitecap:IF01. Independent Mathlib-only source development.
Implementation of the fixed coefficient foundation. Validation receipts
and completion status are tracked separately; no status is inferred here.

Literal real/complex Bochner coefficient integrals are the selected013 path.
No unrelated Riemann-library equality is assumed. The finite-measure grid
calculation below is the quantitative bridge to those actual cell sums.
No original SOURCE premise, DR/PD conclusion, or Native* schema is added.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.IF01

/-- Actual one-dimensional coefficient and its derivative. These are
regularity data, not an assumed FTC or integrability conclusion. -/
structure C1Coefficient where
  value : ℝ → ℂ
  derivative : ℝ → ℂ
  continuous_value : Continuous value
  continuous_derivative : Continuous derivative
  hasDerivAt : ∀ t, HasDerivAt value (derivative t) t

/-- Produces BOTH integrability and the actual FTC equation from the
coefficient data. All endpoints are literal, including reversed intervals. -/
theorem coefficient_ftc (f : C1Coefficient) (a b : ℝ) :
    IntervalIntegrable f.derivative volume a b ∧
      (∫ t in a..b, f.derivative t) = f.value b - f.value a := by
  have hi : IntervalIntegrable f.derivative volume a b :=
    f.continuous_derivative.intervalIntegrable a b
  refine ⟨hi, ?_⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => f.hasDerivAt t) hi

/-- The boundary chart coefficient has the outward-first MINUS endpoint
when its positive inward-coordinate outer endpoint vanishes. -/
theorem inward_coefficient_ftc (f : C1Coefficient) (R : ℝ)
    (hR : f.value R = 0) :
    (∫ t in (0 : ℝ)..R, f.derivative t) = -f.value 0 := by
  rw [(coefficient_ftc f 0 R).2, hR, zero_sub]

/-- An interior coefficient supported away from both selected endpoints
has integral of its coordinate derivative zero. -/
theorem interior_coefficient_ftc (f : C1Coefficient) (a b : ℝ)
    (ha : f.value a = 0) (hb : f.value b = 0) :
    (∫ t in a..b, f.derivative t) = 0 := by
  rw [(coefficient_ftc f a b).2, ha, hb, sub_self]

abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- Actual finite-dimensional compact coefficient, not a Gaussian or a
formal tensor label. Dimensions through8 are a specialization of this
same construction, including zero-dimensional coordinate factors. -/
structure CompactProductCoefficient (p q : ℕ) where
  value : Coordinates p × Coordinates q → ℂ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value

/-- Derives joint integrability from actual smoothness and compact support,
then produces both orders of the same canonical Euclidean product integral. -/
theorem compact_product_fubini {p q : ℕ} (f : CompactProductCoefficient p q) :
    Integrable f.value
      ((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q))) ∧
    (∫ z, f.value z
      ∂((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q)))) =
      (∫ x : Coordinates p, ∫ y : Coordinates q, f.value (x,y)) ∧
    (∫ x : Coordinates p, ∫ y : Coordinates q, f.value (x,y)) =
      (∫ y : Coordinates q, ∫ x : Coordinates p, f.value (x,y)) := by
  have hi : Integrable f.value
      ((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q))) :=
    f.smooth.continuous.integrable_of_hasCompactSupport f.compact
  refine ⟨hi, MeasureTheory.integral_prod f.value hi, ?_⟩
  exact MeasureTheory.integral_integral_swap hi

/-- Literal nonnegative-coordinate affine simplex, including dimension0.
This is the actual coefficient integration region, not an abstract simplex
with an unspecified measure. -/
def coordinateSimplex (d : ℕ) : Set (Coordinates d) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

theorem coordinateSimplex_isCompact (d : ℕ) : IsCompact (coordinateSimplex d) := by
  have hpos : IsClosed {x : Coordinates d | ∀ i, 0 ≤ x i} := by
    have h := isClosed_iInter (fun i : Fin d =>
      isClosed_le (continuous_const : Continuous (fun _ : Coordinates d => (0 : ℝ)))
        (continuous_apply i))
    simpa only [Set.setOf_forall] using h
  have hsum : Continuous (fun x : Coordinates d => ∑ i, x i) :=
    continuous_finset_sum Finset.univ (fun i _ => continuous_apply i)
  have hclosed : IsClosed (coordinateSimplex d) :=
    hpos.inter (isClosed_le hsum continuous_const)
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Coordinates d) 1)).of_isClosed_subset hclosed
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro i
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- Internally produces integrability on the actual coordinate simplex. -/
theorem smooth_coefficient_simplex_integrable (d : ℕ) (f : Coordinates d → ℂ)
    (hf : ContDiff ℝ ∞ f) : IntegrableOn f (coordinateSimplex d) volume :=
  ContinuousOn.integrableOn_compact (coordinateSimplex_isCompact d)
    hf.continuous.continuousOn

/-- Likewise for a literal finite coordinate box. -/
theorem smooth_coefficient_box_integrable (d : ℕ) (f : Coordinates d → ℂ)
    (hf : ContDiff ℝ ∞ f) (a b : Coordinates d) :
    IntegrableOn f (Set.Icc a b) volume :=
  ContinuousOn.integrableOn_compact isCompact_Icc hf.continuous.continuousOn

/-- Product-simplex coefficients are integrable with respect to the SAME
canonical coordinate product volume restricted to the actual product set. -/
theorem smooth_coefficient_product_simplex_integrable (p q : ℕ)
    (f : Coordinates p × Coordinates q → ℂ) (hf : ContDiff ℝ ∞ f) :
    IntegrableOn f (coordinateSimplex p ×ˢ coordinateSimplex q)
      ((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q))) :=
  ContinuousOn.integrableOn_compact
    ((coordinateSimplex_isCompact p).prod (coordinateSimplex_isCompact q))
    hf.continuous.continuousOn

section FiniteGrid
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι]

/-- A finite measurable tagged cell family. Disjointness and covering are
needed to PRODUCE the approximation bound, not for the exact sum integral. -/
structure TaggedCells where
  cell : ι → Set X
  measurable : ∀ i, MeasurableSet (cell i)
  tagValue : ι → ℂ

def TaggedCells.step (c : TaggedCells (X := X) (ι := ι)) (x : X) : ℂ :=
  ∑ i, (c.cell i).indicator (fun _ => c.tagValue i) x

def TaggedCells.sum (c : TaggedCells (X := X) (ι := ι)) : ℂ :=
  ∑ i, μ.real (c.cell i) • c.tagValue i

/-- Finite measure supplies integrability of every cell-constant term. -/
theorem TaggedCells.step_integrable (c : TaggedCells (X := X) (ι := ι)) :
    Integrable c.step μ := by
  classical
  apply MeasureTheory.integrable_finset_sum
  intro i hi
  exact (integrable_const (c.tagValue i)).indicator (c.measurable i)

/-- The finite coefficient cell sum is the actual Bochner step integral,
with cell measures, not assumed Euclidean side-length normalization. -/
theorem TaggedCells.integral_step (c : TaggedCells (X := X) (ι := ι)) :
    (∫ x, c.step x ∂μ) = c.sum μ := by
  classical
  unfold TaggedCells.step TaggedCells.sum
  rw [MeasureTheory.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact MeasureTheory.integral_indicator_const (c.tagValue i) (c.measurable i)
  · intro i hi
    exact (integrable_const (c.tagValue i)).indicator (c.measurable i)

/-- Quantitative Bochner/grid readback. The approximation bound is an
internal cell property to be derived from uniform continuity in the actual
chart instance, never an extra assumption on original SOURCE data. -/
theorem TaggedCells.integral_error (c : TaggedCells (X := X) (ι := ι))
    (f : X → ℂ) (hf : Integrable f μ) (ε : ℝ)
    (herr : ∀ᵐ x ∂μ, ‖f x - c.step x‖ ≤ ε) :
    ‖(∫ x, f x ∂μ) - c.sum μ‖ ≤ ε * μ.real Set.univ := by
  rw [← c.integral_step μ, ← integral_sub hf (c.step_integrable μ)]
  exact MeasureTheory.norm_integral_le_of_norm_le_const herr

/-- An actual quantitative grid sequence converges to the SAME Bochner
integral. This does not pretend to construct a grid on an arbitrary X. -/
theorem tagged_grid_norm_error_tendsTo_zero
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (c : ∀ n, TaggedCells (X := X) (ι := κ n)) (f : X → ℂ)
    (hf : Integrable f μ) (ε : ℕ → ℝ)
    (herr : ∀ n, ∀ᵐ x ∂μ, ‖f x - (c n).step x‖ ≤ ε n)
    (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ x, f x ∂μ) - (c n).sum μ‖) atTop (nhds 0) := by
  have hbound : ∀ n, ‖(∫ x, f x ∂μ) - (c n).sum μ‖ ≤ ε n * μ.real Set.univ :=
    fun n => (c n).integral_error μ f hf (ε n) (herr n)
  have hlim : Tendsto (fun n => ε n * μ.real Set.univ) atTop (nhds 0) := by
    simpa only [zero_mul] using hε.mul_const (μ.real Set.univ)
  exact squeeze_zero (fun n => norm_nonneg _) hbound hlim
end FiniteGrid


section ActualDisjointCells
variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- Disjointization of an actual finite ordered cover. No partition law is
assumed: earlier sets are removed explicitly. -/
def firstCell (K : Set X) (U : Fin N → Set X) (i : Fin N) : Set X :=
  (K ∩ U i) \ ⋃ j : {j : Fin N // j < i}, U j.val

theorem firstCell_measurable {K : Set X} {U : Fin N → Set X}
    (hK : MeasurableSet K) (hU : ∀ i, MeasurableSet (U i)) (i : Fin N) :
    MeasurableSet (firstCell K U i) := by
  exact (hK.inter (hU i)).diff (MeasurableSet.iUnion fun j => hU j.val)

theorem firstCell_membership (K : Set X) (U : Fin N → Set X)
    (i : Fin N) (x : X) :
    x ∈ firstCell K U i ↔ x ∈ K ∧ x ∈ U i ∧ ∀ j, j < i → x ∉ U j := by
  simp only [firstCell, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
    not_exists, Subtype.forall]
  tauto

theorem firstCell_unique {K : Set X} {U : Fin N → Set X}
    {x : X} {i j : Fin N} (hi : x ∈ firstCell K U i)
    (hj : x ∈ firstCell K U j) : i = j := by
  rw [firstCell_membership] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hj.2.2 i hij hi.2.1)
  · exact hij
  · exact False.elim (hi.2.2 j hij hj.2.1)

/-- The least cover member gives the unique actual cell containing x. -/
theorem firstCell_exists {K : Set X} {U : Fin N → Set X}
    (hcover : ∀ x ∈ K, ∃ i, x ∈ U i) {x : X} (hx : x ∈ K) :
    ∃ i, x ∈ firstCell K U i := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun i => x ∈ U i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨s.min' hs, (firstCell_membership _ _ _ _).mpr ⟨hx, ?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  · intro j hj hxj
    have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    exact (not_lt_of_ge (Finset.min'_le s j hjs)) hj

/-- Actual tagged partition constructor from the finite chart cover. -/
def disjointCoverCells (K : Set X) (U : Fin N → Set X)
    (hK : MeasurableSet K) (hU : ∀ i, MeasurableSet (U i))
    (tag : Fin N → X) (f : X → ℂ) : TaggedCells (X := X) (ι := Fin N) where
  cell := firstCell K U
  measurable := firstCell_measurable hK hU
  tagValue := fun i => f (tag i)

theorem disjointCoverCells_step_at {K : Set X} {U : Fin N → Set X}
    (hK : MeasurableSet K) (hU : ∀ i, MeasurableSet (U i))
    (tag : Fin N → X) (f : X → ℂ) {x : X} {i : Fin N}
    (hi : x ∈ firstCell K U i) :
    (disjointCoverCells K U hK hU tag f).step x = f (tag i) := by
  classical
  unfold TaggedCells.step
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    have hj : x ∉ firstCell K U j := fun hxj => hji (firstCell_unique hxj hi)
    exact Set.indicator_of_notMem hj _
  · simp

/-- Cover oscillation is transported to the constructed step approximation;
it is not stored as an assumed partition-error field. -/
theorem disjointCoverCells_error {K : Set X} {U : Fin N → Set X}
    (hK : MeasurableSet K) (hU : ∀ i, MeasurableSet (U i))
    (tag : Fin N → X) (f : X → ℂ)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ U i) (ε : ℝ)
    (hosc : ∀ i, ∀ x ∈ K ∩ U i, ‖f x - f (tag i)‖ ≤ ε)
    {x : X} (hx : x ∈ K) :
    ‖f x - (disjointCoverCells K U hK hU tag f).step x‖ ≤ ε := by
  obtain ⟨i, hi⟩ := firstCell_exists hcover hx
  rw [disjointCoverCells_step_at hK hU tag f hi]
  exact hosc i x ⟨hx, ((firstCell_membership _ _ _ _).mp hi).2.1⟩
end ActualDisjointCells

#print axioms coefficient_ftc
#print axioms compact_product_fubini
#print axioms coordinateSimplex_isCompact
#print axioms firstCell_exists
#print axioms disjointCoverCells_error


section CompactChartCover
variable {X : Type*} [MetricSpace X]

/-- Actual simultaneous small-diameter and coefficient-oscillation cover.
The finite subcover is constructed from compactness, not supplied by an
original SOURCE premise. Empty compact sets are allowed. -/
theorem compact_small_oscillation_cover (K : Set X) (hK : IsCompact K)
    (f : X → ℂ) (hf : Continuous f) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (N : ℕ) (tag : Fin N → X) (U : Fin N → Set X),
      (∀ i, tag i ∈ K) ∧ (∀ i, IsOpen (U i)) ∧
      (∀ x ∈ K, ∃ i, x ∈ U i) ∧
      (∀ i, ∀ x ∈ U i, dist x (tag i) < δ ∧ ‖f x - f (tag i)‖ < ε) := by
  classical
  let V : K → Set X := fun a => Metric.ball a.val δ ∩
    {x | dist (f x) (f a.val) < ε}
  have hVo : ∀ a, IsOpen (V a) := by
    intro a
    exact Metric.isOpen_ball.inter (isOpen_lt (hf.dist continuous_const) continuous_const)
  have hVK : K ⊆ ⋃ a, V a := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    exact ⟨by simpa using hδ, by simpa using hε⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hVK
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, (fun i => (e i).val.val),
    (fun i => V (e i).val), ?_, ?_, ?_, ?_⟩
  · intro i
    exact (e i).val.property
  · intro i
    exact hVo _
  · intro x hx
    have hxs := hs hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxs
    obtain ⟨has, hxa⟩ := Set.mem_iUnion.mp ha
    refine ⟨e.symm ⟨a, has⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hxa
  · intro i x hx
    exact ⟨hx.1, by simpa only [Set.mem_setOf_eq, dist_eq_norm] using hx.2⟩

/-- Full small-cell constructor on a concrete compact chart set: the
measurable disjoint cells and their error bounds are returned together. -/
theorem compact_chart_cells [MeasurableSpace X] [BorelSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℂ) (hf : Continuous f)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (N : ℕ) (tag : Fin N → X) (c : TaggedCells (X := X) (ι := Fin N)),
      (∀ i, tag i ∈ K) ∧ (∀ i, c.tagValue i = f (tag i)) ∧
      (∀ x ∈ K, ∃! i, x ∈ c.cell i) ∧
      (∀ i, ∀ x ∈ c.cell i, x ∈ K ∧ dist x (tag i) < δ) ∧
      (∀ x ∈ K, ‖f x - c.step x‖ ≤ ε) := by
  obtain ⟨N, tag, U, htag, hUo, hcover, hcontrol⟩ :=
    compact_small_oscillation_cover K hK f hf δ ε hδ hε
  let c := disjointCoverCells K U hK.measurableSet (fun i => (hUo i).measurableSet) tag f
  refine ⟨N, tag, c, htag, (fun _ => rfl), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := firstCell_exists hcover hx
    exact ⟨i, hi, fun j hj => firstCell_unique hj hi⟩
  · intro i x hx
    have hm := (firstCell_membership K U i x).mp hx
    exact ⟨hm.1, (hcontrol i x hm.2.1).1⟩
  · intro x hx
    apply disjointCoverCells_error hK.measurableSet
      (fun i => (hUo i).measurableSet) tag f hcover ε _ hx
    intro i y hy
    exact (hcontrol i y hy.2).2.le
end CompactChartCover

#print axioms compact_small_oscillation_cover
#print axioms compact_chart_cells


section ActualCompactIntegralConsumer
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- An actual sequence of chart partitions, with tags in the SAME K and
vanishing geometric radius, whose literal measure-weighted sums converge
to the SAME restricted Bochner integral. Neither a grid nor its error
bound is input data. -/
theorem compact_tagged_sums_converge (K : Set X) (hK : IsCompact K)
    (f : X → ℂ) (hf : Continuous f) :
    ∃ (N : ℕ → ℕ) (tag : ∀ n, Fin (N n) → X)
      (c : ∀ n, TaggedCells (X := X) (ι := Fin (N n))),
      (∀ n i, tag n i ∈ K) ∧
      (∀ n i, (c n).tagValue i = f (tag n i)) ∧
      (∀ n x, x ∈ K → ∃! i, x ∈ (c n).cell i) ∧
      (∀ n i x, x ∈ (c n).cell i →
        x ∈ K ∧ dist x (tag n i) < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => ‖(∫ x in K, f x ∂μ) - (c n).sum (μ.restrict K)‖)
        atTop (nhds 0) := by
  classical
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    positivity
  have hc := fun n : ℕ => compact_chart_cells K hK f hf
    (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) (hpos n) (hpos n)
  choose N tag c htag hval hcover hgeom herr using hc
  refine ⟨N, tag, c, htag, hval, hcover, hgeom, ?_⟩
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  have hint : Integrable f (μ.restrict K) :=
    ContinuousOn.integrableOn_compact hK hf.continuousOn
  apply tagged_grid_norm_error_tendsTo_zero (μ.restrict K) c f hint
    (fun n : ℕ => 1 / ((n : ℝ) + 1))
  · intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact herr n x hx
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Concrete coefficient-simplex consumer, for the selected canonical
coordinate volume, in particular for every required dimension ≤ 8. -/
theorem smooth_simplex_tagged_sums_converge (d : ℕ)
    (f : Coordinates d → ℂ) (hf : ContDiff ℝ ∞ f) :
    ∃ (N : ℕ → ℕ)
      (c : ∀ n, TaggedCells (X := Coordinates d) (ι := Fin (N n))),
      Tendsto (fun n => ‖(∫ x in coordinateSimplex d, f x ∂volume) -
        (c n).sum (volume.restrict (coordinateSimplex d))‖) atTop (nhds 0) := by
  obtain ⟨N, tag, c, _, _, _, _, hlim⟩ :=
    compact_tagged_sums_converge volume (coordinateSimplex d)
      (coordinateSimplex_isCompact d) f hf.continuous
  exact ⟨N, c, hlim⟩

/-- Concrete coefficient-box consumer with no extra integrability premise. -/
theorem smooth_box_tagged_sums_converge (d : ℕ) (a b : Coordinates d)
    (f : Coordinates d → ℂ) (hf : ContDiff ℝ ∞ f) :
    ∃ (N : ℕ → ℕ)
      (c : ∀ n, TaggedCells (X := Coordinates d) (ι := Fin (N n))),
      Tendsto (fun n => ‖(∫ x in Set.Icc a b, f x ∂volume) -
        (c n).sum (volume.restrict (Set.Icc a b))‖) atTop (nhds 0) := by
  obtain ⟨N, tag, c, _, _, _, _, hlim⟩ :=
    compact_tagged_sums_converge volume (Set.Icc a b) isCompact_Icc f hf.continuous
  exact ⟨N, c, hlim⟩
end ActualCompactIntegralConsumer

#print axioms compact_tagged_sums_converge
#print axioms smooth_simplex_tagged_sums_converge
#print axioms smooth_box_tagged_sums_converge


section AffineFaces
/-- Literal affine level set of a coordinate linear functional. -/
def linearLevel (d : ℕ) (l : Coordinates d →ₗ[ℝ] ℝ) (b : ℝ) :
    AffineSubspace ℝ (Coordinates d) where
  carrier := {x | l x = b}
  smul_vsub_vadd_mem' := by
    intro t x y z hx hy hz
    change l x = b at hx
    change l y = b at hy
    change l z = b at hz
    change l (t • (x - y) + z) = b
    simp only [map_add, map_smul, map_sub, hx, hy, hz, sub_self, smul_zero, zero_add]

theorem linearLevel_ne_top (d : ℕ) (l : Coordinates d →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (b : ℝ) : linearLevel d l b ≠ ⊤ := by
  intro htop
  have hall : ∀ x, l x = b := by
    intro x
    change x ∈ linearLevel d l b
    rw [htop]
    trivial
  have hb : b = 0 := by simpa using (hall 0).symm
  apply hl
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.zero_apply, hb] using hall x

/-- Actual affine hyperplanes are null for canonical coordinate volume. -/
theorem volume_linear_level_zero (d : ℕ) (l : Coordinates d →ₗ[ℝ] ℝ)
    (hl : l ≠ 0) (b : ℝ) : volume {x | l x = b} = 0 := by
  exact MeasureTheory.Measure.addHaar_affineSubspace volume (linearLevel d l b)
    (linearLevel_ne_top d l hl b)

def coordinateLinear (d : ℕ) (i : Fin d) : Coordinates d →ₗ[ℝ] ℝ where
  toFun := fun x => x i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem coordinateLinear_ne_zero (d : ℕ) (i : Fin d) : coordinateLinear d i ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h (fun _ => (1 : ℝ))
  norm_num [coordinateLinear] at he

def sumLinear (d : ℕ) : Coordinates d →ₗ[ℝ] ℝ where
  toFun := fun x => ∑ i, x i
  map_add' := by intros; exact Finset.sum_add_distrib
  map_smul' := by intros; simp only [Finset.mul_sum, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]

theorem sumLinear_ne_zero (d : ℕ) (hd : 0 < d) : sumLinear d ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h (fun _ => (1 : ℝ))
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  apply hn
  simpa [sumLinear] using he

/-- The actual finite union of simplex supporting faces. For d=0 the
simplex has no boundary; no false zero-dimensional Haar claim is made. -/
def simplexSupportingFaces (d : ℕ) : Set (Coordinates d) :=
  (⋃ i : Fin d, {x | x i = 0}) ∪ {x | (∑ i, x i) = 1}

theorem volume_simplex_supporting_faces_zero (d : ℕ) (hd : 0 < d) :
    volume (simplexSupportingFaces d) = 0 := by
  apply measure_union_null
  · apply measure_iUnion_null
    intro i
    exact volume_linear_level_zero d (coordinateLinear d i) (coordinateLinear_ne_zero d i) 0
  · exact volume_linear_level_zero d (sumLinear d) (sumLinear_ne_zero d hd) 1

/-- Every subset of the supporting faces, including each actual closed
simplex face and every intersection of distinct simplex interiors, is null. -/
theorem volume_simplex_face_subset_zero (d : ℕ) (hd : 0 < d)
    (F : Set (Coordinates d)) (hF : F ⊆ simplexSupportingFaces d) : volume F = 0 :=
  measure_mono_null hF (volume_simplex_supporting_faces_zero d hd)
end AffineFaces

#print axioms volume_linear_level_zero
#print axioms volume_simplex_supporting_faces_zero


section ShrinkingStrips
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- Literal closed strip in a fixed compact chart region. -/
def closedCoefficientStrip (K : Set X) (g : X → ℝ) (n : ℕ) : Set X :=
  K ∩ {x | ‖g x‖ ≤ 1 / ((n : ℝ) + 1)}

/-- Continuity from above applied to the ACTUAL strips, with intersection
and finite initial measure proved here. -/
theorem closedCoefficientStrip_measure_tendsTo_zero (K : Set X) (hK : IsCompact K)
    (g : X → ℝ) (hg : Continuous g) (hz : μ {x | g x = 0} = 0) :
    Tendsto (fun n => μ (closedCoefficientStrip K g n)) atTop (nhds 0) := by
  have hmeas : ∀ n, MeasurableSet (closedCoefficientStrip K g n) := by
    intro n
    exact hK.measurableSet.inter (isClosed_le hg.norm continuous_const).measurableSet
  have hanti : Antitone (closedCoefficientStrip K g) := by
    intro m n hmn x hx
    refine ⟨hx.1, ?_⟩
    change ‖g x‖ ≤ 1 / ((m : ℝ) + 1)
    have hxn : ‖g x‖ ≤ 1 / ((n : ℝ) + 1) := hx.2
    apply hxn.trans
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hm (by linarith)
  have hinter : (⋂ n, closedCoefficientStrip K g n) = K ∩ {x | g x = 0} := by
    ext x
    constructor
    · intro hx
      have hall := Set.mem_iInter.mp hx
      refine ⟨(hall 0).1, ?_⟩
      have hle : ‖g x‖ ≤ 0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n =>
          (show ‖g x‖ ≤ 1 / ((n : ℝ) + 1) from (hall n).2))
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    · intro hx
      apply Set.mem_iInter.mpr
      intro n
      refine ⟨hx.1, ?_⟩
      change ‖g x‖ ≤ 1 / ((n : ℝ) + 1)
      have hzero : g x = 0 := hx.2
      rw [hzero, norm_zero]
      positivity
  have hfinite : μ (closedCoefficientStrip K g 0) ≠ ⊤ :=
    ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt (hK.measure_lt_top (μ := μ)))
  have hinterzero : μ (⋂ n, closedCoefficientStrip K g n) = 0 := by
    rw [hinter]
    exact measure_mono_null Set.inter_subset_right hz
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, hfinite⟩
  simpa only [Function.comp_def, hinterzero] using hlim
end ShrinkingStrips

/-- Concrete affine-face strip consumer in the canonical coordinate
volume. Nonzero l is checked for coordinate/sum functionals above. -/
theorem affine_face_strips_tendTo_zero (d : ℕ) (K : Set (Coordinates d))
    (hK : IsCompact K) (l : Coordinates d →ₗ[ℝ] ℝ) (hl : l ≠ 0)
    (b : ℝ) :
    Tendsto (fun n => volume (closedCoefficientStrip K (fun x => l x - b) n))
      atTop (nhds 0) := by
  apply closedCoefficientStrip_measure_tendsTo_zero volume K hK
    (fun x => l x - b) (l.continuous_of_finiteDimensional.sub continuous_const)
  simpa only [sub_eq_zero] using volume_linear_level_zero d l hl b

#print axioms closedCoefficientStrip_measure_tendsTo_zero
#print axioms affine_face_strips_tendTo_zero


section AffineSubdivisionAdditivity
/-- Finite geometric subdivision data: only actual sets, compactness,
cover equality and proper affine supporting-face inclusions. No measure,
integral, a.e.-disjointness or desired additivity is assumed. -/
structure FiniteAffineSubdivision (d N : ℕ) (K : Set (Coordinates d)) where
  piece : Fin N → Set (Coordinates d)
  compact : ∀ i, IsCompact (piece i)
  cover : (⋃ i, piece i) = K
  overlap : ∀ i j, i ≠ j → ∃ (l : Coordinates d →ₗ[ℝ] ℝ) (b : ℝ),
    l ≠ 0 ∧ piece i ∩ piece j ⊆ {x | l x = b}

/-- Actual finite simplex/polyhedral subdivision additivity for the SAME
canonical coefficient integral. Every analytic premise is derived. -/
theorem finite_affine_subdivision_integral (d N : ℕ) (K : Set (Coordinates d))
    (hK : IsCompact K) (S : FiniteAffineSubdivision d N K)
    (f : Coordinates d → ℂ) (hf : Continuous f) :
    (∫ x in K, f x ∂volume) = ∑ i, ∫ x in S.piece i, f x ∂volume := by
  have hdis : Pairwise (fun i j => AEDisjoint volume (S.piece i) (S.piece j)) := by
    intro i j hij
    obtain ⟨l, b, hl, hsub⟩ := S.overlap i j hij
    exact measure_mono_null hsub (volume_linear_level_zero d l hl b)
  have hint : IntegrableOn f (⋃ i, S.piece i) volume := by
    rw [S.cover]
    exact ContinuousOn.integrableOn_compact hK hf.continuousOn
  have hsum := MeasureTheory.integral_iUnion_ae
    (fun i => (S.compact i).measurableSet.nullMeasurableSet) hdis hint
  simpa only [S.cover, tsum_fintype] using hsum

/-- The two pieces of an actual affine cut of K; their overlap is exactly
a subset of the already-proved null hyperplane. -/
theorem compact_affine_cut_integral (d : ℕ) (K : Set (Coordinates d))
    (hK : IsCompact K) (l : Coordinates d →ₗ[ℝ] ℝ) (hl : l ≠ 0)
    (b : ℝ) (f : Coordinates d → ℂ) (hf : Continuous f) :
    (∫ x in K, f x ∂volume) =
      (∫ x in K ∩ {x | l x ≤ b}, f x ∂volume) +
      (∫ x in K ∩ {x | b ≤ l x}, f x ∂volume) := by
  have hc := l.continuous_of_finiteDimensional
  have hleft : IsCompact (K ∩ {x | l x ≤ b}) :=
    hK.inter_right (isClosed_le hc continuous_const)
  have hright : IsCompact (K ∩ {x | b ≤ l x}) :=
    hK.inter_right (isClosed_le continuous_const hc)
  have hcover : (K ∩ {x | l x ≤ b}) ∪ (K ∩ {x | b ≤ l x}) = K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      rcases le_total (l x) b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdis : AEDisjoint volume (K ∩ {x | l x ≤ b}) (K ∩ {x | b ≤ l x}) := by
    apply measure_mono_null _ (volume_linear_level_zero d l hl b)
    intro x hx
    change l x = b
    exact le_antisymm hx.1.2 hx.2.2
  have heq := MeasureTheory.setIntegral_union₀ hdis hright.measurableSet.nullMeasurableSet
    (ContinuousOn.integrableOn_compact hleft hf.continuousOn)
    (ContinuousOn.integrableOn_compact hright hf.continuousOn)
  simpa only [hcover] using heq

/-- Actual coordinate cut of the standard simplex, not a hypothetical
subdivision carrier. -/
theorem smooth_simplex_coordinate_cut (d : ℕ) (i : Fin d) (b : ℝ)
    (f : Coordinates d → ℂ) (hf : ContDiff ℝ ∞ f) :
    (∫ x in coordinateSimplex d, f x ∂volume) =
      (∫ x in coordinateSimplex d ∩ {x | x i ≤ b}, f x ∂volume) +
      (∫ x in coordinateSimplex d ∩ {x | b ≤ x i}, f x ∂volume) :=
  compact_affine_cut_integral d (coordinateSimplex d) (coordinateSimplex_isCompact d)
    (coordinateLinear d i) (coordinateLinear_ne_zero d i) b f hf.continuous
end AffineSubdivisionAdditivity

#print axioms finite_affine_subdivision_integral
#print axioms compact_affine_cut_integral
#print axioms smooth_simplex_coordinate_cut


/-- Restricted Fubini on literal compact coordinate sets. Integrability
is generated from compactness/continuity, not an additional hypothesis. -/
theorem compact_coordinate_set_fubini (p q : ℕ)
    (K : Set (Coordinates p)) (L : Set (Coordinates q))
    (hK : IsCompact K) (hL : IsCompact L)
    (f : Coordinates p × Coordinates q → ℂ) (hf : Continuous f) :
    (∫ z in K ×ˢ L, f z
      ∂((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q)))) =
    ∫ x in K, ∫ y in L, f (x,y) := by
  apply MeasureTheory.setIntegral_prod
  exact ContinuousOn.integrableOn_compact (hK.prod hL) hf.continuousOn

theorem smooth_simplex_restricted_fubini (p q : ℕ)
    (f : Coordinates p × Coordinates q → ℂ) (hf : ContDiff ℝ ∞ f) :
    (∫ z in coordinateSimplex p ×ˢ coordinateSimplex q, f z
      ∂((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q)))) =
    ∫ x in coordinateSimplex p, ∫ y in coordinateSimplex q, f (x,y) :=
  compact_coordinate_set_fubini p q _ _ (coordinateSimplex_isCompact p)
    (coordinateSimplex_isCompact q) f hf.continuous

theorem smooth_box_restricted_fubini (p q : ℕ)
    (a b : Coordinates p) (c d : Coordinates q)
    (f : Coordinates p × Coordinates q → ℂ) (hf : ContDiff ℝ ∞ f) :
    (∫ z in Set.Icc a b ×ˢ Set.Icc c d, f z
      ∂((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q)))) =
    ∫ x in Set.Icc a b, ∫ y in Set.Icc c d, f (x,y) :=
  compact_coordinate_set_fubini p q _ _ isCompact_Icc isCompact_Icc f hf.continuous

theorem coordinate_compact_tagged_sum_limit (d : ℕ) (K : Set (Coordinates d))
    (hK : IsCompact K) (f : Coordinates d → ℂ) (hf : Continuous f) :
    ∃ (N : ℕ → ℕ) (c : ∀ n, TaggedCells (X := Coordinates d) (ι := Fin (N n))),
      Tendsto (fun n => ‖(∫ x in K, f x ∂volume) -
        (c n).sum (volume.restrict K)‖) atTop (nhds 0) := by
  obtain ⟨N, tag, c, _, _, _, _, hlim⟩ := compact_tagged_sums_converge volume K hK f hf
  exact ⟨N, c, hlim⟩


/-- An arbitrary actual finite chart partition. Its geometry and tags do
not depend on the integrand. No approximation/integral law is a field. -/
structure ChartPartition {X : Type*} [MeasurableSpace X] (K : Set X)
    (ι : Type*) [Fintype ι] where
  cell : ι → Set X
  measurable : ∀ i, MeasurableSet (cell i)
  tag : ι → X
  tag_mem : ∀ i, tag i ∈ K
  cell_subset : ∀ i, cell i ⊆ K
  unique_cover : ∀ x ∈ K, ∃! i, x ∈ cell i

def ChartPartition.coefficients {X : Type*} [MeasurableSpace X] {K : Set X}
    {ι : Type*} [Fintype ι] (P : ChartPartition K ι) (f : X → ℂ) :
    TaggedCells (X := X) (ι := ι) where
  cell := P.cell
  measurable := P.measurable
  tagValue := fun i => f (P.tag i)

theorem ChartPartition.step_at {X : Type*} [MeasurableSpace X] {K : Set X}
    {ι : Type*} [Fintype ι] (P : ChartPartition K ι) (f : X → ℂ)
    {x : X} {i : ι} (hi : x ∈ P.cell i) :
    (P.coefficients f).step x = f (P.tag i) := by
  classical
  obtain ⟨k, hk, huniq⟩ := P.unique_cover x (P.cell_subset i hi)
  have hik : i = k := huniq i hi
  unfold TaggedCells.step
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji ((huniq j hj).trans hik.symm)) _
  · simp

/-- UNIVERSAL tagged-Riemann comparison: every actual finite partition
sequence with mesh tending to zero has the SAME Bochner limit. Tags may
be arbitrary in K, provided the stated geometric mesh controls each cell.
Thus the chart integral does not depend on our special constructed grids. -/
theorem arbitrary_chart_partitions_converge
    (d : ℕ) (K : Set (Coordinates d)) (hK : IsCompact K)
    (f : Coordinates d → ℂ) (hf : Continuous f)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (P : ∀ n, ChartPartition K (ι n)) (mesh : ℕ → ℝ)
    (hmesh : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (hlim : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ x in K, f x ∂volume) -
      ((P n).coefficients f).sum (volume.restrict K)‖) atTop (nhds 0) := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hint : Integrable f (volume.restrict K) :=
    ContinuousOn.integrableOn_compact hK hf.continuousOn
  have huc := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M : ℝ := (volume.restrict K).real Set.univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hden : 0 < M + 1 := by linarith
  have he : 0 < ε / (M + 1) := div_pos hε hden
  obtain ⟨δ, hδ, hcontrol⟩ := huc (ε / (M + 1)) he
  have hm : ∀ᶠ n in atTop, mesh n < δ := hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hm
  refine ⟨N, ?_⟩
  intro n hn
  have herr : ∀ᵐ x ∂volume.restrict K,
      ‖f x - ((P n).coefficients f).step x‖ ≤ ε / (M + 1) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    obtain ⟨i, hi, _⟩ := (P n).unique_cover x hx
    rw [(P n).step_at f hi]
    have hc := hcontrol x hx ((P n).tag i) ((P n).tag_mem i)
      ((hmesh n i x hi).trans (hN n hn).le)
    simpa only [dist_eq_norm] using hc
  have hb := ((P n).coefficients f).integral_error (volume.restrict K)
    f hint (ε / (M + 1)) herr
  have hstrict : (ε / (M + 1)) * M < ε := by
    have hid : ε / (M + 1) * (M + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
    nlinarith
  have hout := hb.trans_lt hstrict
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hout

#print axioms arbitrary_chart_partitions_converge

end KnotHolonomy.ContractRevision20261117.SourceForward0306.IF01

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open IF01

/-- C0306-311's coefficient-foundation return contract. The fields are
produced by the concrete constructions above. Dimensions are arbitrary,
hence include every fixed-census dimension ≤8. The grid field means the
literal finite volume-weighted chart sums, not an unrelated integral API.
No geometric SOURCE input, DR/PD, or original operator is changed. -/
structure IF01Data where
  ftc : ∀ (f : C1Coefficient) (a b : ℝ),
    IntervalIntegrable f.derivative volume a b ∧
    (∫ t in a..b, f.derivative t) = f.value b - f.value a
  fubini : ∀ (p q : ℕ) (K : Set (Coordinates p)) (L : Set (Coordinates q)),
    IsCompact K → IsCompact L → ∀ (f : Coordinates p × Coordinates q → ℂ),
    Continuous f →
    (∫ z in K ×ˢ L, f z
      ∂((volume : Measure (Coordinates p)).prod (volume : Measure (Coordinates q)))) =
    ∫ x in K, ∫ y in L, f (x,y)
  subdivision : ∀ (d N : ℕ) (K : Set (Coordinates d)), IsCompact K →
    ∀ (S : FiniteAffineSubdivision d N K) (f : Coordinates d → ℂ), Continuous f →
    (∫ x in K, f x ∂volume) = ∑ i, ∫ x in S.piece i, f x ∂volume
  chartSumLimit : ∀ (d : ℕ) (K : Set (Coordinates d)), IsCompact K →
    ∀ (f : Coordinates d → ℂ), Continuous f →
    ∃ (N : ℕ → ℕ) (c : ∀ n, TaggedCells (X := Coordinates d) (ι := Fin (N n))),
      Tendsto (fun n => ‖(∫ x in K, f x ∂volume) -
        (c n).sum (volume.restrict K)‖) atTop (nhds 0)
  arbitraryPartitionLimit : ∀ (d : ℕ) (K : Set (Coordinates d)), IsCompact K →
    ∀ (f : Coordinates d → ℂ), Continuous f →
    ∀ (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
      (P : ∀ n, ChartPartition K (ι n)) (mesh : ℕ → ℝ),
    (∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n) →
    Tendsto mesh atTop (nhds 0) →
    Tendsto (fun n => ‖(∫ x in K, f x ∂volume) -
      ((P n).coefficients f).sum (volume.restrict K)‖) atTop (nhds 0)
  faceNull : ∀ (d : ℕ) (l : Coordinates d →ₗ[ℝ] ℝ), l ≠ 0 →
    ∀ b : ℝ, volume {x | l x = b} = 0
  faceStripLimit : ∀ (d : ℕ) (K : Set (Coordinates d)), IsCompact K →
    ∀ (l : Coordinates d →ₗ[ℝ] ℝ), l ≠ 0 → ∀ b : ℝ,
    Tendsto (fun n => volume (closedCoefficientStrip K (fun x => l x - b) n))
      atTop (nhds 0)

/-- No proof field is passed in: all IF01 outputs are constructed here. -/
def actualIF01Data : IF01Data where
  ftc := coefficient_ftc
  fubini := compact_coordinate_set_fubini
  subdivision := finite_affine_subdivision_integral
  chartSumLimit := coordinate_compact_tagged_sum_limit
  arbitraryPartitionLimit := fun d K hK f hf ι _ P mesh hm ht =>
    arbitrary_chart_partitions_converge d K hK f hf P mesh hm ht
  faceNull := volume_linear_level_zero
  faceStripLimit := affine_face_strips_tendTo_zero

/-- Actual returned-data consumption on the literal 4-dimensional product
of two standard coordinate 2-simplices. -/
theorem actualIF01Data_simplex4_consumer
    (f : Coordinates 2 × Coordinates 2 → ℂ) (hf : ContDiff ℝ ∞ f) :
    (∫ z in coordinateSimplex 2 ×ˢ coordinateSimplex 2, f z
      ∂((volume : Measure (Coordinates 2)).prod (volume : Measure (Coordinates 2)))) =
    ∫ x in coordinateSimplex 2, ∫ y in coordinateSimplex 2, f (x,y) :=
  actualIF01Data.{0}.fubini 2 2 _ _ (coordinateSimplex_isCompact 2)
    (coordinateSimplex_isCompact 2) f hf.continuous

/-- Returned-data universal Riemann consumer on the actual 4-simplex. -/
theorem actualIF01Data_simplexRiemann_consumer
    (f : Coordinates 4 → ℂ) (hf : ContDiff ℝ ∞ f)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (P : ∀ n, ChartPartition (coordinateSimplex 4) (ι n)) (mesh : ℕ → ℝ)
    (hm : ∀ n i x, x ∈ (P n).cell i → dist x ((P n).tag i) ≤ mesh n)
    (ht : Tendsto mesh atTop (nhds 0)) :
    Tendsto (fun n => ‖(∫ x in coordinateSimplex 4, f x ∂volume) -
      ((P n).coefficients f).sum (volume.restrict (coordinateSimplex 4))‖)
      atTop (nhds 0) :=
  actualIF01Data.arbitraryPartitionLimit 4 (coordinateSimplex 4)
    (coordinateSimplex_isCompact 4) f hf.continuous ι P mesh hm ht

#print axioms actualIF01Data_simplexRiemann_consumer
#print axioms IF01.smooth_simplex_restricted_fubini
#print axioms IF01.smooth_box_restricted_fubini
#print axioms actualIF01Data
#print axioms actualIF01Data_simplex4_consumer
end KnotHolonomy.ContractRevision20261117.SourceForward0306

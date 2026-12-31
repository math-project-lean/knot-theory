import KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeTestsDetermineOneContinuousNormalRadius

open private coordinateTests from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Strict comparison at positive levels determines a nonnegative real.
In particular a zero reading does not require a test set at level zero. -/
private theorem positiveLevelsDetermine {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ a : ℝ, 0 < a → (r < a ↔ t < a)) : r = t := by
  apply le_antisymm
  · by_contra! htr
    exact (lt_irrefl r) ((h r (lt_of_le_of_lt ht htr)).mpr htr)
  · by_contra! hrt
    exact (lt_irrefl t) ((h t (lt_of_le_of_lt hr hrt)).mp hrt)

private theorem coordinateReading (C : AdaptedNormalChart G)
    (y : Completion.Ambient d) (hy : y ∈ C.chart.target) :
    0 ≤ normalRadius (C.chart.symm y) ∧
    (normalRadius (C.chart.symm y) = 0 ↔ y ∈ range (Completion.surfaceMap d)) := by
  have haxis := C.surface_iff (C.chart.symm y) (C.chart.map_target hy)
  rw [C.chart.right_inv hy] at haxis
  obtain ⟨hz, he⟩ := coordinateTests (C.chart.symm y)
  rw [← he]
  exact ⟨norm_nonneg _, norm_eq_zero.trans (hz.trans haxis.symm)⟩

private theorem inverseLevels (C : AdaptedNormalChart G)
    (O : ℝ → Set (Completion.Ambient d))
    (htest : ∀ w ∈ C.chart.source, ∀ a : ℝ, 0 < a →
      (C.chart w ∈ O a ↔ normalRadius w < a))
    (y : Completion.Ambient d) (hy : y ∈ C.chart.target) :
    ∀ a : ℝ, 0 < a → (y ∈ O a ↔ normalRadius (C.chart.symm y) < a) := by
  intro a ha
  have h := htest (C.chart.symm y) (C.chart.map_target hy) a ha
  rw [C.chart.right_inv hy] at h
  exact h

/-- Choose only a real value. The result does not remember any preferred
index, even when two inverse charts have different base coordinates. -/
private theorem chooseByTests
    (D' : Completion.Surface d → AdaptedNormalChart G)
    (O : ℝ → Set (Completion.Ambient d))
    (htest : ∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) :
    ∃ R₀ : Completion.Ambient d → ℝ, ∀ t, ∀ y ∈ (D' t).chart.target,
      R₀ y = normalRadius ((D' t).chart.symm y) := by
  classical
  have hex (y : Completion.Ambient d) :
      ∃ r : ℝ, ∀ t, y ∈ (D' t).chart.target →
        r = normalRadius ((D' t).chart.symm y) := by
    by_cases hy : ∃ t, y ∈ (D' t).chart.target
    · obtain ⟨t, ht⟩ := hy
      refine ⟨normalRadius ((D' t).chart.symm y), ?_⟩
      intro u hu
      apply positiveLevelsDetermine (coordinateReading (D' t) y ht).1
        (coordinateReading (D' u) y hu).1
      intro a ha
      exact (inverseLevels (D' t) O (htest t) y ht a ha).symm.trans
        (inverseLevels (D' u) O (htest u) y hu a ha)
    · exact ⟨0, fun t ht => (hy ⟨t, ht⟩).elim⟩
  choose r hr using hex
  exact ⟨r, fun t y hy => hr y t hy⟩

/-- On an open target the chosen value is a norm, including on the axis.
Differentiability of the norm is used only outside the surface. -/
private theorem targetRegularity (C : AdaptedNormalChart G)
    (R₀ : Completion.Ambient d → ℝ)
    (hread : ∀ y ∈ C.chart.target, R₀ y = normalRadius (C.chart.symm y))
    (y : Completion.Ambient d) (hy : y ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContinuousAt R₀ y ∧
      (y ∉ range (Completion.surfaceMap d) → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let F := normalProjection ∘ C.chart.symm
  have he : R₀ =ᶠ[𝓝 y] (norm : Model 2 → ℝ) ∘ F := by
    filter_upwards [C.chart.open_target.mem_nhds hy] with z hz
    exact (hread z hz).trans (coordinateTests (C.chart.symm z)).2.symm
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ F y :=
    normalProjection.contDiff.contMDiff.contMDiffAt.comp y hi
  constructor
  · exact (continuous_norm.continuousAt.comp hf.continuousAt).congr he.symm
  · intro hn
    have hne : F y ≠ 0 := by
      intro hzero
      apply hn
      apply (coordinateReading C y hy).2.mp
      rw [← (coordinateTests (C.chart.symm y)).2]
      exact norm_eq_zero.mpr hzero
    exact ((contDiffAt_norm ℝ hne).contMDiffAt.comp y hf).congr_of_eventuallyEq he

private theorem puncturedReading (C : AdaptedNormalChart G)
    (R₀ : Completion.Ambient d → ℝ)
    (hread : ∀ y ∈ C.chart.target, R₀ y = normalRadius (C.chart.symm y))
    (q : ASDGeometry.Complement G) (hq : q.val ∈ C.chart.target) :
    let R := fun p : ASDGeometry.Complement G => R₀ p.val
    R q = actualAdaptedRadius C q ∧
    R =ᶠ[𝓝 q] actualAdaptedRadius C ∧
    0 < R q ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q := by
  let R := fun p : ASDGeometry.Complement G => R₀ p.val
  have hq' : q ∈ actualAdaptedRegularChart C := hq
  have he : R =ᶠ[𝓝 q] actualAdaptedRadius C := by
    filter_upwards [(actual_adapted_regular_chart_open C).mem_nhds hq'] with p hp
    exact (hread p.val hp).trans (coordinateTests (C.chart.symm p.val)).2.symm
  refine ⟨he.eq_of_nhds, he, ?_, ?_⟩
  · exact (actual_adapted_radius_positive_at C hq').trans_eq he.eq_of_nhds.symm
  · exact (actual_adapted_radius_smooth_at C hq').congr_of_eventuallyEq he

private theorem axisLimit (G : Completion.Geometry d)
    (R₀ : Completion.Ambient d → ℝ)
    (y : Completion.Ambient d) (hc : ContinuousAt R₀ y) (hz : R₀ y = 0) :
    let ι := fun q : ASDGeometry.Complement G => q.val
    Tendsto (R₀ ∘ ι) (comap ι (𝓝 y)) (𝓝 0) := by
  have ht : Tendsto R₀ (𝓝 y) (𝓝 0) := by
    rw [← hz]
    exact hc
  exact ht.comp tendsto_comap

/-- Squaring removes the singularity even on the surface. This supplies a
smooth defining function for all positive sublevels on the entire tube. -/
private theorem squareOnTarget (C : AdaptedNormalChart G)
    (R₀ : Completion.Ambient d → ℝ)
    (hread : ∀ y ∈ C.chart.target, R₀ y = normalRadius (C.chart.symm y))
    (y : Completion.Ambient d) (hy : y ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => R₀ z ^ 2) y := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let c : Fin 4 → Model 4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let f : Model 4 → ℝ := fun w => (c 2 w)^2 + (c 3 w)^2
  have hf : ContDiff ℝ ∞ f :=
    ((c 2).contDiff.pow 2).add ((c 3).contDiff.pow 2)
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy)
  refine (hf.contMDiff.contMDiffAt.comp y hi).congr_of_eventuallyEq ?_
  filter_upwards [C.chart.open_target.mem_nhds hy] with z hz
  change R₀ z ^ 2 = (C.chart.symm z 2)^2 + (C.chart.symm z 3)^2
  rw [hread z hz, normalRadius, Real.sq_sqrt (by positivity)]

/-- The test sets need not be controlled outside the union. Their intersections
with the union are the increasing open neighborhoods that we can actually use. -/
private theorem relativeTubes
    (Ω : Set (Completion.Ambient d)) (ho : IsOpen Ω)
    (hsurf : range (Completion.surfaceMap d) ⊆ Ω)
    (O : ℝ → Set (Completion.Ambient d)) (R₀ : Completion.Ambient d → ℝ)
    (hc : ∀ y ∈ Ω, ContinuousAt R₀ y)
    (hpos : ∀ y ∈ Ω, 0 ≤ R₀ y)
    (hz : ∀ y ∈ Ω, R₀ y = 0 ↔ y ∈ range (Completion.surfaceMap d))
    (hl : ∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) :
    (∀ a : ℝ, 0 < a → IsOpen (Ω ∩ O a) ∧
      range (Completion.surfaceMap d) ⊆ Ω ∩ O a ∧
      ∀ b : ℝ, a ≤ b → Ω ∩ O a ⊆ Ω ∩ O b) ∧
    (∀ y ∈ Ω, y ∈ range (Completion.surfaceMap d) ↔
      ∀ a : ℝ, 0 < a → y ∈ O a) := by
  constructor
  · intro a ha
    refine ⟨isOpen_iff_mem_nhds.mpr ?_, ?_, ?_⟩
    · intro y hy
      have hlt := (hl y hy.1 a ha).mp hy.2
      have hnear : ∀ᶠ z in 𝓝 y, R₀ z < a :=
        (hc y hy.1).preimage_mem_nhds (Iio_mem_nhds hlt)
      filter_upwards [ho.mem_nhds hy.1, hnear] with z hz hza
      exact ⟨hz, (hl z hz a ha).mpr hza⟩
    · intro y hy
      exact ⟨hsurf hy, (hl y (hsurf hy) a ha).mpr
        (lt_of_eq_of_lt ((hz y (hsurf hy)).mpr hy) ha)⟩
    · intro b hab y hy
      exact ⟨hy.1, (hl y hy.1 b (ha.trans_le hab)).mpr
        (((hl y hy.1 a ha).mp hy.2).trans_le hab)⟩
  · intro y hy
    rw [← hz y hy]
    constructor
    · intro he a ha
      exact (hl y hy a ha).mpr (lt_of_eq_of_lt he ha)
    · intro hall
      have hn : 0 ≤ R₀ y := hpos y hy
      apply le_antisymm _ hn
      by_contra! hlt
      exact (lt_irrefl _) ((hl y hy _ hlt).mp (hall _ hlt))

/-- A single ambient extension and its restriction to the actual complement,
with the chart identity and the axis limit for the same chosen function. -/
theorem positiveTubeTestsDetermineOneContinuousNormalRadius :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient d
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap d)
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    (∀ t (q : P), ι q ∈ (D' t).chart.target →
      R q = actualAdaptedRadius (D' t) q ∧
      R =ᶠ[𝓝 q] actualAdaptedRadius (D' t)) ∧
    (∀ t (x : Model 4) (hx : x ∈ (D' t).chart.source)
        (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      let q := normalChartPoint G (D' t) x hx hn
      ι q ∈ Ω ∧ R q = normalRadius x ∧ 0 < normalRadius x) ∧
    (∀ a : ℝ, 0 < a → O a ⊆ Ω → O a = {y ∈ Ω | R₀ y < a}) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => R₀ z ^ 2) Ω ∧
    ((∀ a : ℝ, 0 < a → IsOpen (Ω ∩ O a) ∧ sigmaSet ⊆ Ω ∩ O a ∧
      ∀ b : ℝ, a ≤ b → Ω ∩ O a ⊆ Ω ∩ O b) ∧
      (∀ y ∈ Ω, y ∈ sigmaSet ↔ ∀ a : ℝ, 0 < a → y ∈ O a)) ∧
    ∀ F : M → ℝ, (∀ y ∈ Ω, 0 ≤ F y) →
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ F y < a)) → EqOn F R₀ Ω := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro M P ι sigmaSet D' W s O Ω hsurf hsrc htest
  have ho : IsOpen Ω := isOpen_iUnion fun t => (D' t).chart.open_target
  obtain ⟨R₀, hread⟩ := chooseByTests D' O htest
  let R := R₀ ∘ ι
  have hlocal (y : M) (hy : y ∈ Ω) :
      ContinuousAt R₀ y ∧ (y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    exact targetRegularity (D' t) R₀ (hread t) y ht
  have hbound (y : M) (hy : y ∈ Ω) :
      0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet) := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    have hx := (D' t).chart.map_target ht
    rw [hsrc t] at hx
    rw [hread t y ht]
    obtain ⟨hn, hz⟩ := coordinateReading (D' t) y ht
    exact ⟨hn, hx.2, hz⟩
  have hlevels (y : M) (hy : y ∈ Ω) (a : ℝ) (ha : 0 < a) :
      y ∈ O a ↔ R₀ y < a := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    rw [hread t y ht]
    exact inverseLevels (D' t) O (htest t) y ht a ha
  have hdirect (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D' t).chart.source) :
      R₀ ((D' t).chart x) = normalRadius x := by
    rw [hread t _ ((D' t).chart.map_source hx), (D' t).chart.left_inv hx]
  have hreg (q : P) (hq : ι q ∈ Ω) :
      0 < R q ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R q := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hq
    exact (puncturedReading (D' t) R₀ (hread t) q ht).2.2
  have hcont : ContinuousOn R₀ Ω :=
    fun y hy => (hlocal y hy).1.continuousWithinAt
  have hdiff : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) :=
    fun q hq => (hreg q hq).2.contMDiffWithinAt
  have hlim (y : M) (hy : y ∈ sigmaSet) :
      Tendsto R (comap ι (𝓝 y)) (𝓝 0) := by
    have hm := hsurf hy
    have hzero : R₀ y = 0 := (hbound y hm).2.2.mpr hy
    exact axisLimit G R₀ y (hlocal y hm).1 hzero
  refine ⟨ho, R₀, hcont, hbound, hread, hlevels, hdirect,
    fun y hy => (hlocal y hy).2, hdiff, fun q hq => (hreg q hq).1,
    hlim, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t q hq
    have h := puncturedReading (D' t) R₀ (hread t) q hq
    exact ⟨h.1, h.2.1⟩
  · intro t x hx hn
    let q := normalChartPoint G (D' t) x hx hn
    have hq : ι q ∈ Ω := mem_iUnion.mpr ⟨t, (D' t).chart.map_source hx⟩
    have hval : R q = normalRadius x := hdirect t x hx
    have hpositive : 0 < normalRadius x := (hreg q hq).1.trans_eq hval
    exact ⟨hq, hval, hpositive⟩
  · intro a ha hsub
    ext y
    constructor
    · intro hy
      have hm : y ∈ Ω := hsub hy
      exact ⟨hm, (hlevels y hm a ha).mp hy⟩
    · intro hy
      have hm : y ∈ Ω := hy.1
      exact (hlevels y hm a ha).mpr hy.2
  · intro y hy
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    exact (squareOnTarget (D' t) R₀ (hread t) y ht).contMDiffWithinAt
  · exact relativeTubes Ω ho hsurf O R₀ (fun y hy => (hlocal y hy).1)
      (fun y hy => (hbound y hy).1) (fun y hy => (hbound y hy).2.2) hlevels
  · intro F hnonneg hF y hy
    apply positiveLevelsDetermine (hnonneg y hy) (hbound y hy).1
    intro a ha
    exact (hF y hy a ha).symm.trans (hlevels y hy a ha)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  let M := Completion.Ambient d
  let P := ASDGeometry.Complement G
  let ι := fun q : P => q.val
  let sigmaSet := range (Completion.surfaceMap d)
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ) (O : ℝ → Set M),
  let Ω := ⋃ t, (D' t).chart.target
  sigmaSet ⊆ Ω →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a)) →
  IsOpen Ω ∧
  ∃ R₀ : M → ℝ,
    let R := R₀ ∘ ι
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ t, ∀ x ∈ (D' t).chart.source, R₀ ((D' t).chart x) = normalRadius x) ∧
    (∀ y ∈ Ω, y ∉ sigmaSet → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ R₀ y) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ R (ι ⁻¹' Ω) ∧
    (∀ q, ι q ∈ Ω → 0 < R q) ∧
    (∀ x ∈ sigmaSet, Tendsto R (comap ι (𝓝 x)) (𝓝 0)) ∧
    (∀ t (q : P), ι q ∈ (D' t).chart.target →
      R q = actualAdaptedRadius (D' t) q ∧
      R =ᶠ[𝓝 q] actualAdaptedRadius (D' t)) ∧
    (∀ t (x : Model 4) (hx : x ∈ (D' t).chart.source)
        (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
      let q := normalChartPoint G (D' t) x hx hn
      ι q ∈ Ω ∧ R q = normalRadius x ∧ 0 < normalRadius x) ∧
    (∀ a : ℝ, 0 < a → O a ⊆ Ω → O a = {y ∈ Ω | R₀ y < a}) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => R₀ z ^ 2) Ω ∧
    ((∀ a : ℝ, 0 < a → IsOpen (Ω ∩ O a) ∧ sigmaSet ⊆ Ω ∩ O a ∧
      ∀ b : ℝ, a ≤ b → Ω ∩ O a ⊆ Ω ∩ O b) ∧
      (∀ y ∈ Ω, y ∈ sigmaSet ↔ ∀ a : ℝ, 0 < a → y ∈ O a)) ∧
    ∀ F : M → ℝ, (∀ y ∈ Ω, 0 ≤ F y) →
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ F y < a)) → EqOn F R₀ Ω := positiveTubeTestsDetermineOneContinuousNormalRadius

end KnotHolonomy.ProofExecution20261113.OriginalPositiveTubeTestsDetermineOneContinuousNormalRadius

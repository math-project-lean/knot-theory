import KnotHolonomy.ProofExecution20261113.OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates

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
open CompletionOrientedNormalFrame
open ASDNormalConventions (axisCoordinates)
open ASDGeometry

open OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

open OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectionPreservesHighTimeAndSideOnTheEntireTube

open private actual_open_end_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- Work directly on the attachment, including points of the surface. -/
private theorem highRepresentative (d : ImmersedDisk K)
    (y : Completion.Ambient d) (hy : 1 < actualCompletedHeight d y) :
    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val ∧ openEndMap (d := d) e p = y := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  rcases q with x | ⟨a, t⟩
  · change 1 < actualCompletedHeight d (Completion.ambientCore d x) at hy
    rw [actualCompletedHeight_core] at hy
    exact False.elim ((not_lt_of_ge zero_le_one) hy)
  · change 1 < t.val at hy
    let u : Completion.PositiveTime := ⟨t.val, zero_lt_one.trans hy⟩
    change ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val ∧ openEndMap (d := d) e p = Completion.ambientEnd d (a, t)
    have ha := a.property
    change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at ha
    rw [global_boundary_collar_ends d] at ha
    rcases ha with ⟨z, hz⟩ | ⟨z, hz⟩
    · have he : Completion.outerBoundary d z = a := Subtype.ext hz
      refine ⟨true, (z, u), hy, ?_⟩
      exact congrArg (fun b => Completion.ambientEnd d (b, t)) he
    · have he : Completion.innerBoundary d z = a := Subtype.ext hz
      refine ⟨false, (z, u), hy, ?_⟩
      exact congrArg (fun b => Completion.ambientEnd d (b, t)) he

private theorem uniqueSide (d : ImmersedDisk K) (e f : Bool)
    (p q : UnitS3 × Completion.PositiveTime)
    (he : openEndMap (d := d) e p = openEndMap (d := d) f q) :
    e = f := by
  have hd : Disjoint (range (openEndMap (d := d) false))
      (range (openEndMap (d := d) true)) := actual_open_end_ranges_disjoint d
  cases e <;> cases f
  · rfl
  · exact False.elim (Set.disjoint_left.mp hd ⟨p, he⟩ ⟨q, rfl⟩)
  · exact False.elim (Set.disjoint_left.mp hd ⟨q, he.symm⟩ ⟨p, rfl⟩)
  · rfl

/-- A fiber cannot reach the low part from a high projection.
An intermediate value strictly above the cutoff would be fixed by
projection, whereas the projection is constant on the path. -/
private theorem noCrossing {X : Type*} [TopologicalSpace X]
    (H : X → ℝ) (hc : Continuous H) (P : X → X) (Ω : Set X)
    (hf : ∀ z ∈ Ω, 1 < H z → H (P z) = H z)
    (y : X) (γ : unitInterval → X)
    (hg : Continuous γ) (h0 : γ 0 = P y) (h1 : γ 1 = y)
    (hp : ∀ u, γ u ∈ Ω ∧ P (γ u) = P y)
    (h : 1 < H (P y)) : 1 < H y := by
  by_contra! hlow
  obtain ⟨t, ht, ht'⟩ := exists_between h
  have hb : t ∈ Icc ((H ∘ γ) 1) ((H ∘ γ) 0) := by
    rw [comp_apply, comp_apply, h0, h1]
    exact ⟨hlow.trans ht.le, ht'.le⟩
  obtain ⟨u, hu⟩ := intermediate_value_univ 1 0 (hc.comp hg) hb
  change H (γ u) = t at hu
  have hhigh : 1 < H (γ u) := by rwa [hu]
  have he := hf (γ u) (hp u).1 hhigh
  rw [(hp u).2, hu] at he
  exact ht'.ne he.symm

private theorem heightTests {X : Type*} [TopologicalSpace X]
    (H : X → ℝ) (hc : Continuous H) (P : X → X) (Ω : Set X)
    (hf : ∀ z ∈ Ω, 1 < H z → H (P z) = H z)
    (hpath : ∀ y ∈ Ω, ∃ γ : unitInterval → X,
      Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
      ∀ u, γ u ∈ Ω ∧ P (γ u) = P y) :
    (∀ y ∈ Ω, H y ≤ 1 ↔ H (P y) ≤ 1) ∧
    (∀ y ∈ Ω, 1 < H y ↔ 1 < H (P y)) ∧
    (∀ y ∈ Ω, 1 < H y ∨ 1 < H (P y) → H (P y) = H y) ∧
    (∀ y ∈ Ω, max 1 (H y) = max 1 (H (P y))) ∧
    (∀ t : ℝ, 1 ≤ t → Ω ∩ {y | H y ≤ t} = Ω ∩ P ⁻¹' {y | H y ≤ t}) := by
  have hhigh (y : X) (hy : y ∈ Ω) : 1 < H y ↔ 1 < H (P y) := by
    constructor
    · intro h
      rwa [hf y hy h]
    · obtain ⟨γ, hg, h0, h1, hp⟩ := hpath y hy
      exact noCrossing H hc P Ω hf y γ hg h0 h1 hp
  have hlow (y : X) (hy : y ∈ Ω) : H y ≤ 1 ↔ H (P y) ≤ 1 := by
    simpa only [not_lt] using (hhigh y hy).not
  have htr (y : X) (hy : y ∈ Ω) : max 1 (H y) = max 1 (H (P y)) := by
    rcases le_or_gt (H y) 1 with h | h
    · rw [max_eq_left h, max_eq_left ((hlow y hy).mp h)]
    · rw [hf y hy h]
  refine ⟨hlow, hhigh, ?_, htr, ?_⟩
  · intro y hy h
    exact hf y hy (h.elim id (hhigh y hy).mpr)
  · intro t ht
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    refine and_congr_right fun hy => ?_
    have he := congrArg (fun r : ℝ => r ≤ t) (htr y hy)
    change (max 1 (H y) ≤ t) = (max 1 (H (P y)) ≤ t) at he
    simpa only [max_le_iff, ht, true_and] using iff_of_eq he

/-- The full target union lies in the union of the strictly smaller tubes.
No uniform upper bound strictly below the chart radius is needed. -/
private theorem smallerTube (G : Completion.Geometry d)
    (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (O : ℝ → Set (Completion.Ambient d))
    (hsrc : ∀ t, (D' t).chart.source =
      {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2})
    (hread : ∀ t, ∀ w ∈ (D' t).chart.source,
      ∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))
    (y : Completion.Ambient d) (hy : y ∈ ⋃ t, (D' t).chart.target) :
    ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ y ∈ O a := by
  obtain ⟨t, ht⟩ := mem_iUnion.mp hy
  let C := (D' t).chart
  let w := C.symm y
  have hw : w ∈ C.source := C.map_target ht
  have hbound : normalRadius w < s / 2 := by
    have hm : w ∈ (D' t).chart.source := hw
    rw [hsrc, mem_ofPred_eq] at hm
    exact hm.2
  obtain ⟨a, ha, hs⟩ := exists_between hbound
  have hnn : 0 ≤ normalRadius w := Real.sqrt_nonneg _
  have hpos : 0 < a := hnn.trans_lt ha
  have he : (D' t).chart w = y := C.right_inv ht
  exact ⟨a, hpos, hs, he ▸ (hread t w hw a hpos).mpr ha⟩

/-- Read the physical end data before applying the height test.
In particular the knot point and the original spatial point use the
same positive time, even on the axis itself. -/
private theorem endRead (d : ImmersedDisk K)
    (P : Completion.Ambient d → Completion.Ambient d)
    (Ω : Set (Completion.Ambient d))
    (hread : ∀ e (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      openEndMap (d := d) e p ∈ Ω →
      let k := ASDGeometry.endKnot (K := K) e
      ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧
        P (openEndMap (d := d) e p) = openEndMap (d := d) e (k w.1, p.2))
    (y : Completion.Ambient d) (hy : y ∈ Ω)
    (h : 1 < actualCompletedHeight d y) :
    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (w : Source),
      let k := ASDGeometry.endKnot (K := K) e
      1 < p.2.val ∧ actualCompletedHeight d y = p.2.val ∧
      actualCompletedHeight d (P y) = p.2.val ∧
      w ∈ (tubeDomainOpen k : Set Source) ∧ tubeMap k w = p.1 ∧
      y = openEndMap (d := d) e p ∧ P y = openEndMap (d := d) e (k w.1, p.2) := by
  obtain ⟨e, p, ht, rfl⟩ := highRepresentative d y h
  obtain ⟨w, hw, hm, he⟩ := hread e p ht hy
  refine ⟨e, p, w, ht, actualCompletedHeight_openEnd d e p, ?_, hw, hm, rfl, he⟩
  rw [he, actualCompletedHeight_openEnd]

theorem projectionPreservesHighTimeAndSideOnTheEntireTube :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let E := fun (e : Bool) (t : ℝ) =>
    openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val = t}
  (∀ y ∈ Ω, ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ y ∈ O a) ∧
  (∀ y ∈ Ω, H y ≤ 1 ↔ H (P y) ≤ 1) ∧
  (∀ y ∈ Ω, 1 < H y ↔ 1 < H (P y)) ∧
  (∀ y ∈ Ω, 1 < H y ∨ 1 < H (P y) → H (P y) = H y) ∧
  (∀ y ∈ Ω, max 1 (H y) = max 1 (H (P y))) ∧
  (∀ t : ℝ, 1 ≤ t → Ω ∩ {y | H y ≤ t} = Ω ∩ P ⁻¹' {y | H y ≤ t}) ∧
  (∀ e t, 1 < t → ∀ y ∈ Ω, y ∈ E e t ↔ P y ∈ E e t) ∧
  (∀ e (J : Set ℝ), J ⊆ Ioi 1 →
    let S := openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val ∈ J}
    Ω ∩ S = Ω ∩ P ⁻¹' S) ∧
  (∀ y ∈ Ω, 1 < H y ∨ 1 < H (P y) →
    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (w : Source),
      let k := ASDGeometry.endKnot (K := K) e
      1 < p.2.val ∧ H y = p.2.val ∧ H (P y) = p.2.val ∧
      w ∈ (tubeDomainOpen k : Set Source) ∧ tubeMap k w = p.1 ∧
      y = openEndMap (d := d) e p ∧ P y = openEndMap (d := d) e (k w.1, p.2)) ∧
  ∀ y ∈ Ω, ∃ γ : unitInterval → M,
    Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
    ∀ u, γ u ∈ Ω ∧ P (γ u) = P y ∧
      (H (γ u) ≤ 1 ↔ H y ≤ 1) ∧
      (1 < H y → H (γ u) = H y) ∧
      (∀ e t, 1 < t → (γ u ∈ E e t ↔ y ∈ E e t)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread hend
  let H := actualCompletedHeight d
  let E := fun (e : Bool) (t : ℝ) =>
    openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val = t}
  obtain ⟨_, _, hpath, _⟩ :=
    everyTubeChartContainsExactlyTheFibersAboveItsBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  have hsmall := smallerTube G D' W s O hsrc (fun t w hw => (hread t w hw).2)
  have hphysical (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : 1 < p.2.val) (hy : openEndMap (d := d) e p ∈ Ω) :
      let k := ASDGeometry.endKnot (K := K) e
      ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
        tubeMap k w = p.1 ∧
        P (openEndMap (d := d) e p) = openEndMap (d := d) e (k w.1, p.2) := by
    obtain ⟨a, ha, hs', ho⟩ := hsmall _ hy
    exact (hend a ha hs' e p hp).2 ho
  have hrep := endRead d P Ω hphysical
  have hf (y : M) (hy : y ∈ Ω) (hh : 1 < H y) : H (P y) = H y := by
    obtain ⟨_, _, _, _, h1, h2, _⟩ := hrep y hy hh
    exact h2.trans h1.symm
  obtain ⟨hlow, hhigh, heq, hmax, hlevels⟩ :=
    heightTests H (actualCompletedHeight_continuous d) P Ω hf (by
      intro y hy
      obtain ⟨γ, hg, h0, h1, hu⟩ := hpath y hy
      exact ⟨γ, hg, h0, h1, fun u => ⟨(hu u).1, (hu u).2.1⟩⟩)
  have hside (e : Bool) (t : ℝ) (ht : 1 < t) (y : M) (hy : y ∈ Ω) :
      y ∈ E e t ↔ P y ∈ E e t := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.2.val = t at hp
      obtain ⟨w, _, _, hw⟩ := hphysical e p (ht.trans_eq hp.symm) hy
      exact ⟨(ASDGeometry.endKnot (K := K) e w.1, p.2), hp, hw.symm⟩
    · rintro ⟨q, hq, hpy⟩
      change q.2.val = t at hq
      have htime : H (P y) = t :=
        (congrArg H hpy.symm).trans ((actualCompletedHeight_openEnd d e q).trans hq)
      have hh := (hhigh y hy).mpr (ht.trans_eq htime.symm)
      obtain ⟨f, p, w, _, _, hp, _, _, hz, hw⟩ := hrep y hy hh
      have he := uniqueSide d e f q
        (ASDGeometry.endKnot (K := K) f w.1, p.2) (hpy.trans hw)
      rw [he]
      exact ⟨p, hp.symm.trans htime, hz.symm⟩
  -- For a window no openness or closedness of its time set is needed.
  -- This also applies to half-open windows in a disjoint partition.
  have hwindow (e : Bool) (J : Set ℝ) (hj : J ⊆ Ioi 1) :
      let S := openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val ∈ J}
      Ω ∩ S = Ω ∩ P ⁻¹' S := by
    intro S
    have hw (z : M) : z ∈ S ↔ ∃ t ∈ J, z ∈ E e t := by
      constructor
      · rintro ⟨p, hp, he⟩
        exact ⟨p.2.val, hp, p, rfl, he⟩
      · rintro ⟨t, ht, p, hp, he⟩
        change p.2.val = t at hp
        refine ⟨p, ?_, he⟩
        change p.2.val ∈ J
        rwa [hp]
    ext y
    simp only [mem_inter_iff, mem_preimage]
    refine and_congr_right fun hy => ?_
    rw [hw y, hw (P y)]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (hside e t (hj ht) y hy).mp h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, (hside e t (hj ht) y hy).mpr h⟩
  refine ⟨hsmall, hlow, hhigh, heq, hmax, hlevels, hside, hwindow, ?_, ?_⟩
  · intro y hy hh
    exact hrep y hy (hh.elim id (hhigh y hy).mpr)
  · intro y hy
    obtain ⟨γ, hg, h0, h1, hu⟩ := hpath y hy
    refine ⟨γ, hg, h0, h1, ?_⟩
    intro u
    obtain ⟨hm, hp, _⟩ := hu u
    refine ⟨hm, hp, ?_, ?_, ?_⟩
    · rw [hlow _ hm, hp, ← hlow y hy]
    · intro hh
      have hh' : 1 < H (P (γ u)) := by
        rw [hp]
        exact (hhigh y hy).mp hh
      exact (heq _ hm (Or.inr hh')).symm.trans ((congrArg H hp).trans (hf y hy hh))
    · intro e t ht
      rw [hside e t ht _ hm, hp, ← hside e t ht y hy]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let E := fun (e : Bool) (t : ℝ) =>
    openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val = t}
  (∀ y ∈ Ω, ∃ a : ℝ, 0 < a ∧ a < s / 2 ∧ y ∈ O a) ∧
  (∀ y ∈ Ω, H y ≤ 1 ↔ H (P y) ≤ 1) ∧
  (∀ y ∈ Ω, 1 < H y ↔ 1 < H (P y)) ∧
  (∀ y ∈ Ω, 1 < H y ∨ 1 < H (P y) → H (P y) = H y) ∧
  (∀ y ∈ Ω, max 1 (H y) = max 1 (H (P y))) ∧
  (∀ t : ℝ, 1 ≤ t → Ω ∩ {y | H y ≤ t} = Ω ∩ P ⁻¹' {y | H y ≤ t}) ∧
  (∀ e t, 1 < t → ∀ y ∈ Ω, y ∈ E e t ↔ P y ∈ E e t) ∧
  (∀ e (J : Set ℝ), J ⊆ Ioi 1 →
    let S := openEndMap (d := d) e '' {p : UnitS3 × Completion.PositiveTime | p.2.val ∈ J}
    Ω ∩ S = Ω ∩ P ⁻¹' S) ∧
  (∀ y ∈ Ω, 1 < H y ∨ 1 < H (P y) →
    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (w : Source),
      let k := ASDGeometry.endKnot (K := K) e
      1 < p.2.val ∧ H y = p.2.val ∧ H (P y) = p.2.val ∧
      w ∈ (tubeDomainOpen k : Set Source) ∧ tubeMap k w = p.1 ∧
      y = openEndMap (d := d) e p ∧ P y = openEndMap (d := d) e (k w.1, p.2)) ∧
  ∀ y ∈ Ω, ∃ γ : unitInterval → M,
    Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
    ∀ u, γ u ∈ Ω ∧ P (γ u) = P y ∧
      (H (γ u) ≤ 1 ↔ H y ≤ 1) ∧
      (1 < H y → H (γ u) = H y) ∧
      (∀ e t, 1 < t → (γ u ∈ E e t ↔ y ∈ E e t)) := projectionPreservesHighTimeAndSideOnTheEntireTube

end KnotHolonomy.ProofExecution20261113.OriginalProjectionPreservesHighTimeAndSideOnTheEntireTube

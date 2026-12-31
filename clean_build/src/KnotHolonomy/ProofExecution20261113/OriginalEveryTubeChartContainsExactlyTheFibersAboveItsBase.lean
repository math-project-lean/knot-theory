import KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The physical disk contracts to its axis while keeping the same
base. The estimate includes the whole interval, even at a zero radius. -/
private theorem contractInChart
    (C : AdaptedNormalChart G) (W : Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d)
    (R : Completion.Ambient d → ℝ)
    (hsrc : C.chart.source =
      {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (hread : ∀ w ∈ C.chart.source, P (C.chart w) = L (baseCoordinates w))
    (haxis : ∀ x ∈ W, C.chart (axisCoordinates x) = L x)
    (hradius : ∀ w ∈ C.chart.source, R (C.chart w) = normalRadius w)
    (y : Completion.Ambient d) (hy : y ∈ C.chart.target)
    (hsplit : ∀ w : Model 4,
      axisCoordinates (baseCoordinates w) + normalInclusion (normalProjection w) = w ∧
      ‖normalProjection w‖ = normalRadius w ∧
      ∀ v : Model 2,
        baseCoordinates (axisCoordinates (baseCoordinates w) + normalInclusion v) =
          baseCoordinates w ∧
        normalRadius (axisCoordinates (baseCoordinates w) + normalInclusion v) = ‖v‖) :
    ∃ γ : unitInterval → Completion.Ambient d,
      Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
      ∀ u, γ u ∈ C.chart.target ∧ P (γ u) = P y ∧ R (γ u) ≤ R y := by
  let w := C.chart.symm y
  have hw : w ∈ C.chart.source := C.chart.map_target hy
  have hw' := hw
  rw [hsrc, Set.mem_ofPred_eq] at hw'
  have he : C.chart w = y := C.chart.right_inv hy
  have hp := hread w hw
  have hr := hradius w hw
  rw [he] at hp hr
  obtain ⟨hrecover, hn, hcoord⟩ := hsplit w
  let v := fun u : unitInterval => (u : ℝ) • normalProjection w
  let f := fun u : unitInterval => axisCoordinates (baseCoordinates w) + normalInclusion (v u)
  have hbound (u : unitInterval) : normalRadius (f u) ≤ normalRadius w := by
    calc
      _ = ‖v u‖ := (hcoord (v u)).2
      _ = (u : ℝ) * ‖normalProjection w‖ := by
        rw [show v u = (u : ℝ) • normalProjection w from rfl,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
      _ ≤ 1 * ‖normalProjection w‖ :=
        mul_le_mul_of_nonneg_right u.property.2 (norm_nonneg _)
      _ = _ := by rw [one_mul, hn]
  have hm (u : unitInterval) : f u ∈ C.chart.source := by
    rw [hsrc, Set.mem_ofPred_eq]
    refine ⟨?_, (hbound u).trans_lt hw'.2⟩
    have hb : baseCoordinates (f u) = baseCoordinates w := (hcoord (v u)).1
    rw [hb]
    exact hw'.1
  have hv : Continuous v := continuous_subtype_val.smul continuous_const
  have hf : Continuous f := continuous_const.add (normalInclusion.continuous.comp hv)
  have hzero : f 0 = axisCoordinates (baseCoordinates w) := by
    change axisCoordinates (baseCoordinates w) +
      normalInclusion ((0 : ℝ) • normalProjection w) = _
    rw [zero_smul, map_zero, add_zero]
  have hone : f 1 = w := by
    change axisCoordinates (baseCoordinates w) +
      normalInclusion ((1 : ℝ) • normalProjection w) = w
    rw [one_smul, hrecover]
  refine ⟨C.chart ∘ f, C.chart.continuousOn.comp_continuous hf hm, ?_, ?_, ?_⟩
  · rw [comp_apply, hzero, haxis _ hw'.1, hp]
  · rw [comp_apply, hone, he]
  · intro u
    have hb : baseCoordinates (f u) = baseCoordinates w := (hcoord (v u)).1
    rw [comp_apply, hread _ (hm u), hradius _ (hm u), hb, hp, hr]
    exact ⟨C.chart.map_source (hm u), rfl, hbound u⟩

/-- Along the path, membership in the open chart is equivalent to
membership in a single compact image. There is no uniform choice of
compact disk across different endpoints. -/
private theorem continueThroughTarget
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (γ : unitInterval → X) (hc : Continuous γ)
    (U F : Set X) (ho : IsOpen U) (hk : IsCompact F)
    (hzero : γ 0 ∈ U)
    (hagree : ∀ u, γ u ∈ U ↔ γ u ∈ F) : γ 1 ∈ U := by
  have he : γ ⁻¹' U = γ ⁻¹' F := Set.ext hagree
  have hclosed : IsClosed (γ ⁻¹' U) := by
    rw [he]
    exact hk.isClosed.preimage hc
  have hcl : IsClopen (γ ⁻¹' U) := ⟨hclosed, ho.preimage hc⟩
  have hall := hcl.eq_univ ⟨0, hzero⟩
  change (1 : unitInterval) ∈ γ ⁻¹' U
  rw [hall]
  exact mem_univ _

private theorem pathSaturation
    (G : Completion.Geometry d)
    (C : AdaptedNormalChart G) (W : Set (Model 2)) (s : ℝ)
    (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d)
    (R : Completion.Ambient d → ℝ)
    (haxis : ∀ x ∈ W, L x ∈ C.chart.target)
    (hread : ∀ z ∈ C.chart.target, R z = normalRadius (C.chart.symm z))
    (hdisk : ∀ x ∈ W, ∀ r : ℝ, r < s / 2 →
      ∃ F : Set (Completion.Ambient d), IsCompact F ∧
        ∀ z, z ∈ F ↔ z ∈ C.chart.target ∧ P z = L x ∧
          normalRadius (C.chart.symm z) ≤ r)
    (y : Completion.Ambient d) (hy : R y < s / 2)
    (γ : unitInterval → Completion.Ambient d)
    (hc : Continuous γ) (hzero : γ 0 = P y) (hone : γ 1 = y)
    (hpath : ∀ u, P (γ u) = P y ∧ R (γ u) ≤ R y)
    (hp : P y ∈ L '' W) :
    y ∈ C.chart.target := by
  let _ := G.ambientT2
  obtain ⟨x, hx, he⟩ := hp
  obtain ⟨F, hk, hF⟩ := hdisk x hx (R y) hy
  have h0 : γ 0 ∈ C.chart.target := by
    rw [hzero, ← he]
    exact haxis x hx
  have heq (u : unitInterval) : γ u ∈ C.chart.target ↔ γ u ∈ F := by
    rw [hF]
    refine ⟨fun ht => ⟨ht, (hpath u).1.trans he.symm, ?_⟩, fun h => h.1⟩
    rw [← hread _ ht]
    exact (hpath u).2
  have h1 := continueThroughTarget γ hc _ F C.chart.open_target hk h0 heq
  rwa [hone] at h1

/-- Any sequence of indices can be used, including one with repetitions.
The first chart containing a point only depends on its projection. -/
private theorem firstPatch
    {X : Type*} (Ω Surf : Set X) (P : X → X)
    (hsub : Surf ⊆ Ω) (hfix : ∀ z ∈ Surf, P z = z)
    (himage : P '' Ω = Surf)
    (U V : ℕ → Set X)
    (hu : ∀ n, U n ⊆ Ω) (hv : ∀ n, V n ⊆ Surf)
    (hsat : ∀ n, ∀ y ∈ Ω, y ∈ U n ↔ P y ∈ V n) :
    (∀ n, disjointed U n = Ω ∩ P ⁻¹' disjointed V n) ∧
    (∀ n, P '' disjointed U n = disjointed V n) ∧
    (∀ n, disjointed U n ∩ Surf = disjointed V n) ∧
    ((⋃ n, disjointed U n) = Ω ↔ (⋃ n, disjointed V n) = Surf) := by
  have hmem (n : ℕ) (y : X) (hy : y ∈ Ω) :
      y ∈ disjointed U n ↔ P y ∈ disjointed V n := by
    simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter,
      mem_compl_iff, fun j => hsat j y hy]
  have hre (n : ℕ) : disjointed U n = Ω ∩ P ⁻¹' disjointed V n := by
    ext y
    constructor
    · intro h
      have hy := hu n (disjointed_subset U n h)
      exact ⟨hy, (hmem n y hy).mp h⟩
    · intro h
      exact (hmem n y h.1).mpr h.2
  have htrace (n : ℕ) : disjointed U n ∩ Surf = disjointed V n := by
    ext y
    constructor
    · rintro ⟨hy, hz⟩
      have h := (hmem n y (hsub hz)).mp hy
      rwa [hfix y hz] at h
    · intro hy
      have hz := hv n (disjointed_subset V n hy)
      refine ⟨(hmem n y (hsub hz)).mpr ?_, hz⟩
      rwa [hfix y hz]
  have hproject (n : ℕ) : P '' disjointed U n = disjointed V n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact (hmem n y (hu n (disjointed_subset U n hy))).mp hy
    · intro y hy
      rw [← htrace n] at hy
      exact ⟨y, hy.1, hfix y hy.2⟩
  refine ⟨hre, hproject, htrace, ?_⟩
  constructor
  · intro h
    rw [← himage, ← h, image_iUnion]
    exact iUnion_congr fun n => (hproject n).symm
  · intro h
    apply Set.Subset.antisymm
    · exact iUnion_subset fun n => (disjointed_subset U n).trans (hu n)
    · intro y hy
      have hp : P y ∈ ⋃ n, disjointed V n := by
        rw [h, ← himage]
        exact ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨n, (hmem n y hy).mpr hn⟩

theorem everyTubeChartContainsExactlyTheFibersAboveItsBase :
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
  (∀ t, ∀ y ∈ Ω, y ∈ (D' t).chart.target ↔ P y ∈ L₀ t '' W t) ∧
  (∀ t, (D' t).chart.target = Ω ∩ P ⁻¹' (L₀ t '' W t)) ∧
  (∀ y ∈ Ω, ∃ γ : unitInterval → M,
    Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
    ∀ u, γ u ∈ Ω ∧ P (γ u) = P y ∧
      (∀ t, γ u ∈ (D' t).chart.target ↔ y ∈ (D' t).chart.target)) ∧
  ∀ e : ℕ → Completion.Surface d,
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    (∀ n, disjointed U n = Ω ∩ P ⁻¹' disjointed V n) ∧
    (∀ n, P '' disjointed U n = disjointed V n) ∧
    (∀ n, disjointed U n ∩ range (Completion.surfaceMap d) = disjointed V n) ∧
    (∀ n, ∀ w ∈ (D' (e n)).chart.source,
      (D' (e n)).chart w ∈ disjointed U n ↔
      L₀ (e n) (baseCoordinates w) ∈ disjointed V n) ∧
    ((⋃ n, disjointed U n) = Ω ↔ (⋃ n, disjointed V n) = range (Completion.surfaceMap d)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread
  obtain ⟨hfix, hsurf, himage, hchart, hdisk, hsplit⟩ :=
    theTubeProjectionFixesTheActualSurfaceAndReadsEachBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  obtain ⟨_, R, _, hb, hr, _, hdirect, _⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc
      (fun t w hw => (hread t w hw).2)
  have hsub (t : Completion.Surface d) : (D' t).chart.target ⊆ Ω :=
    subset_iUnion (fun a => (D' a).chart.target) t
  have hpath (y : M) (hy : y ∈ Ω) :
      ∃ γ : unitInterval → M, Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
        ∀ u, γ u ∈ Ω ∧ P (γ u) = P y ∧ R (γ u) ≤ R y := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    obtain ⟨γ, hc, h0, h1, hu⟩ :=
      contractInChart (D' t) (W t) s P (L₀ t) R (hsrc t)
        (fun w hw => (hread t w hw).1)
        (fun x hx => ((hchart t).2.1 x hx).2.1)
        (hdirect t) y ht hsplit
    exact ⟨γ, hc, h0, h1, fun u => ⟨hsub t (hu u).1, (hu u).2⟩⟩
  have hsat (t : Completion.Surface d) (y : M) (hy : y ∈ Ω) :
      y ∈ (D' t).chart.target ↔ P y ∈ L₀ t '' W t := by
    constructor
    · intro ht
      rw [← (hchart t).2.2.2.1]
      exact ⟨y, ht, rfl⟩
    · intro hp
      obtain ⟨γ, hc, h0, h1, hu⟩ := hpath y hy
      refine pathSaturation G (D' t) (W t) s P (L₀ t) R
        (fun x hx => ((hchart t).2.1 x hx).2.2.1) (hr t) ?_
        y (hb y hy).2.1 γ hc h0 h1 (fun u => (hu u).2) hp
      intro x hx r hr'
      obtain ⟨_, hk, he⟩ := hdisk t x hx r hr'
      exact ⟨_, hk, he⟩
  refine ⟨hsat, ?_, ?_, ?_⟩
  · intro t
    ext y
    constructor
    · intro ht
      exact ⟨hsub t ht, (hsat t y (hsub t ht)).mp ht⟩
    · intro h
      exact (hsat t y h.1).mpr h.2
  · intro y hy
    obtain ⟨γ, hc, h0, h1, hu⟩ := hpath y hy
    refine ⟨γ, hc, h0, h1, ?_⟩
    intro u
    refine ⟨(hu u).1, (hu u).2.1, ?_⟩
    intro t
    rw [hsat t _ (hu u).1, hsat t y hy, (hu u).2.1]
  · intro e U V
    have hf : ∀ z ∈ range (Completion.surfaceMap d), P z = z := by
      rintro _ ⟨p, rfl⟩
      exact hfix p
    have hv (n : ℕ) : V n ⊆ range (Completion.surfaceMap d) := by
      change L₀ (e n) '' W (e n) ⊆ _
      rw [← (hchart (e n)).2.2.2.2]
      exact inter_subset_right
    obtain ⟨he, hp, ht, hcover⟩ :=
      firstPatch Ω _ P hsurf hf himage U V (fun n => hsub (e n)) hv
        (fun n => hsat (e n))
    refine ⟨he, hp, ht, ?_, hcover⟩
    intro n w hw
    have hm := hsub (e n) ((D' (e n)).chart.map_source hw)
    rw [he n, mem_inter_iff, mem_preimage, (hread (e n) w hw).1]
    exact and_iff_right hm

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
  (∀ t, ∀ y ∈ Ω, y ∈ (D' t).chart.target ↔ P y ∈ L₀ t '' W t) ∧
  (∀ t, (D' t).chart.target = Ω ∩ P ⁻¹' (L₀ t '' W t)) ∧
  (∀ y ∈ Ω, ∃ γ : unitInterval → M,
    Continuous γ ∧ γ 0 = P y ∧ γ 1 = y ∧
    ∀ u, γ u ∈ Ω ∧ P (γ u) = P y ∧
      (∀ t, γ u ∈ (D' t).chart.target ↔ y ∈ (D' t).chart.target)) ∧
  ∀ e : ℕ → Completion.Surface d,
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    (∀ n, disjointed U n = Ω ∩ P ⁻¹' disjointed V n) ∧
    (∀ n, P '' disjointed U n = disjointed V n) ∧
    (∀ n, disjointed U n ∩ range (Completion.surfaceMap d) = disjointed V n) ∧
    (∀ n, ∀ w ∈ (D' (e n)).chart.source,
      (D' (e n)).chart w ∈ disjointed U n ↔
      L₀ (e n) (baseCoordinates w) ∈ disjointed V n) ∧
    ((⋃ n, disjointed U n) = Ω ↔ (⋃ n, disjointed V n) = range (Completion.surfaceMap d)) := everyTubeChartContainsExactlyTheFibersAboveItsBase

end KnotHolonomy.ProofExecution20261113.OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase

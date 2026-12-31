import KnotHolonomy.ProofExecution20261113.OriginalOnTheActualIdentityTailTheFullQuaternionReadIsAutomatic
import KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalSuppliesEveryBoundedCostTableOnThePrescribedRamp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDEndHigherGraphAndPhysicalDecay
open private high_end from
  KnotHolonomy.ProofExecution20261113.OriginalOnTheActualIdentityTailTheFullQuaternionReadIsAutomatic
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualUnitRampIsAnOpenTailUpToOneNullTimeSlice

universe u

private theorem unit_cutoff_iff (s : ℝ) :
    tailCutoff (25 / 2) (4 * s) = 1 ↔ 27 / 8 ≤ s := by
  unfold tailCutoff
  rw [Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith only [h]

/-- No term can compensate a strict deficit at the last index. -/
private theorem unit_average_last (n : ℕ) (f : ℕ → ℝ)
    (hle : ∀ k ∈ Finset.range (n+1), f k ≤ 1)
    (h : (∑ k ∈ Finset.range (n+1), f k) / ((n+1 : ℕ) : ℝ) = 1) :
    f n = 1 := by
  have hpos : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hsum := (div_eq_one_iff_eq hpos.ne').mp h
  have hunit : (∑ _k ∈ Finset.range (n+1), (1 : ℝ)) = ((n+1 : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hn : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  by_contra hne
  have hlt : f n < 1 := lt_of_le_of_ne (hle n hn) hne
  have hstrict : (∑ k ∈ Finset.range (n+1), f k) <
      ∑ _k ∈ Finset.range (n+1), (1 : ℝ) :=
    Finset.sum_lt_sum hle ⟨n, hn, hlt⟩
  exact (ne_of_lt hstrict) (hsum.trans hunit.symm)

private theorem average_of_all_unit (n : ℕ) (f : ℕ → ℝ)
    (h : ∀ k ∈ Finset.range (n+1), f k = 1) :
    (∑ k ∈ Finset.range (n+1), f k) / ((n+1 : ℕ) : ℝ) = 1 := by
  have hpos : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  apply (div_eq_one_iff_eq hpos.ne').mpr
  calc
    (∑ k ∈ Finset.range (n+1), f k) =
        ∑ _k ∈ Finset.range (n+1), (1 : ℝ) :=
      Finset.sum_congr rfl h
    _ = ((n+1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The last shift is exactly four units below N. -/
private theorem last_index_and_height (n N : ℕ)
    (hN : n + (n+1) + 12 + (n+1)^6 ≤ N) :
    let j := N - (n+1) - 3
    (j : ℝ) + (n : ℝ) + 4 = (N : ℝ) ∧ 1 < (N : ℝ) - 29 / 8 := by
  intro j
  have hadd : j + n + 4 = N := by
    dsimp only [j]
    omega
  have hmin : 12 ≤ N := by omega
  have hreal : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmin
  refine ⟨?_, ?_⟩
  · exact_mod_cast hadd
  · linarith only [hreal]

private theorem ramp_unit_iff (n j N : ℕ)
    (hj : (j : ℝ) + (n : ℝ) + 4 = (N : ℝ)) (t : ℝ) :
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ k ∈ Finset.range (n+1), θ (s - ((j : ℝ) + (k : ℝ)) + 3)) /
        ((n+1 : ℕ) : ℝ)
    q t = 1 ↔ (N : ℝ) - 29 / 8 ≤ t := by
  intro θ q
  let f := fun k : ℕ => θ (t - ((j : ℝ) + (k : ℝ)) + 3)
  have hterm (k : ℕ) : f k = 1 ↔ 27 / 8 ≤ t - ((j : ℝ) + (k : ℝ)) + 3 :=
    unit_cutoff_iff _
  constructor
  · intro h
    have hle : ∀ k ∈ Finset.range (n+1), f k ≤ 1 := by
      intro k _
      exact (tailCutoff_bounds (25 / 2) (4 * (t - ((j : ℝ) + (k : ℝ)) + 3))).2
    have hlast := (hterm n).mp (unit_average_last n f hle h)
    linarith only [hlast, hj]
  · intro h
    apply average_of_all_unit n f
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    apply (hterm k).mpr
    linarith only [h, hj, hk']

/-- Only the time factor is needed for nullity. No bound on the total base
volume is required. -/
private theorem product_level_null (K : Representative) (ν : ℕ) (e : Bool) (c : ℝ) :
    uncutRealTimeProduct K ν e ({c} ×ˢ (Set.univ : Set (EndBase K e))) = 0 := by
  let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  let m := (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))
  have hm : m {c} = 0 := by
    unfold m
    rw [Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton c)
  change m.prod (endBaseVolume K ν e) ({c} ×ˢ Set.univ) = 0
  apply le_antisymm _ bot_le
  calc
    m.prod (endBaseVolume K ν e) ({c} ×ˢ Set.univ) ≤
        m {c} * endBaseVolume K ν e Set.univ := Measure.prod_prod_le _ _
    _ = 0 := by rw [hm, zero_mul]

/-- Read the time coordinate before moving to the physical complement. -/
private theorem cylinder_level_null (K : Representative) (ν : ℕ) (e : Bool)
    (ht : MeasurableEmbedding (endTimeProduct K e))
    (hmap : Measure.map (endTimeProduct K e) (nativeEndCylinderVolume K ν e) =
      uncutRealTimeProduct K ν e) (c : ℝ) :
    nativeEndCylinderVolume K ν e {x | x.2.val = c} = 0 := by
  have hnull := product_level_null K ν e c
  rw [← hmap, ht.map_apply] at hnull
  apply measure_mono_null _ hnull
  intro x hx
  exact ⟨hx, Set.mem_univ _⟩

private theorem canonical_height {K : Representative} {disk : ImmersedDisk K}
    (e : Bool) (x : NativeEndCylinder K e) :
    actualCompletedHeight disk (canonicalEndPoint (disk := disk) e x) = x.2.val := by
  let t : Completion.PositiveTime :=
    ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩
  exact actualCompletedHeight_openEnd disk e (x.1.val, t)

/-- Both pushforwards use precisely the same cylinder and measure. -/
private theorem restricted_height_null
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (r : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hr : ActualUncutEndRead S e r) (c : ℝ) :
    letI : MeasurableSpace (NativeP S) := borel _
    (S.measure.restrict (nativeEndRegion S.completion e))
      {p | actualCompletedHeight disk p.val = c} = 0 := by
  let _ : MeasurableSpace (NativeP S) := borel _
  obtain ⟨hpoint, ht, hj, hmapT, hmapJ⟩ := hr
  rw [← hmapJ, hj.map_apply]
  apply measure_mono_null _ (cylinder_level_null K ν e ht hmapT c)
  intro x hx
  change actualCompletedHeight disk (r x).val.val = c at hx
  have hp : (r x).val.val = canonicalEndPoint (disk := disk) e x := hpoint x
  rw [hp, canonical_height] at hx
  exact hx

/-- At high levels the complement is covered by the two physical end regions.
Only the region membership of the lift is needed here. -/
private theorem high_level_cover
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (c : ℝ) (hc : 1 < c) :
    let A := {p : ASDGeometry.Complement G | actualCompletedHeight disk p.val = c}
    A ⊆ (A ∩ nativeEndRegion G false) ∪ (A ∩ nativeEndRegion G true) := by
  intro A p hp
  have heq : actualCompletedHeight disk p.val = c := hp
  have hh : 1 < actualCompletedHeight disk p.val := by rw [heq]; exact hc
  obtain ⟨e, z, hz, he⟩ := high_end G p hh
  have hmem : p ∈ nativeEndRegion G e := ⟨z, hz, he⟩
  cases e
  · exact Or.inl ⟨hp, hmem⟩
  · exact Or.inr ⟨hp, hmem⟩

private theorem high_level_null
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (c : ℝ) (hc : 1 < c) :
    letI : MeasurableSpace (NativeP S) := borel _
    S.measure {p | actualCompletedHeight disk p.val = c} = 0 := by
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  obtain ⟨hopen, _, r, hr⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hGeom
  let A := {p : NativeP S | actualCompletedHeight disk p.val = c}
  have hpart (e : Bool) : S.measure (A ∩ nativeEndRegion S.completion e) = 0 := by
    rw [← Measure.restrict_apply' (hopen e).measurableSet]
    exact restricted_height_null S e (r e) (hr e) c
  exact measure_mono_null (high_level_cover S.completion c hc)
    (measure_union_null (hpart false) (hpart true))

/-- Remove just the single exceptional time. The equivalence is pointwise
off that level and requires no measurability assumption on the ramp. -/
private theorem open_tail_ae {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (q : ℝ → ℝ) (h : P → ℝ) (c : ℝ)
    (hq : ∀ t, q t = 1 ↔ c ≤ t) (hc : μ {p | h p = c} = 0) :
    ∀ᵐ p ∂μ, q (h p) = 1 ↔ p ∈ {p : P | c < h p} := by
  have hne : ∀ᵐ p ∂μ, h p ≠ c := by
    rw [ae_iff]
    apply measure_mono_null _ hc
    intro p hp
    exact not_not.mp hp
  filter_upwards [hne] with p hp
  refine (hq (h p)).trans ?_
  exact ⟨fun hle => lt_of_le_of_ne hle hp.symm, fun hlt => le_of_lt hlt⟩

theorem the_actual_unit_ramp_is_an_open_tail_up_to_one_null_time_slice :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    ∀ n N : ℕ,
    let L := n+1
    n + L + 12 + L^6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ i ∈ Finset.range L, θ (s - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    let h := fun p : P => actualCompletedHeight disk p.val
    let c := (N : ℝ) - 29 / 8
    let W := {p : P | c < h p}
    (∀ t, q t = 1 ↔ c ≤ t) ∧ IsOpen W ∧ (∀ᵐ p ∂μ, q (h p) = 1 ↔ p ∈ W) := by
  intro K disk ν omega S hGeom P μ n N L hN j₀ θ q h c W
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨hj, hc⟩ := last_index_and_height n N hN
  have hq : ∀ t, q t = 1 ↔ c ≤ t := ramp_unit_iff n j₀ N hj
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hW : IsOpen W := isOpen_lt continuous_const hh
  have hnull : μ {p | h p = c} = 0 := high_level_null S hGeom c hc
  exact ⟨hq, hW, open_tail_ae μ q h c hq hnull⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    ∀ n N : ℕ,
    let L := n+1
    n + L + 12 + L^6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ i ∈ Finset.range L, θ (s - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    let h := fun p : P => actualCompletedHeight disk p.val
    let c := (N : ℝ) - 29 / 8
    let W := {p : P | c < h p}
    (∀ t, q t = 1 ↔ c ≤ t) ∧ IsOpen W ∧ (∀ᵐ p ∂μ, q (h p) = 1 ↔ p ∈ W) := the_actual_unit_ramp_is_an_open_tail_up_to_one_null_time_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualUnitRampIsAnOpenTailUpToOneNullTimeSlice

import KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

open OriginalTheSameHeightTailBoundsEveryUncutTimeBand
open private time_restriction from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameHeightTailBoundsEveryUncutTimeBand

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoEndedEnergyBoundsEverySumOfSeparatedBands

universe u

private theorem half_line
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (hheight : ∀ t : ℝ, 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c (endTimeCylinder K e (t,y))).val.val = t)
    (d : NativeP S → ℝ) (hn : ∀ q, 0 ≤ d q) :
    letI : MeasurableSpace (NativeP S) := borel _
    Integrable d S.measure →
    let ρ := fun x : ℝ × EndBase K e => d (c (endTimeCylinder K e x)).val
    let D := fun t : ℝ => ∫ y, ρ (t,y) ∂endBaseVolume K ν e
    Integrable ρ (uncutRealTimeProduct K ν e) →
    ∀ r : ℝ, 2 ≤ r →
      let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
      let L := ∫ q in H, d q ∂S.measure
      IntegrableOn D (Ioi r) volume ∧
      (∀ t : ℝ, 0 ≤ D t) ∧
      0 ≤ (∫ t in Ioi r, D t) ∧
      (∫ t in Ioi r, D t) ≤ L := by
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  intro hd ρ D hρ r hr H L
  let B := Ioi r
  have hm : MeasurableSet B := measurableSet_Ioi
  have hb : B ⊆ Ioi (1 : ℝ) := by
    intro t ht
    exact lt_trans (show (1 : ℝ) < r by linarith) ht
  let A := {q : NativeP S | actualCompletedHeight disk q.val ∈ B}
  have hA : MeasurableSet A := by
    have hh : Continuous (fun q : NativeP S => actualCompletedHeight disk q.val) :=
      (actualCompletedHeight_continuous disk).comp continuous_subtype_val
    exact hh.measurable hm
  let f := A.indicator d
  have hf : Integrable f S.measure := hd.indicator hA
  have hf₀ : ∀ q, 0 ≤ f q := by
    intro q
    by_cases hq : q ∈ A
    · simpa only [f, Set.indicator_of_mem hq] using hn q
    · simp [f, hq]
  let pt := fun x : ℝ × EndBase K e => (c (endTimeCylinder K e x)).val
  let g := fun x => f (pt x)
  obtain ⟨hg, heq⟩ := uncut_signed_curvature_transport S e c hc f hf
  have hpt (t : ℝ) (ht : 1 < t) (y : EndBase K e) :
      pt (t,y) ∈ A ↔ t ∈ B := by
    change actualCompletedHeight disk (c (endTimeCylinder K e (t,y))).val.val ∈ B ↔ _
    rw [hheight t ht y]
  have hin (t : ℝ) (ht : t ∈ B) (y : EndBase K e) :
      g (t,y) = ρ (t,y) :=
    Set.indicator_of_mem ((hpt t (hb ht) y).mpr ht) d
  have hout (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) (ho : t ∉ B) (y : EndBase K e) :
      g (t,y) = 0 :=
    Set.indicator_of_notMem (mt (hpt t ht y).mp ho) d
  obtain ⟨hi, htime⟩ := time_restriction (endBaseVolume K ν e) ρ g B hm hb hρ hg hin hout
  have hD : ∀ t : ℝ, 0 ≤ D t := fun t => integral_nonneg (fun y => hn (pt (t,y)))
  have hsub : A ⊆ H := by
    intro q hq
    exact (show r < actualCompletedHeight disk q.val from hq).le
  refine ⟨hi, hD, integral_nonneg hD, ?_⟩
  calc
    (∫ t in B, D t) = ∫ x, g x ∂uncutRealTimeProduct K ν e := htime
    _ = ∫ q in nativeEndRegion S.completion e, f q ∂S.measure := heq.symm
    _ ≤ ∫ q, f q ∂S.measure := setIntegral_le_integral hf (Eventually.of_forall hf₀)
    _ = ∫ q in A, d q ∂S.measure := integral_indicator hA
    _ ≤ L := setIntegral_mono_set (hd.integrableOn (s := H))
      (Eventually.of_forall hn) (Eventually.of_forall fun _ h => hsub h)

/-- The right endpoint belongs to the earlier band, even when the next
start is exactly one unit later. -/
private theorem bands_disjoint
    {s : ℕ → ℝ} (hstep : ∀ i, s i + 1 ≤ s (i+1))
    {i j : ℕ} (hne : i ≠ j) :
    Disjoint (Ioc (s i) (s i+1)) (Ioc (s j) (s j+1)) := by
  have mono : Monotone s := monotone_nat_of_le_succ fun k =>
    (le_add_of_nonneg_right zero_le_one).trans (hstep k)
  have ordered (a b : ℕ) (hab : a < b) :
      Disjoint (Ioc (s a) (s a+1)) (Ioc (s b) (s b+1)) := by
    have hgap : s a + 1 ≤ s b := (hstep a).trans (mono (Nat.succ_le_of_lt hab))
    apply Set.disjoint_left.mpr
    intro t ha hb
    exact (not_lt_of_ge (ha.2.trans hgap)) hb.1
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

/-- Sum over an arbitrary finite subfamily. The total integral on the
half-line is charged just once, even if the subfamily has large gaps. -/
private theorem finite_bands
    {r : ℝ} {V : ℝ → ℝ} (hi : IntegrableOn V (Ioi r) volume)
    (hn : ∀ t, 0 ≤ V t)
    (s : ℕ → ℝ) (hs : r ≤ s 0) (hstep : ∀ i, s i + 1 ≤ s (i+1))
    (F : Finset ℕ) :
    (∑ i ∈ F, ∫ t in Ioc (s i) (s i+1), V t) ≤
      ∫ t in Ioi r, V t := by
  let J := fun i => Ioc (s i) (s i+1)
  have mono : Monotone s := monotone_nat_of_le_succ fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (hstep i)
  have hJ (i : ℕ) : J i ⊆ Ioi r := by
    intro t ht
    exact lt_of_le_of_lt (hs.trans (mono (Nat.zero_le i))) ht.1
  have hsub : (⋃ i ∈ F, J i) ⊆ Ioi r := by
    intro t ht
    obtain ⟨i, hiF⟩ := Set.mem_iUnion.mp ht
    obtain ⟨_, hit⟩ := Set.mem_iUnion.mp hiF
    exact hJ i hit
  have hdis : Set.Pairwise (↑F) (Disjoint on J) := by
    intro i _ j _ hij
    exact bands_disjoint hstep hij
  have hmeas : ∀ i ∈ F, MeasurableSet (J i) := fun _ _ => measurableSet_Ioc
  have hint : ∀ i ∈ F, IntegrableOn V (J i) volume :=
    fun i _ => hi.mono_set (hJ i)
  calc
    _ = ∫ t in ⋃ i ∈ F, J i, V t :=
      (integral_biUnion_finset F hmeas hdis hint).symm
    _ ≤ ∫ t in Ioi r, V t :=
      setIntegral_mono_set hi (Eventually.of_forall hn)
        (Eventually.of_forall fun _ h => hsub h)

/-- A finite bound on every subfamily gives an unconditional series.
There is no assumption that the intervals cover the entire half-line. -/
private theorem series_of_bands
    {r L : ℝ} {V : ℝ → ℝ} (hi : IntegrableOn V (Ioi r) volume)
    (hn : ∀ t, 0 ≤ V t) (hL : (∫ t in Ioi r, V t) ≤ 2 * L)
    (s : ℕ → ℝ) (hs : r ≤ s 0) (hstep : ∀ i, s i + 1 ≤ s (i+1)) :
    let v := fun i => ∫ t in Ioc (s i) (s i+1), V t
    (∀ F : Finset ℕ, ∑ i ∈ F, v i ≤ 2 * L) ∧
      Summable v ∧ (∑' i, v i) ≤ 2 * L := by
  intro v
  have hv : 0 ≤ v := fun _ => integral_nonneg hn
  have hb : ∀ F : Finset ℕ, ∑ i ∈ F, v i ≤ 2 * L :=
    fun F => (finite_bands hi hn s hs hstep F).trans hL
  exact ⟨hb, summable_of_sum_le hv hb, Real.tsum_le_of_sum_le hv hb⟩

/-- The physical height tail controls both time marginals and all
separated band costs, including every suffix at its own physical cut. -/
theorem the_actual_two_ended_energy_bounds_every_sum_of_separated_bands :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ e x, actualCompletedHeight disk (c e x).val.val = x.2.val) ∧
    (∀ e (t : ℝ), 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c e (endTimeCylinder K e (t,y))).val.val = t) ∧
    ∀ d : NativeP S → ℝ, (∀ q, 0 ≤ d q) → Integrable d S.measure →
      let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        (∀ e, IntegrableOn (D e) (Ioi r) volume ∧
          (∀ t, 0 ≤ D e t) ∧ 0 ≤ (∫ t in Ioi r, D e t) ∧
          (∫ t in Ioi r, D e t) ≤ L) ∧
        ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
          (∀ F : Finset ℕ, ∑ i ∈ F, cost (s i) ≤ 2 * L) ∧
          Summable (fun i => cost (s i)) ∧ (∑' i, cost (s i)) ≤ 2 * L ∧
          ∀ n : ℕ,
            let Lₙ := ∫ q in {q : NativeP S | s n ≤ actualCompletedHeight disk q.val},
              d q ∂S.measure
            (∀ F : Finset ℕ, ∑ i ∈ F, cost (s (n+i)) ≤ 2 * Lₙ) ∧
            Summable (fun i => cost (s (n+i))) ∧
            (∑' i, cost (s (n+i))) ≤ 2 * Lₙ := by
  intro K disk ν omega S c hc
  letI : MeasurableSpace (NativeP S) := borel _
  obtain ⟨_, hpoints, hheight, hread⟩ :=
    the_same_height_tail_bounds_every_uncut_time_band S c hc
  refine ⟨hpoints, hheight, ?_⟩
  intro d hn hd ρ D cost
  have hρ := (hread d hn hd).1
  let tail := fun b : ℝ =>
    ∫ q in {q : NativeP S | b ≤ actualCompletedHeight disk q.val}, d q ∂S.measure
  have side (b : ℝ) (hb : 2 ≤ b) (e : Bool) :=
    half_line S e (c e) (hc e) (hheight e) d hn hd (hρ e) b hb
  let V := fun t => D false t + D true t
  have both (b : ℝ) (hb : 2 ≤ b) :
      IntegrableOn V (Ioi b) volume ∧ (∀ t, 0 ≤ V t) ∧
      (∫ t in Ioi b, V t) ≤ 2 * tail b := by
    obtain ⟨hf, hfn, _, hfb⟩ := side b hb false
    obtain ⟨ht, htn, _, htb⟩ := side b hb true
    refine ⟨hf.add ht, fun t => add_nonneg (hfn t) (htn t), ?_⟩
    calc
      _ = (∫ t in Ioi b, D false t) + (∫ t in Ioi b, D true t) :=
        integral_add hf ht
      _ ≤ tail b + tail b := add_le_add hfb htb
      _ = _ := (two_mul _).symm
  intro r hr H L
  refine ⟨side r hr, ?_⟩
  intro s hs hstep
  obtain ⟨hi, hV, hbound⟩ := both r hr
  obtain ⟨hfinite, hseries, hsum⟩ := series_of_bands hi hV hbound s hs hstep
  refine ⟨hfinite, hseries, hsum, ?_⟩
  intro n Lₙ
  have mono : Monotone s := monotone_nat_of_le_succ fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (hstep i)
  have hcut := hr.trans (hs.trans (mono (Nat.zero_le n)))
  obtain ⟨hi', hV', hbound'⟩ := both (s n) hcut
  let u := fun i : ℕ => s (n+i)
  have hu : s n ≤ u 0 := by simp [u]
  have hstep' : ∀ i, u i + 1 ≤ u (i+1) := by
    intro i
    simpa only [u, Nat.add_assoc] using hstep (n+i)
  exact series_of_bands hi' hV' hbound' u hu hstep'

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ e x, actualCompletedHeight disk (c e x).val.val = x.2.val) ∧
    (∀ e (t : ℝ), 1 < t → ∀ y : EndBase K e,
      actualCompletedHeight disk (c e (endTimeCylinder K e (t,y))).val.val = t) ∧
    ∀ d : NativeP S → ℝ, (∀ q, 0 ≤ d q) → Integrable d S.measure →
      let ρ := fun e (x : ℝ × EndBase K e) => d (c e (endTimeCylinder K e x)).val
      let D := fun e (t : ℝ) => ∫ y, ρ e (t,y) ∂endBaseVolume K ν e
      let cost := fun s : ℝ => ∫ z in Ioc s (s+1), D false z + D true z
      ∀ r : ℝ, 2 ≤ r →
        let H := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
        let L := ∫ q in H, d q ∂S.measure
        (∀ e, IntegrableOn (D e) (Ioi r) volume ∧
          (∀ t, 0 ≤ D e t) ∧ 0 ≤ (∫ t in Ioi r, D e t) ∧
          (∫ t in Ioi r, D e t) ≤ L) ∧
        ∀ s : ℕ → ℝ, r ≤ s 0 → (∀ i, s i + 1 ≤ s (i+1)) →
          (∀ F : Finset ℕ, ∑ i ∈ F, cost (s i) ≤ 2 * L) ∧
          Summable (fun i => cost (s i)) ∧ (∑' i, cost (s i)) ≤ 2 * L ∧
          ∀ n : ℕ,
            let Lₙ := ∫ q in {q : NativeP S | s n ≤ actualCompletedHeight disk q.val},
              d q ∂S.measure
            (∀ F : Finset ℕ, ∑ i ∈ F, cost (s (n+i)) ≤ 2 * Lₙ) ∧
            Summable (fun i => cost (s (n+i))) ∧
            (∑' i, cost (s (n+i))) ≤ 2 * Lₙ := the_actual_two_ended_energy_bounds_every_sum_of_separated_bands.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoEndedEnergyBoundsEverySumOfSeparatedBands

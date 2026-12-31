import KnotHolonomy.ProofExecution20261113.OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalTheChosenOneSidedUnitStripHasItsOwnActualPhysicalCutoffWithAllNativeJets

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBadPointSurvivesEveryFurtherLocalCauchyExtraction

universe u

/-- Positivity lets a finite cover overestimate the mass, even when its pieces overlap. -/
private theorem finiteCoverBound
    {P X ι : Type*} [MeasurableSpace P] {μ : Measure P}
    {f : P → ℝ} (hf : Integrable f μ) (hpos : ∀ p, 0 ≤ f p)
    (projMap : P → X) (C : Set X) (hC : MeasurableSet (projMap ⁻¹' C))
    (O : ι → Set X) (hO : ∀ i, MeasurableSet (projMap ⁻¹' O i))
    (I : Finset ι) (hc : C ⊆ ⋃ i ∈ I, O i) :
    (∫ p in projMap ⁻¹' C, f p ∂μ) ≤ ∑ i ∈ I, ∫ p in projMap ⁻¹' O i, f p ∂μ := by
  classical
  let g := fun i => (projMap ⁻¹' O i).indicator f
  have gi (i : ι) : Integrable (g i) μ :=
    hf.indicator (hO i)
  have gp (p : P) (i : ι) : 0 ≤ g i p := by
    by_cases h : p ∈ projMap ⁻¹' O i
    · unfold g
      rw [Set.indicator_of_mem h]
      exact hpos p
    · exact le_of_eq (Set.indicator_of_notMem h f).symm
  have bound : (projMap ⁻¹' C).indicator f ≤ fun p => ∑ i ∈ I, g i p := by
    intro p
    by_cases h : p ∈ projMap ⁻¹' C
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc (show projMap p ∈ C from h))
      obtain ⟨hiI, hpi⟩ := Set.mem_iUnion.mp hi
      have hpi' : p ∈ projMap ⁻¹' O i := hpi
      calc
        _ = f p := Set.indicator_of_mem h f
        _ = g i p := (Set.indicator_of_mem hpi' f).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i => g i p)
          (fun j _ => gp p j) hiI
    · exact (le_of_eq (Set.indicator_of_notMem h f)).trans
        (Finset.sum_nonneg fun i _ => gp p i)
  calc
    _ = ∫ p, (projMap ⁻¹' C).indicator f p ∂μ := (integral_indicator hC).symm
    _ ≤ ∫ p, ∑ i ∈ I, g i p ∂μ :=
      integral_mono (hf.indicator hC)
        (integrable_finsetSum I fun i _ => gi i) bound
    _ = ∑ i ∈ I, ∫ p, g i p ∂μ :=
      integral_finsetSum I fun i _ => gi i
    _ = _ := Finset.sum_congr rfl fun i _ => integral_indicator (hO i)

/-- If a compact set carries diverging mass then at least one of its points
has no neighbourhood on which all sufficiently late masses are bounded. -/
private theorem unboundedPoint
    {P X : Type*} [MeasurableSpace P] [TopologicalSpace X]
    {μ : Measure P} (projMap : P → X)
    (hprojMap : ∀ O, IsOpen O → MeasurableSet (projMap ⁻¹' O))
    (C : Set X) (hc : IsCompact C) (hC : MeasurableSet (projMap ⁻¹' C))
    (f : ℕ → P → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hp : ∀ n p, 0 ≤ f n p)
    (hd : Tendsto (fun n => ∫ p in projMap ⁻¹' C, f n p ∂μ) atTop atTop) :
    ∃ x ∈ C, ∀ O : Set X, IsOpen O → x ∈ O →
      ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < ∫ p in projMap ⁻¹' O, f n p ∂μ := by
  classical
  by_contra hn
  have localBound (x : C) :
      ∃ (O : Set X) (B : ℝ) (N : ℕ), IsOpen O ∧ x.val ∈ O ∧
        ∀ n ≥ N, (∫ p in projMap ⁻¹' O, f n p ∂μ) ≤ B := by
    by_contra hb
    apply hn
    refine ⟨x.val, x.property, ?_⟩
    intro O ho hx B N
    by_contra h
    exact hb ⟨O, B, N, ho, hx, fun n hn' =>
      le_of_not_gt fun hgt => h ⟨n, hn', hgt⟩⟩
  choose O B N h using localBound
  have cover : C ⊆ ⋃ x : C, O x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (h ⟨x, hx⟩).2.1⟩
  obtain ⟨I, hi⟩ := hc.elim_finite_subcover O (fun x => (h x).1) cover
  have late : ∀ᶠ n : ℕ in atTop, (∑ x ∈ I, B x) <
      ∫ p in projMap ⁻¹' C, f n p ∂μ :=
    hd.eventually (eventually_gt_atTop _)
  obtain ⟨n, hgt, hn'⟩ := (late.and (eventually_ge_atTop (I.sup N))).exists
  apply hgt.not_ge
  refine (finiteCoverBound (hf n) (hp n) projMap C hC O
    (fun x => hprojMap _ (h x).1) I hi).trans ?_
  exact Finset.sum_le_sum fun x hx =>
    (h x).2.2 n ((Finset.le_sup (f := N) hx).trans hn')

/-- Each row of the array of tests succeeds arbitrarily far down the sequence.
Use its own lower index at every step, including the first one. -/
private theorem increasingSelection
    (test : ℕ → ℕ → Prop) (h : ∀ m r, ∃ n ≥ r, test m n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, test m (σ m) := by
  choose pick hp using h
  let σ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (pick 0 0) (fun m n => pick (m+1) (n+1))
  have hstep (m : ℕ) : σ (m+1) = pick (m+1) (σ m+1) := rfl
  refine ⟨σ, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro m
    rw [hstep]
    exact (hp (m+1) (σ m+1)).1
  · intro m
    cases m with
    | zero => exact (hp 0 0).2
    | succ m =>
      rw [hstep]
      exact (hp (m+1) (σ m+1)).2

/-- Take one subsequence for the point before choosing any of the target
sets. Only the basis sets need to be open. -/
private theorem concentrateAt
    {P X : Type*} [MeasurableSpace P] [TopologicalSpace X]
    [FirstCountableTopology X]
    {μ : Measure P} (projMap : P → X) (x : X)
    (f : ℕ → P → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hp : ∀ n p, 0 ≤ f n p)
    (hx : ∀ O : Set X, IsOpen O → x ∈ O →
      ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < ∫ p in projMap ⁻¹' O, f n p ∂μ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ Z : Set X, x ∈ interior Z →
      Tendsto (fun n => ∫ p in projMap ⁻¹' Z, f (σ n) p ∂μ) atTop atTop := by
  obtain ⟨U, hu, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  let test := fun m n : ℕ => (m : ℝ) < ∫ p in projMap ⁻¹' U m, f n p ∂μ
  have ht (m r : ℕ) : ∃ n ≥ r, test m n :=
    hx (U m) (hu m).2 (hu m).1 m r
  obtain ⟨σ, hσ, htest⟩ := increasingSelection test ht
  refine ⟨σ, hσ, ?_⟩
  intro Z hz
  obtain ⟨i, hi⟩ := hb.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have sub (n : ℕ) (hn : i ≤ n) : projMap ⁻¹' U n ⊆ projMap ⁻¹' Z :=
    Set.preimage_mono (Set.Subset.trans (hb.2 hn) hi)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop i] with n hn
  apply (show (n : ℝ) < ∫ p in projMap ⁻¹' U n, f (σ n) p ∂μ from htest n).le.trans
  exact setIntegral_mono_set (hf (σ n)).integrableOn
    (Eventually.of_forall (hp (σ n))) (Eventually.of_forall fun _ h => sub n hn h)

/-- The original strip can omit some of the compact set, for example its
upper boundary. The extracted point can be anywhere on the compact set. -/
private theorem compactConcentration
    {P X : Type*} [MeasurableSpace P] [TopologicalSpace X]
    [T2Space X] [FirstCountableTopology X]
    {μ : Measure P} (projMap : P → X)
    (hprojMap : ∀ O, IsOpen O → MeasurableSet (projMap ⁻¹' O))
    (W : Set P) (C : Set X) (hc : IsCompact C)
    (hw : W ⊆ projMap ⁻¹' C)
    (f : ℕ → P → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hp : ∀ n p, 0 ≤ f n p)
    (hd : Tendsto (fun n => ∫ p in W, f n p ∂μ) atTop atTop) :
    ∃ x ∈ C, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ Z : Set X, x ∈ interior Z →
        Tendsto (fun n => ∫ p in projMap ⁻¹' Z, f (σ n) p ∂μ) atTop atTop := by
  have hC : MeasurableSet (projMap ⁻¹' C) := by
    have h := (hprojMap _ hc.isClosed.isOpen_compl).compl
    rwa [Set.preimage_compl, compl_compl] at h
  have div : Tendsto (fun n => ∫ p in projMap ⁻¹' C, f n p ∂μ) atTop atTop := by
    refine tendsto_atTop_mono ?_ hd
    intro n
    exact setIntegral_mono_set (hf n).integrableOn (Eventually.of_forall (hp n))
      (Eventually.of_forall fun _ h => hw h)
  obtain ⟨x, hx, hu⟩ := unboundedPoint projMap hprojMap C hc hC f hf hp div
  exact ⟨x, hx, concentrateAt projMap x f hf hp hu⟩

theorem one_bad_point_survives_every_further_local_cauchy_extraction :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    S.GeometryConditions → Measured S →
    ∀ (e : Bool) (v : ℕ → S.Configuration),
      Tendsto (fun n => ∫ p in W e 3 0, F (v n) p ∂μ) atTop atTop →
      ∃ (x : M) (σ : ℕ → ℕ),
        x ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ Z : Set M, x ∈ interior Z →
          Tendsto (fun n => ∫ p in (fun p : P => p.val) ⁻¹' Z,
            F (v (σ n)) p ∂μ) atTop atTop := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro M P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro μ h Emap W F hGeom hMeasured e v hd
  have energy := (one_real_end_and_one_uniform_plateau_preserve_the_whole_core_strip_and_control_every_native_slot
    S hGeom hMeasured).2.1
  have hi (n : ℕ) : Integrable (F (v n)) μ := (energy (v n)).1
  have hp (n : ℕ) (p : P) : 0 ≤ F (v n) p :=
    Finset.sum_nonneg fun j _ => sq_nonneg ‖(v n).val j p‖
  let projMap : P → M := fun p => p.val
  have hprojMap (O : Set M) (ho : IsOpen O) : MeasurableSet (projMap ⁻¹' O) :=
    (ho.preimage (show Continuous projMap from continuous_subtype_val)).measurableSet
  have he : Topology.IsOpenEmbedding (Emap e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  let C := {x : M | x ∈ Set.range (Emap e) ∧
    actualCompletedHeight disk x ∈ Set.Icc 3 4}
  have hc : IsCompact C := by
    let T := Set.Icc (3 : ℝ) 4
    let t : T → Completion.PositiveTime := fun s =>
      ⟨s.val, show 0 < s.val from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) s.property.1⟩
    have ht : Continuous t :=
      continuous_subtype_val.subtype_mk _
    let q : UnitS3 × T → UnitS3 × Completion.PositiveTime :=
      fun z => (z.1, t z.2)
    have hq : Continuous q :=
      continuous_fst.prodMk (ht.comp continuous_snd)
    have hr : C = Set.range (Emap e ∘ q) := by
      ext x
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        have hm : z.2.val ∈ T := by
          change actualCompletedHeight disk (ASDGeometry.openEndMap e z) ∈ T at hz
          rwa [actualCompletedHeight_openEnd] at hz
        exact ⟨(z.1, ⟨z.2.val, hm⟩), rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨⟨q z, rfl⟩, ?_⟩
        change actualCompletedHeight disk (ASDGeometry.openEndMap e (q z)) ∈ T
        rw [actualCompletedHeight_openEnd]
        exact z.2.property
    rw [hr]
    let _ : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range (he.continuous.comp hq)
  have hw : W e 3 0 ⊆ projMap ⁻¹' C := by
    intro p hmem
    obtain ⟨hs, hl, hu⟩ := hmem
    have hl' : (3 : ℝ) ≤ h p := by norm_num at hl; exact hl
    have hu' : h p < (4 : ℝ) := by norm_num at hu; exact hu
    exact ⟨hs, hl', hu'.le⟩
  obtain ⟨x, hx, σ, hσ, hz⟩ :=
    compactConcentration projMap hprojMap (W e 3 0) C hc hw (fun n => F (v n)) hi hp hd
  exact ⟨x, σ, hx.1, hx.2, hσ, hz⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let μ := S.measure
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let F := fun (z : S.Configuration) (p : P) => ∑ j, ‖z.val j p‖ ^ 2
    S.GeometryConditions → Measured S →
    ∀ (e : Bool) (v : ℕ → S.Configuration),
      Tendsto (fun n => ∫ p in W e 3 0, F (v n) p ∂μ) atTop atTop →
      ∃ (x : M) (σ : ℕ → ℕ),
        x ∈ Set.range (Emap e) ∧ actualCompletedHeight disk x ∈ Set.Icc 3 4 ∧
        StrictMono σ ∧
        ∀ Z : Set M, x ∈ interior Z →
          Tendsto (fun n => ∫ p in (fun p : P => p.val) ⁻¹' Z,
            F (v (σ n)) p ∂μ) atTop atTop := one_bad_point_survives_every_further_local_cauchy_extraction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBadPointSurvivesEveryFurtherLocalCauchyExtraction

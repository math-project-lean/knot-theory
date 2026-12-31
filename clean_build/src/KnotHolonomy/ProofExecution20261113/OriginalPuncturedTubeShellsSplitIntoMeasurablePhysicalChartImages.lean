import KnotHolonomy.ProofExecution20261113.OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential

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

open scoped Classical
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

open MeasureTheory
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalCountableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedTubeShellsSplitIntoMeasurablePhysicalChartImages

variable {K : Representative} {d : ImmersedDisk K}

/-- The upper boundary of the radial interval is included. -/
private theorem measurableCylinder
    (B : Set (Model 2)) (hb : MeasurableSet B) (R : ℝ) :
    MeasurableSet {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R} := by
  have hc (i : Fin 4) : Continuous (fun z : Model 4 => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hp : Continuous baseCoordinates := by
    unfold baseCoordinates
    exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)
  have hr : Continuous normalRadius := by
    unfold normalRadius
    exact Real.continuous_sqrt.comp (((hc 2).pow 2).add ((hc 3).pow 2))
  exact (hb.preimage hp.measurable).inter
    ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) R)).preimage hr.measurable)

/-- Recover the closed upper endpoint using all strictly larger open
tests. This characterization is independent of the chosen extension
of the radius outside the tube. -/
private theorem closedUpperEndpoint
    {X Y : Type*} (ι : X → Y) (Ω : Set Y) (O : ℝ → Set Y)
    (r : Y → ℝ) (R : ℝ) (hR : 0 < R)
    (htest : ∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ r y < a))
    (hpos : ∀ q : X, ι q ∈ Ω → 0 < r (ι q)) :
    {q : X | ι q ∈ Ω ∧ 0 < r (ι q) ∧ r (ι q) ≤ R} =
      (ι ⁻¹' Ω) ∩ ⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a := by
  ext q
  simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  constructor
  · rintro ⟨hq, _, hle⟩
    refine ⟨hq, ?_⟩
    intro a ha
    exact (htest _ hq a (hR.trans ha)).mpr (hle.trans_lt ha)
  · rintro ⟨hq, hmem⟩
    refine ⟨hq, hpos q hq, ?_⟩
    by_contra! h
    exact lt_irrefl _ ((htest _ hq _ (hR.trans h)).mp (hmem _ h))

/-- Restriction of a disjoint partition by a shell. Its measurability
will come from the individual physical chart images. -/
private theorem restrictPartition
    {X Y : Type*} [MeasurableSpace X] (ι : X → Y) (Ω : Set Y)
    (U : ℕ → Set Y) (hcov : (⋃ n, disjointed U n) = Ω)
    (S : Set X) (hs : MapsTo ι S Ω)
    (F : ℕ → Set X) (hf : ∀ n, F n = (ι ⁻¹' disjointed U n) ∩ S)
    (hm : ∀ n, MeasurableSet (F n)) :
    MeasurableSet S ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (⋃ n, F n) = S ∧
    ∀ μ : Measure X, Pairwise (fun i j => AEDisjoint μ (F i) (F j)) ∧
      (⋃ n, F n) =ᵐ[μ] S := by
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    rw [hf i, hf j]
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (disjoint_disjointed U hij) hi.1 hj.1
  have he : (⋃ n, F n) = S := by
    apply Set.Subset.antisymm
    · refine iUnion_subset fun n => ?_
      rw [hf n]
      exact inter_subset_right
    · intro q hq
      have h := hs hq
      rw [← hcov] at h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n, by rw [hf n]; exact ⟨hn, hq⟩⟩
  refine ⟨he ▸ MeasurableSet.iUnion hm, hd, he, ?_⟩
  intro μ
  exact ⟨fun _ _ hij => Disjoint.aedisjoint (hd hij), Filter.EventuallyEq.of_eq he⟩

/-- Read the base and radius together on one piece. The fallback value
never participates, even if it belongs to the chosen physical piece. -/
private theorem onePhysicalPiece
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (W B : Set (Model 2)) (s R : ℝ) (P : Completion.Ambient d → Completion.Ambient d)
    (L : Model 2 → Completion.Ambient d) (R₀ : Completion.Ambient d → ℝ)
    (Ω J : Set (Completion.Ambient d))
    (hb : B ⊆ W) (hm : MeasurableSet B)
    (hr : R < s / 2)
    (hsrc : C.chart.source = {w | baseCoordinates w ∈ W ∧ normalRadius w < s / 2})
    (hj : J ⊆ C.chart.target) (ht : C.chart.target ⊆ Ω)
    (hbase : ∀ z ∈ C.chart.source, C.chart z ∈ J ↔ baseCoordinates z ∈ B)
    (hread : ∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z))
    (hrad : ∀ z ∈ C.chart.source, R₀ (C.chart z) = normalRadius z)
    (q₀ : ASDGeometry.Complement G) :
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel X
    let ι := fun q : X => q.val
    let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
    let F := (ι ⁻¹' J) ∩ S
    let H := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → X := fun z =>
      if h : z ∈ H then normalChartPoint G C z h.1 h.2 else q₀
    let σ := fun q : X => C.chart.symm (ι q)
    let A := {z : Model 4 | baseCoordinates z ∈ B ∧
      0 < normalRadius z ∧ normalRadius z ≤ R}
    MeasurableSet F ∧
    MeasurableSet A ∧ A ⊆ H ∧ τ '' A = F ∧ σ '' F = A ∧
    InjOn τ A ∧ InjOn σ F ∧ LeftInvOn σ τ A ∧ LeftInvOn τ σ F ∧
    (∀ z ∈ A, ι (τ z) = C.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
      P (ι (τ z)) = L (baseCoordinates z)) ∧
    ∀ q ∈ F, σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
      P (ι q) = L (baseCoordinates (σ q)) := by
  intro X
  let _ : MeasurableSpace X := borel X
  intro ι S F H τ σ A
  obtain ⟨_, _, _, _, hinj, hinv, _, _, hleft, hright, heval, _, _, _, _, hmeas⟩ :=
    the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential G C q₀
  have hA : MeasurableSet A := measurableCylinder B hm R
  have hsub : A ⊆ H := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [hsrc]
      exact ⟨hb hz.1, hz.2.2.trans_lt hr⟩
    · rintro ⟨h₂, h₃⟩
      have hzero : normalRadius z = 0 := by simp [normalRadius, h₂, h₃]
      exact hz.2.1.ne' hzero
  have hval (z : Model 4) (hz : z ∈ A) :
      ι (τ z) = C.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
      P (ι (τ z)) = L (baseCoordinates z) := by
    have he : τ z = normalChartPoint G C z (hsub hz).1 (hsub hz).2 := heval z (hsub hz)
    have he' : ι (τ z) = C.chart z := by
      exact congrArg ι he
    exact ⟨he', by rw [he', hrad z (hsub hz).1], by rw [he', hread z (hsub hz).1]⟩
  have hfor : MapsTo τ A F := by
    intro z hz
    have hv := hval z hz
    have hmem := (hbase z (hsub hz).1).mpr hz.1
    change ι (τ z) ∈ J ∧ ι (τ z) ∈ Ω ∧ 0 < R₀ (ι (τ z)) ∧ R₀ (ι (τ z)) ≤ R
    rw [hv.2.1, hv.1]
    exact ⟨hmem, ht (hj hmem), hz.2⟩
  have hback (q : X) (hq : q ∈ F) :
      σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
      P (ι q) = L (baseCoordinates (σ q)) := by
    have hq' : ι q ∈ C.chart.target := hj hq.1
    have hz : σ q ∈ C.chart.source := C.chart.map_target hq'
    have he : C.chart (σ q) = ι q := C.chart.right_inv hq'
    have hr' := hrad (σ q) hz
    have hp := hread (σ q) hz
    have hiff := hbase (σ q) hz
    rw [he] at hr' hp hiff
    refine ⟨⟨hiff.mp hq.1, ?_⟩, hr', hp⟩
    rw [← hr']
    exact hq.2.2
  have hright' : LeftInvOn τ σ F := fun _ hq => hright (hj hq.1)
  have him : τ '' A = F := by
    apply Set.Subset.antisymm
    · exact hfor.image_subset
    · intro q hq
      exact ⟨σ q, (hback q hq).1, hright' hq⟩
  obtain ⟨hmF, _, himσ⟩ := hmeas.1 A hsub hA
  change MeasurableSet (τ '' A) at hmF
  change σ '' (τ '' A) = A at himσ
  rw [him] at hmF himσ
  exact ⟨hmF, hA, hsub, him, himσ, hinj.mono hsub,
    hinv.mono (fun _ hq => hj hq.1), fun _ hz => hleft (hsub hz),
    hright', hval, hback⟩

theorem puncturedTubeShellsSplitIntoMeasurablePhysicalChartImages :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  let ι := fun q : X => q.val
  ∃ e : ℕ → Completion.Surface d,
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    (∀ n, MeasurableSet (B n)) ∧
    (∀ n, surfaceChart d (e n) '' B n = disjointed T n) ∧
    (∀ n, L₀ (e n) '' B n = disjointed V n) ∧
    ∃ R₀ : M → ℝ,
      ContinuousOn R₀ Ω ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
      (∀ q : X, ι q ∈ Ω → 0 < R₀ (ι q)) ∧
      ∀ R : ℝ, 0 < R → R < s / 2 →
      let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
      let F := fun n => (ι ⁻¹' disjointed U n) ∩ S
      MeasurableSet S ∧
      S = (ι ⁻¹' Ω) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
      (∀ n, MeasurableSet (F n)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (⋃ n, F n) = S ∧
      (∀ μ : Measure X, Pairwise (fun i j => AEDisjoint μ (F i) (F j)) ∧
        (⋃ n, F n) =ᵐ[μ] S) ∧
      (∀ n, F n = S ∩ (P ∘ ι) ⁻¹' disjointed V n) ∧
      ∀ (q₀ : X) (n : ℕ),
        let C := D' (e n)
        let H := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
        let τ : Model 4 → X := fun z =>
          if h : z ∈ H then normalChartPoint G C z h.1 h.2 else q₀
        let σ := fun q : X => C.chart.symm (ι q)
        let A := {z : Model 4 | baseCoordinates z ∈ B n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        MeasurableSet A ∧ A ⊆ H ∧ τ '' A = F n ∧ σ '' F n = A ∧
        InjOn τ A ∧ InjOn σ (F n) ∧ LeftInvOn σ τ A ∧ LeftInvOn τ σ (F n) ∧
        (∀ z ∈ A, ι (τ z) = C.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
          P (ι (τ z)) = L₀ (e n) (baseCoordinates z)) ∧
        ∀ q ∈ F n, σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
          P (ι q) = L₀ (e n) (baseCoordinates (σ q)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  intro M D' W s P O L₀ Ω hs hopen hW hid hL hsrc hread X
  let _ : MeasurableSpace X := borel X
  intro ι
  obtain ⟨e, ht, hcov, _, _, _, hu, hv, _, _, _, hproj, _, htrace, _, _, _,
    hm, _, _, hrest⟩ :=
    countableTubeChartsPartitionBothTheSurfaceAndItsNormalFibers
      G D' W s P O L₀ hs hopen hW hid hL hsrc hread
  let U := fun n => (D' (e n)).chart.target
  let V := fun n => L₀ (e n) '' W (e n)
  let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
  have hsurf : range (Completion.surfaceMap d) ⊆ Ω := by
    intro y hy
    have hy' : y ∈ ⋃ n, disjointed V n := by
      rw [show (⋃ n, disjointed V n) = range (Completion.surfaceMap d) from hv]
      exact hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy'
    have htr : disjointed U n ∩ range (Completion.surfaceMap d) = disjointed V n :=
      htrace n
    rw [← htr] at hn
    exact mem_iUnion.mpr ⟨e n, disjointed_subset U n hn.1⟩
  obtain ⟨_, R₀, hc, _, _, htest, hradius, _, _, hpos, _⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc
      (fun t w hw => (hread t w hw).2)
  refine ⟨e, ht, hcov, hu, hv, hm, fun n => (hrest n).2.2.1,
    fun n => (hrest n).2.2.2.1, R₀, hc, hradius, htest, hpos, ?_⟩
  intro R hR hr S F
  have hpiece (q₀ : X) (n : ℕ) :=
    onePhysicalPiece G (D' (e n)) (W (e n)) (B n) s R P (L₀ (e n)) R₀
      Ω (disjointed U n) (hrest n).1 (hm n) hr (hsrc (e n))
      (disjointed_subset U n) (subset_iUnion (fun t => (D' t).chart.target) (e n))
      (hrest n).2.2.2.2.2.2 (fun z hz => (hread (e n) z hz).1)
      (hradius (e n)) q₀
  have hmeas (n : ℕ) : MeasurableSet (F n) := by
    by_cases h : (F n).Nonempty
    · obtain ⟨q, _⟩ := h
      exact (hpiece q n).1
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact MeasurableSet.empty
  obtain ⟨hshell, hd, he, hae⟩ :=
    restrictPartition ι Ω U hu S (fun _ hq => hq.1) F (fun _ => rfl) hmeas
  have hlevels := closedUpperEndpoint ι Ω O R₀ R hR htest hpos
  refine ⟨hshell, hlevels, hmeas, hd, he, hae, ?_, fun q₀ n => (hpiece q₀ n).2⟩
  intro n
  ext q
  change (ι q ∈ disjointed U n ∧ q ∈ S) ↔ (q ∈ S ∧ P (ι q) ∈ disjointed V n)
  have hp : disjointed U n = Ω ∩ P ⁻¹' disjointed V n := hproj n
  rw [hp]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, IsOpen (W t)) →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let X := ASDGeometry.Complement G
  letI : MeasurableSpace X := borel X
  let ι := fun q : X => q.val
  ∃ e : ℕ → Completion.Surface d,
    let T := fun n => surfaceChart d (e n) '' W (e n)
    let U := fun n => (D' (e n)).chart.target
    let V := fun n => L₀ (e n) '' W (e n)
    let B := fun n => W (e n) ∩ L₀ (e n) ⁻¹' disjointed V n
    (∀ n, IsOpen (T n)) ∧ (⋃ n, T n) = univ ∧
    (⋃ n, disjointed U n) = Ω ∧
    (⋃ n, disjointed V n) = range (Completion.surfaceMap d) ∧
    (∀ n, MeasurableSet (B n)) ∧
    (∀ n, surfaceChart d (e n) '' B n = disjointed T n) ∧
    (∀ n, L₀ (e n) '' B n = disjointed V n) ∧
    ∃ R₀ : M → ℝ,
      ContinuousOn R₀ Ω ∧
      (∀ t, ∀ z ∈ (D' t).chart.source, R₀ ((D' t).chart z) = normalRadius z) ∧
      (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
      (∀ q : X, ι q ∈ Ω → 0 < R₀ (ι q)) ∧
      ∀ R : ℝ, 0 < R → R < s / 2 →
      let S := {q : X | ι q ∈ Ω ∧ 0 < R₀ (ι q) ∧ R₀ (ι q) ≤ R}
      let F := fun n => (ι ⁻¹' disjointed U n) ∩ S
      MeasurableSet S ∧
      S = (ι ⁻¹' Ω) ∩ (⋂ a : ℝ, ⋂ (_ : R < a), ι ⁻¹' O a) ∧
      (∀ n, MeasurableSet (F n)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (⋃ n, F n) = S ∧
      (∀ μ : Measure X, Pairwise (fun i j => AEDisjoint μ (F i) (F j)) ∧
        (⋃ n, F n) =ᵐ[μ] S) ∧
      (∀ n, F n = S ∩ (P ∘ ι) ⁻¹' disjointed V n) ∧
      ∀ (q₀ : X) (n : ℕ),
        let C := D' (e n)
        let H := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
        let τ : Model 4 → X := fun z =>
          if h : z ∈ H then normalChartPoint G C z h.1 h.2 else q₀
        let σ := fun q : X => C.chart.symm (ι q)
        let A := {z : Model 4 | baseCoordinates z ∈ B n ∧
          0 < normalRadius z ∧ normalRadius z ≤ R}
        MeasurableSet A ∧ A ⊆ H ∧ τ '' A = F n ∧ σ '' F n = A ∧
        InjOn τ A ∧ InjOn σ (F n) ∧ LeftInvOn σ τ A ∧ LeftInvOn τ σ (F n) ∧
        (∀ z ∈ A, ι (τ z) = C.chart z ∧ R₀ (ι (τ z)) = normalRadius z ∧
          P (ι (τ z)) = L₀ (e n) (baseCoordinates z)) ∧
        ∀ q ∈ F n, σ q ∈ A ∧ R₀ (ι q) = normalRadius (σ q) ∧
          P (ι q) = L₀ (e n) (baseCoordinates (σ q)) := puncturedTubeShellsSplitIntoMeasurablePhysicalChartImages

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedTubeShellsSplitIntoMeasurablePhysicalChartImages

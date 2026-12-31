import KnotHolonomy.ProofExecution20261113.OriginalOnePriorCountableAtlasAlsoCarriesThePhysicalSelfDualProjectionAtEverySelectedLift
import KnotHolonomy.ProofExecution20261113.OriginalOneCountableCollectionOfNestedWindowsCarriesEveryFiniteCoverAndAllOfItsFixedColumns
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open KnotHolonomy.Dots.Development.SingularAnalysis

open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open private pick_images ordinary_image branched_image from KnotHolonomy.ProofExecution20261113.OriginalBeforeAnySequenceOneCountableAtlasOfTheTwoPhysicalTypesCoversEveryPossibleNormalizedWindowWithItsActualRows
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000000
set_option maxRecDepth 136000
set_option synthInstance.maxHeartbeats 4400000
set_option synthInstance.maxSize 6200
open OriginalOnePriorCountableAtlasAlsoCarriesThePhysicalSelfDualProjectionAtEverySelectedLift OriginalOneCountableCollectionOfNestedWindowsCarriesEveryFiniteCoverAndAllOfItsFixedColumns
open private injective_above_surface injective_near_off_axis_lift from
  KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts
set_option maxHeartbeats 727000000
set_option maxRecDepth 143000
set_option synthInstance.maxHeartbeats 5330000
set_option synthInstance.maxSize 6700

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFiniteCoversAndMarkedLiftsWithTheSameProjectionInputsUseOnePriorTimeCostTable

universe u

theorem all_later_compact_patches_and_marked_lifts_share_the_prior_table_for_any_admissible_time_estimate :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    ∀ hG : S.GeometryConditions,
    let witness := fun (i : I) (R : ℝ) =>
      ∃ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (s : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
        (D : ℕ → Fin 4 → Fin 4 → E4 → V),
        SameFullPhysicalInput S x F hG i R s g A D ∧ SameOriginalChartRows S x i R A
    let usable := fun (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) =>
      witness i R ∧
      0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
      α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
      MapsTo α B₂ (valid i)
    let isOrd := fun i : I => ∃ a : P, i = .inl a
    ∃ (ι : Type) (_ : Countable ι) (c : ι → I) (R₀ : ι → ℝ)
      (L₀ : ι → E4 ≃L[ℝ] E4) (t₀ : ι → ℝ) (α₀ : ι → E4 ≃ₜ E4),
      let q := fun j => proj (c j) ∘ α₀ j
      (∀ j, usable (c j) (R₀ j) (L₀ j) (t₀ j) (α₀ j) ∧
        ContDiff ℝ ∞ (α₀ j) ∧ ContinuousOn (q j) B₂ ∧
        (∀ U : Set E4, IsOpen U → U ⊆ B₂ → IsOpen (q j '' U)) ∧
        ∀ (x : ℕ → S.Configuration), (∃ R A, SameOriginalChartRows S x (c j) R A) →
          ∃ A, SameOriginalChartRows S x (c j) (R₀ j) A) ∧
      (∀ i R L t α, usable i R L t α →
        ∀ x ∈ B₂, ∃ j, (isOrd (c j) ↔ isOrd i) ∧ ∃ z ∈ B₂, q j z = proj i (α x)) ∧
      let H := ι × ℕ × ℕ
      ∀ {T : Type} [Countable T] (old : ℕ → ℕ → ℝ≥0)
        (reserve : (ℕ → Set E4) → Finset H → H → T → (ℕ → ℝ≥0) → Prop),
      ∃ (W : ℕ → Set E4) (cost : ℕ → ℕ → ℝ≥0),
        let large := fun j : H => W j.2.1
        let core := fun j : H => closure (W j.2.2)
        let good := fun j : H => closure (large j) ⊆ B₂ ∧ core j ⊆ large j
        (∀ d, IsOpen (W d) ∧ IsCompact (closure (W d))) ∧
        (∀ a, ∃ b, ∀ i, cost i b = old i a) ∧
        (∀ F j v, (∃ R, reserve W F j v R) → ∃ b, reserve W F j v (fun i => cost i b)) ∧
      ∀ (C : Set (Completion.Ambient disk)), IsCompact C →
      ∀ (adm : ι → Set E4 → Prop),
        (∀ p ∈ C, ∃ (i : ι) (z : E4) (V : Set E4),
          IsOpen V ∧ z ∈ V ∧ V ⊆ B₂ ∧ q i z = p ∧
          ∀ U : Set E4, IsOpen U → z ∈ U → closure U ⊆ V → adm i U) →
      ∀ (i₀ : ι) (z₀ : E4) (D : Set E4),
        IsOpen D → z₀ ∈ D → D ⊆ B₂ →
        (∀ U : Set E4, IsOpen U → z₀ ∈ U → closure U ⊆ D → adm i₀ U) →
        ∃ F : Finset H, (∀ j ∈ F, good j ∧ adm j.1 (large j)) ∧
          (∀ p ∈ C, ∃ j ∈ F, ∃ z ∈ interior (core j), q j.1 z = p) ∧
          ∃ j ∈ F, j.1 = i₀ ∧ z₀ ∈ interior (core j) ∧ closure (large j) ⊆ D := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj valid B₂ hG witness usable isOrd
  obtain ⟨ι, hι, c, R₀, L₀, t₀, α₀, hall, hmatch⟩ :=
    one_prior_countable_atlas_with_full_projection_witnesses_matches_every_full_physical_lift S hG
  let _ : Countable ι := hι
  refine ⟨ι, hι, c, R₀, L₀, t₀, α₀, ?_⟩
  intro q₀
  refine ⟨hall, hmatch, ?_⟩
  intro H T' hT old reserve
  let _ : Countable T' := hT
  obtain ⟨W, cost, hW, hold, slots, covers⟩ :=
    the_column_table_can_be_chosen_before_the_local_admissible_domains_in_every_countable_physical_atlas q₀ (fun _ => B₂) old reserve
  refine ⟨W, cost, ?_⟩
  intro large core good
  refine ⟨hW, hold, slots, ?_⟩
  intro K hK adm hadm i₀ z₀ D hD hzD hDB hmark
  have hopen (i : ι) (U : Set E4) (ho : IsOpen U) (hu : U ⊆ B₂)
      (z : E4) (hz : z ∈ U) : q₀ i z ∈ interior (q₀ i '' U) := by
    have him : IsOpen (q₀ i '' U) := (hall i).2.2.2.1 U ho hu
    rw [him.interior_eq]
    exact ⟨z, hz, rfl⟩
  obtain ⟨F, hF, hcover⟩ := covers K hK adm (by
    intro p hp
    obtain ⟨i, z, V, ho, hz, hv, he, hu⟩ := hadm p hp
    refine ⟨i, z, V, ho, hz, hv, he, ?_, hu⟩
    intro U hU hzU hUV
    rw [← he]
    exact hopen i U hU (hUV.trans hv) z hzU)
  have local_fiber (i : I) (z : E4) (hz : z ∈ valid i) :
      ∃ U : Set E4, IsOpen U ∧ z ∈ U ∧
        ∀ w ∈ U, w ∈ valid i → proj i w = proj i z → w = z := by
    cases i with
    | inl a =>
      refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      intro w _ hw he
      have hinv : (χ a).symm w = (χ a).symm z := Subtype.ext he
      exact ((χ a).right_inv hw).symm.trans
        ((congrArg (χ a) hinv).trans ((χ a).right_inv hz))
    | inr s =>
      by_cases haxis : proj (.inr s) z ∈ range (Completion.surfaceMap disk)
      · refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
        intro w _ hw he
        have hwaxis : proj (.inr s) w ∈ range (Completion.surfaceMap disk) := he.symm ▸ haxis
        exact injective_above_surface G ν (C s).chart ⟨hw, hwaxis⟩ ⟨hz, haxis⟩ he
      · have hoff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart := ⟨hz, haxis⟩
        obtain ⟨U, hU, hzU, hinj⟩ := injective_near_off_axis_lift S s z hoff
        exact ⟨U, hU, hzU, fun _ hw _ he => hinj hw hzU he⟩
  have hvalid : MapsTo (α₀ i₀) B₂ (valid (c i₀)) := (hall i₀).1.2.2.2.2
  obtain ⟨N, hN, hzN, hsingle⟩ := local_fiber (c i₀) (α₀ i₀ z₀) (hvalid (hDB hzD))
  let V₀ := (α₀ i₀) ⁻¹' N
  let marked := fun (i : ι) (U : Set E4) =>
    i = i₀ ∧ closure U ⊆ V₀ ∧ closure U ⊆ D ∧ adm i₀ U
  obtain ⟨F₀, hF₀, hcover₀⟩ := covers {q₀ i₀ z₀} isCompact_singleton marked (by
    intro p hp
    have he : p = q₀ i₀ z₀ := Set.mem_singleton_iff.mp hp
    subst p
    refine ⟨i₀, z₀, V₀ ∩ D, (hN.preimage (α₀ i₀).continuous).inter hD, ⟨hzN, hzD⟩,
      inter_subset_right.trans hDB, rfl, ?_, ?_⟩
    · intro U hU hzU hsub
      exact hopen i₀ U hU ((hsub.trans inter_subset_right).trans hDB) z₀ hzU
    · intro U hU hzU hsub
      have huD := hsub.trans inter_subset_right
      exact ⟨rfl, hsub.trans inter_subset_left, huD, hmark U hU hzU huD⟩)
  refine ⟨F ∪ F₀, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hf | hf
    · exact hF j hf
    · obtain ⟨hg, hi, _, _, ha⟩ := hF₀ j hf
      exact ⟨hg, show adm j.1 (large j) by rw [hi]; exact ha⟩
  · intro p hp
    obtain ⟨j, hj, hz⟩ := hcover p hp
    exact ⟨j, Finset.mem_union.mpr (Or.inl hj), hz⟩
  · obtain ⟨j, hj, w, hw, he⟩ := hcover₀ (q₀ i₀ z₀) (mem_singleton _)
    obtain ⟨hg, hi, hN', hD', _⟩ := hF₀ j hj
    have hwL : w ∈ closure (large j) := subset_closure (hg.2 (interior_subset hw))
    have he' : q₀ i₀ w = q₀ i₀ z₀ := by
      change q₀ j.1 w = q₀ i₀ z₀ at he
      rw [hi] at he
      exact he
    have hwz : w = z₀ :=
      (α₀ i₀).injective (hsingle (α₀ i₀ w) (hN' hwL) (hvalid (hDB (hD' hwL))) he')
    exact ⟨j, Finset.mem_union.mpr (Or.inr hj), hi, hwz ▸ hw, hD'⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllFiniteCoversAndMarkedLiftsWithTheSameProjectionInputsUseOnePriorTimeCostTable

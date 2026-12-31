import KnotHolonomy.ProofExecution20261113.OriginalCompactLiftsSupplyTheWholeTargetWindowOverTheSamePhysicalCut
import KnotHolonomy.ProofExecution20261113.OriginalRawAndNormalizedMatricesShareTheSameSmoothOverlapTransport
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open Function Bundle Manifold
open scoped Manifold BigOperators InnerProductSpace EuclideanSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPointwiseLinearGermsGlueOnEveryPhysicalWindowIncludingItsAxis
open OriginalTheUncutUnitRowForcesSpecialUnitarityOnTheWholeChosenWindow

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalLiftGluesTheEntireTargetSequenceWithItsRecoveredCoefficients
open OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
open OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
open OriginalCompactLiftsSupplyTheWholeTargetWindowOverTheSamePhysicalCut
open OriginalRawAndNormalizedMatricesShareTheSameSmoothOverlapTransport
open OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput
open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
open OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
private abbrev rawWindowOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rawWindowOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalCenterReadingsSupplyRawGermsAndWholeLateTargetWindows

universe u

private theorem chartRowsAlong
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R : ℝ) (A : ℕ → Fin 4 → OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ASDAdjoint.AdjointModel) (σ : ℕ → ℕ)
    (h : SameOriginalChartRows S x i R A) :
    SameOriginalChartRows S (x ∘ σ) i R (A ∘ σ) := by
  cases i with
  | inl a =>
    obtain ⟨hR, hK, r, v, hv, hr, hconn, eA⟩ := h
    exact ⟨hR, hK, r, v ∘ σ, fun n => hv (σ n), hr, hconn,
      congrArg (fun u => u ∘ σ) eA⟩
  | inr a =>
    obtain ⟨hR, hctr, hK, hv⟩ := h
    exact ⟨hR, hctr, hK, fun n => hv (σ n)⟩

private theorem centered_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → ASDAdjoint.AdjointModel)
      (L : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X),
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      IsOpen O → 0 ∈ O → O ⊆ Metric.ball (0 : X) (1 / 8) →
      let q := proj i ∘ α
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      ∃ Z : Set M, IsOpen Z ∧ base i ∈ Z ∧
        (∀ D : Set M, IsOpen D → IsOpen (lifts D)) ∧
        ∀ K : Set M, IsCompact K → K ⊆ Z →
          IsCompact (lifts K) ∧ q '' lifts K = K ∧ lifts K ⊆ O := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj M X hG hν x i R A L t α O ha ht hα hball ho hz hsub q lifts
  have haxis : ∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0 := by
    intro s hs
    subst i
    exact ha.2.1
  have hvalid : Metric.closedBall (ctr i) R ⊆ valid i := by
    cases i with
    | inl a => exact fun _ h => (ha.2.1 h).1
    | inr s => exact ha.2.2.1
  obtain ⟨Z, hZ, _hc, hOpen, hcomp, _⟩ :=
    one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction
      S hG hν i L t R α O haxis hvalid ht hα hball ho hz hsub
  exact ⟨interior Z, isOpen_interior, hZ, hOpen,
    fun K hK hKZ => hcomp K hK (hKZ.trans interior_subset)⟩

private theorem quarter_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : Model 4) (1/4)
    S.GeometryConditions → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : Model 4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      ∃ f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel, ∀ n,
        (∀ j, ContinuousOn (f n j) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ j, f n j z = A₀ n j z := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C χ ctr e Q hG hν x i R A L t α A₀ ha ht hα hball
  obtain ⟨_r, _hr, reads⟩ :=
    each_chosen_affine_window_has_one_smooth_reference_and_the_actual_continuous_read_for_every_original_sample
      S hG hν x i R A L t α ha ht hα hball
  choose f hf using fun n => (reads n).2
  exact ⟨f, fun n => ⟨(hf n).1, (hf n).2.1⟩⟩

private theorem read_raw_after_public_transport
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (D : Set (Model 4)) (ho : IsOpen D) (hs : D ⊆ F.source)
    (hb : D ⊆ Metric.ball (0 : Model 4) 1)
    (hfb : F '' D ⊆ Metric.ball (0 : Model 4) 1)
    (Y : Model 4 → Matrix2) (hY : ∀ y ∈ F '' D, StrongWithRowsAt 3 y (fun _ => Y))
    (W : Model 4 → Matrix2 →L[ℝ] Matrix2) (hW : ContDiffOn ℝ ∞ W F.source) :
    ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ x => W x (Y (F x))) := by
  have hz (k : ℕ) (y : Model 4) (hy : y ∈ F '' D) :
      StrongWithRowsAt k y (fun _ _ => (0 : Matrix2)) :=
    (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      k y (hfb hy)).2.1 (fun _ => (0 : Matrix2)) univ isOpen_univ (mem_univ _) contDiffOn_const
  let I : Model 4 → Matrix2 →L[ℝ] Matrix2 := fun _ => ContinuousLinearMap.id ℝ Matrix2
  have hcomp : ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ x => Y (F x)) := by
    have hr := raw_and_normalized_matrices_share_the_same_smooth_overlap_transport
      F hF hi I contDiffOn_const D ho hs hb
      (fun _ _ => 0) (fun _ => contDiffOn_const) (fun _ _ => 0)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun _ _ => continuousOn_const) (fun _ _ => continuousOn_const)
      (Eventually.of_forall (fun _ _ _ => rfl))
      (Eventually.of_forall (by intro z i M; simp [I, fderiv_const_apply]))
      (fun _ => Eventually.of_forall (by intro z i; simp))
      (fun _ y hy => hz 3 y hy)
      (by intro n y hy j; simp [fderiv_const_apply])
      (fun y hy _ => (hz 2 y hy).2.1) Y hY
    exact hr.1
  intro z hzd
  obtain ⟨_, hfix, _, hp, _⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 z (hb hzd)
  let ev : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    ContinuousLinearMap.apply ℝ Matrix2
  exact hp _ _ ev (hcomp z hzd) (hfix W F.source F.open_source (hs hzd) hW)

private theorem the_single_raw_reading_on_a_center_reaches_every_target_germ :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let _M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    S.GeometryConditions →
    0 < ν →
    ∀ (x : ℕ → S.Configuration) (m : ℕ → ℕ) (i j : I) (R R' : ℝ)
      (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S (x ∘ m) j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ (O T : Set (Model 4)), IsOpen O → O ⊆ B₂ → IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ z₀ ∈ O, base j = proj i (α z₀) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let Actual := fun (l : I) (y : Model 4) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (w e p)) (ASDReference.endCoefficient E e p s)
      ∀ Y : Model 4 → Matrix2,
        (∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y)) →
        (∀ y ∈ T, Actual j (β y) (Y y)) →
        ∃ D : Set (Model 4), IsOpen D ∧ z₀ ∈ D ∧ D ⊆ O ∧
          ∃ Z : Model 4 → Matrix2,
            (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            ∀ z ∈ D, Actual i (α z) (Z z) := by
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
  intro I C χ Tr ctr proj obs B₂ Frame
    op M base hG hν x m i j R R' A B ha hb L L' t t' α β ht ht' hα hβ
    hball hball' O T ho hob hT hzero htb z₀ hz₀ hbase ρ a w h U Actual Y hY hy
  obtain ⟨Z₀, _, hZ₀, _, hcomp⟩ :=
    centered_window S hG hν (x ∘ m) j R' B L' t' β T hb ht' hβ hball' hT hzero htb
  obtain ⟨_, him, hsub⟩ :=
    hcomp {base j} isCompact_singleton (Set.singleton_subset_iff.mpr hZ₀)
  obtain ⟨y₀, hy', he⟩ := (Set.ext_iff.mp him (base j)).mpr (Set.mem_singleton _)
  have hy₀ := hsub hy'
  have hor : ∀ a : P, i = .inl a → ∃ b : P, j = .inl b := by
    intro a ha'
    subst i
    cases j with
    | inl b => exact ⟨b, rfl⟩
    | inr s => exact False.elim (((χ a).symm (α z₀)).property ⟨s, hbase⟩)
  have hA := chartRowsAlong S x i R A m ha
  have hsB : B₂ ⊆ Metric.ball (0 : Model 4) 1 := Metric.ball_subset_ball (by norm_num)
  have hsD : B₂ ⊆ ClosedBall := hsB.trans Metric.ball_subset_closedBall
  obtain ⟨hpt, _, _⟩ :=
    actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG (x ∘ m) j R' B L' t' β ∅ hb ht' hβ hball' (by
        intro K _ hk
        have he : K = ∅ := Set.eq_empty_of_subset_empty (by simpa only [closure_empty] using hk)
        subst K
        simp)
  have honto :=
    (the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG (x ∘ m) j R' B hb L' t' β ht' hβ hball').1
  obtain ⟨_labels, _, hgood, hpair, _⟩ :=
    every_three_way_physical_pair_has_a_countable_normalized_family_with_all_section_values_and_affine_rows
      S hG (x ∘ m) i j R R' (A ∘ m) B hA hb hor L L' t t' α β ht ht' hα hβ
        ((Set.image_mono hsD).trans hball) ((Set.image_mono hsD).trans hball')
  obtain ⟨u, hu, hzu, heq⟩ :=
    hpair z₀ (hob hz₀) y₀ (htb hy₀) (hbase.symm.trans he.symm)
  let F := u.1.1
  let σ := u.1.2.1
  let O' := Metric.ball u.2.1 (2 * u.2.2)
  obtain ⟨hcut, _, hOpen, _, hk, hclos, hmap, hphys⟩ := hgood u hu
  obtain ⟨hF, hi, hσ, _, hobs, _⟩ := hcut
  have hos : O' ⊆ F.source := fun _ hz => (hclos (subset_closure hz)).2
  have hOb : O' ⊆ B₂ := fun _ hz => (hclos (subset_closure hz)).1
  have hFO : F '' O' ⊆ B₂ := (Set.image_mono subset_closure).trans hmap
  obtain ⟨W, hW, _, hact, _⟩ :=
    one_smooth_matrix_transport_reads_all_the_frames_and_every_commutator.{u,u}
      F.source σ F.open_source hσ
  let D := O ∩ (O' ∩ F ⁻¹' T)
  have hD : IsOpen D := ho.inter ((F.continuousOn.mono hos).isOpen_inter_preimage hOpen hT)
  have hF₀ : F z₀ = y₀ := heq
  have hzD : z₀ ∈ D := ⟨hz₀, hk (interior_subset hzu), show F z₀ ∈ T from hF₀.symm ▸ hy₀⟩
  have hDO : D ⊆ O' := fun _ hz => hz.2.1
  have hDT : F '' D ⊆ T := by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
  refine ⟨D, hD, hzD, inter_subset_left, fun z => W z (Y (F z)), ?_, ?_⟩
  · exact read_raw_after_public_transport F hF hi D hD (hDO.trans hos)
      (hDO.trans (hOb.trans hsB)) ((Set.image_mono hDO).trans (hFO.trans hsB))
      Y (fun y hy => hY y (hDT hy)) W hW
  · intro z hz p hp
    have hz' := hos (hDO hz)
    have hFz : F z ∈ B₂ := hFO ⟨z, hDO hz, rfl⟩
    have hp' : proj j (β (F z)) = p.val := (hphys z hz').symm.trans hp
    obtain ⟨C', hC'⟩ := hpt (F z) hFz p hp'
    have hsur := honto (β (F z)) (hball' ⟨F z, hsD hFz, rfl⟩) (by
      change proj j (β (F z)) ∉ Set.range (Completion.surfaceMap disk)
      rw [hp']
      exact p.property)
    obtain ⟨e, heU, heh, hsource⟩ := hy (F z) hz.2.2 p hp'
    refine ⟨e, heU, heh, ?_⟩
    intro D' hFr s
    have hm := hact z hz' C' D' (fun v => obs j v (β (F z))) (fun v => obs i v (α z))
      (fun γ : ASDAdjoint.Section E => ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p))
      hsur (hobs z hz') hC' hFr
    rw [hm.2.2.2 (Y (F z)) s, D'.symm_apply_apply]
    exact hsource C' hC' s

private theorem the_selected_center_supplies_every_same_colored_late_target :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    0 < ν →
    ∀ (x : ℕ → S.Configuration) (κ : ℕ → ℕ) (j : I) (R' : ℝ)
      (B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x j R' B →
    ∀ (L' : Model 4 ≃L[ℝ] Model 4) (t' : ℝ) (β : Model 4 ≃ₜ Model 4),
    0 < t' → (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
          g n k z = t' • ∑ l : Fin 4, (L' (e k)).ofLp l • B (κ n) l (β z)) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ V₀ : Set M, IsOpen V₀ ∧ base j ∈ V₀ ∧
        ∀ p₀ ∈ V₀, color p₀ = color (base j) →
        ∀ D : Set M, IsOpen D → p₀ ∈ D → D ⊆ V₀ →
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
          (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
          (O : Set (Model 4)),
          SameOriginalChartRows S x i R A → 0 < t →
          (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' ClosedBall ⊆ Metric.ball (ctr i) R →
          IsOpen O → O ⊆ B₂ →
          (∀ K : Set M, IsCompact K → K ⊆ D →
            let K₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' K
            IsCompact K₀ ∧ (proj i ∘ α) '' K₀ = K ∧ K₀ ⊆ O) →
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
          ∃ (Z : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2)
            (f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
            (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
            (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (c k)) ∧
            (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (e k) +
              c k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
            (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
              f n k z = t • ∑ l : Fin 4, (L (e k)).ofLp l • A (κ n) l (α z)) ∧
            ∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∃ b, p ∈ U b ∧ (a : ℝ) + 1 ≤ h p ∧
                ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D → ∀ s,
                  ASDReference.endCoefficient E b p (D.symm (op (Z n z) (D s))) =
                    op (ρ (normW b n p)) (ASDReference.endCoefficient E b p s) := by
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
  intro I C χ Tr ctr proj obs B₂ Frame
    op Q e M base color hG hν x κ j R' B hb L' t' β ht' hβ hball' g hg
    ρ hρ ψ hψ valid₀ T hT hzero htb Y c hY hc hEq a w h U normW Actual hAct
  obtain ⟨V₀, hV₀, hbV, hop, hTcomp⟩ :=
    centered_window S hG hν x j R' B L' t' β T hb ht' hβ hball' hT hzero htb
  refine ⟨V₀, hV₀, hbV, ?_⟩
  intro p₀ _hpV hcol D hD hpD hDV i R A L t α O ha ht hα hball ho hob hOcomp Ω
  have hA := chartRowsAlong S x i R A κ ha
  have hB := chartRowsAlong S x j R' B κ hb
  obtain ⟨f, hf⟩ :=
    quarter_rows S hG hν (x ∘ κ) i R (A ∘ κ) L t α hA ht hα hball
  obtain ⟨_, _, _, htargetOpen, _⟩ :=
    centered_window S hG hν x i R A L t α B₂ ha ht hα hball Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num)) (Set.Subset.refl _)
  have hΩ : IsOpen Ω := ho.inter (htargetOpen D hD)
  obtain ⟨Z, d, hs, hd, he, hactual⟩ :=
    compact_lifts_supply_the_whole_target_window_over_the_same_physical_cut
      S hG (x ∘ κ) i j R R' (A ∘ κ) (B ∘ κ) hA hB L L' t t' α β
      ht ht' hα hβ hball hball' f g hf hg ρ hρ ψ hψ O T D p₀ hpD hcol hob htb
      hOcomp (fun K hK hKD => hTcomp K hK (hKD.trans hDV))
      hΩ (hT.inter (hop D hD)) Y c
      (fun n y hy => hY n y hy.1) (fun y hy => hc y hy.1)
      (fun n y hy => hEq n y hy.1) a w (fun n y hy => hAct n y hy.1)
  refine ⟨Z, d, f, hs, hd, he, fun n => (hf n).2, ?_⟩
  intro n z hz p hp
  obtain ⟨b, hbU, hbh, _, hresult⟩ := hactual n z hz p hp
  exact ⟨b, hbU, hbh, hresult⟩

theorem center_readings_supply_raw_germs_and_whole_late_target_windows :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    0 < ν →
    (∀ (x : ℕ → S.Configuration) (m : ℕ → ℕ) (i j : I) (R R' : ℝ)
      (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S (x ∘ m) j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ (O T : Set (Model 4)), IsOpen O → O ⊆ B₂ → IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ z₀ ∈ O, base j = proj i (α z₀) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let Actual := fun (l : I) (y : Model 4) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (w e p)) (ASDReference.endCoefficient E e p s)
      ∀ Y : Model 4 → Matrix2,
        (∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y)) →
        (∀ y ∈ T, Actual j (β y) (Y y)) →
        ∃ D : Set (Model 4), IsOpen D ∧ z₀ ∈ D ∧ D ⊆ O ∧
          ∃ Z : Model 4 → Matrix2,
            (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            ∀ z ∈ D, Actual i (α z) (Z z)) ∧
    (∀ (x : ℕ → S.Configuration) (κ : ℕ → ℕ) (j : I) (R' : ℝ)
      (B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x j R' B →
    ∀ (L' : Model 4 ≃L[ℝ] Model 4) (t' : ℝ) (β : Model 4 ≃ₜ Model 4),
    0 < t' → (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
          g n k z = t' • ∑ l : Fin 4, (L' (e k)).ofLp l • B (κ n) l (β z)) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ V₀ : Set M, IsOpen V₀ ∧ base j ∈ V₀ ∧
        ∀ p₀ ∈ V₀, color p₀ = color (base j) →
        ∀ D : Set M, IsOpen D → p₀ ∈ D → D ⊆ V₀ →
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
          (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
          (O : Set (Model 4)),
          SameOriginalChartRows S x i R A → 0 < t →
          (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' ClosedBall ⊆ Metric.ball (ctr i) R →
          IsOpen O → O ⊆ B₂ →
          (∀ K : Set M, IsCompact K → K ⊆ D →
            let K₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' K
            IsCompact K₀ ∧ (proj i ∘ α) '' K₀ = K ∧ K₀ ⊆ O) →
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
          ∃ (Z : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2)
            (f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
            (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
            (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (c k)) ∧
            (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (e k) +
              c k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
            (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
              f n k z = t • ∑ l : Fin 4, (L (e k)).ofLp l • A (κ n) l (α z)) ∧
            ∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∃ b, p ∈ U b ∧ (a : ℝ) + 1 ≤ h p ∧
                ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D → ∀ s,
                  ASDReference.endCoefficient E b p (D.symm (op (Z n z) (D s))) =
                    op (ρ (normW b n p)) (ASDReference.endCoefficient E b p s)) := by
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
  intro I C χ Tr ctr proj obs B₂ Frame
    op Q e M base color hG hν
  exact ⟨the_single_raw_reading_on_a_center_reaches_every_target_germ S hG hν,
    the_selected_center_supplies_every_same_colored_late_target S hG hν⟩

private theorem checkedExpected :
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
    let Tr := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Q := Metric.closedBall (0 : Model 4) (1/4 : ℝ)
    let e := S4StereographicMetric.basis
    let M := Completion.Ambient disk
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let color := fun p : M => if p ∈ Set.range (Completion.surfaceMap disk) then true else false
    S.GeometryConditions →
    0 < ν →
    (∀ (x : ℕ → S.Configuration) (m : ℕ → ℕ) (i j : I) (R R' : ℝ)
      (A B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x i R A → SameOriginalChartRows S (x ∘ m) j R' B →
    ∀ (L L' : Model 4 ≃L[ℝ] Model 4) (t t' : ℝ) (α β : Model 4 ≃ₜ Model 4),
    0 < t → 0 < t' →
    (∀ z, α z = L (L.symm (ctr i) + t • z)) →
    (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    α '' ClosedBall ⊆ Metric.ball (ctr i) R →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ (O T : Set (Model 4)), IsOpen O → O ⊆ B₂ → IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ z₀ ∈ O, base j = proj i (α z₀) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (a : ℕ) (w : Bool → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let Actual := fun (l : I) (y : Model 4) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ) + 1 ≤ h p ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (w e p)) (ASDReference.endCoefficient E e p s)
      ∀ Y : Model 4 → Matrix2,
        (∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y)) →
        (∀ y ∈ T, Actual j (β y) (Y y)) →
        ∃ D : Set (Model 4), IsOpen D ∧ z₀ ∈ D ∧ D ⊆ O ∧
          ∃ Z : Model 4 → Matrix2,
            (∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => Z)) ∧
            ∀ z ∈ D, Actual i (α z) (Z z)) ∧
    (∀ (x : ℕ → S.Configuration) (κ : ℕ → ℕ) (j : I) (R' : ℝ)
      (B : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      SameOriginalChartRows S x j R' B →
    ∀ (L' : Model 4 ≃L[ℝ] Model 4) (t' : ℝ) (β : Model 4 ≃ₜ Model 4),
    0 < t' → (∀ z, β z = L' (L'.symm (ctr j) + t' • z)) →
    β '' ClosedBall ⊆ Metric.ball (ctr j) R' →
    ∀ g : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel,
      (∀ n, (∀ k, ContinuousOn (g n k) Q) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
          g n k z = t' • ∑ l : Fin 4, (L' (e k)).ofLp l • B (κ n) l (β z)) →
    ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    ∀ ψ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ T : Set (Model 4), IsOpen T → 0 ∈ T → T ⊆ B₂ →
    ∀ (Y : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2),
      (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ => Y n)) →
      (∀ y ∈ T, ∀ l, StrongReadAt 3 y (c l)) →
      (∀ n, ∀ y ∈ T, ∀ l, fderiv ℝ (Y n) y (EuclideanSpace.single l (1 : ℝ)) +
        c l n y * Y n y = Y n y * matrixRead (g n l y)) →
    ∀ (a : ℕ) (w : Bool → ℕ → P → Quaternion ℝ),
      let h := fun p : P => actualCompletedHeight disk p.val
      let U := fun e => nativeEndRegion G e
      let normW := fun e n p => ‖w e n p‖⁻¹ • w e n p
      let Actual := fun (l : I) (y : Model 4) (n : ℕ) (M : Matrix2) =>
        ∀ p : P, proj l y = p.val →
          ∃ e, p ∈ U e ∧ (a : ℝ)+1 ≤ h p ∧ 0 < ‖w e n p‖ ∧
          ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame l y p D → ∀ s,
            ASDReference.endCoefficient E e p (D.symm (op M (D s))) =
              op (ρ (normW e n p)) (ASDReference.endCoefficient E e p s)
      (∀ n, ∀ y ∈ T, Actual j (β y) n (Y n y)) →
      ∃ V₀ : Set M, IsOpen V₀ ∧ base j ∈ V₀ ∧
        ∀ p₀ ∈ V₀, color p₀ = color (base j) →
        ∀ D : Set M, IsOpen D → p₀ ∈ D → D ⊆ V₀ →
        ∀ (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel)
          (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
          (O : Set (Model 4)),
          SameOriginalChartRows S x i R A → 0 < t →
          (∀ z, α z = L (L.symm (ctr i) + t • z)) →
          α '' ClosedBall ⊆ Metric.ball (ctr i) R →
          IsOpen O → O ⊆ B₂ →
          (∀ K : Set M, IsCompact K → K ⊆ D →
            let K₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' K
            IsCompact K₀ ∧ (proj i ∘ α) '' K₀ = K ∧ K₀ ⊆ O) →
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D)
          ∃ (Z : ℕ → Model 4 → Matrix2) (c : Fin 4 → ℕ → Model 4 → Matrix2)
            (f : ℕ → Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
            (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
            (∀ z ∈ Ω, ∀ k, StrongReadAt 3 z (c k)) ∧
            (∀ n, ∀ z ∈ Ω, ∀ k, fderiv ℝ (Z n) z (e k) +
              c k n z * Z n z = Z n z * matrixRead (f n k z)) ∧
            (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Q, ∀ k,
              f n k z = t • ∑ l : Fin 4, (L (e k)).ofLp l • A (κ n) l (α z)) ∧
            ∀ n, ∀ z ∈ Ω, ∀ p : P, proj i (α z) = p.val →
              ∃ b, p ∈ U b ∧ (a : ℝ) + 1 ≤ h p ∧
                ∀ D : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p D → ∀ s,
                  ASDReference.endCoefficient E b p (D.symm (op (Z n z) (D s))) =
                    op (ρ (normW b n p)) (ASDReference.endCoefficient E b p s)) := center_readings_supply_raw_germs_and_whole_late_target_windows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCenterReadingsSupplyRawGermsAndWholeLateTargetWindows

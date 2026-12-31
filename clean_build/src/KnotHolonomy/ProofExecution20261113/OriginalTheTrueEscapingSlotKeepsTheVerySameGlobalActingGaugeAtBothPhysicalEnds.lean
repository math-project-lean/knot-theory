import KnotHolonomy.ProofExecution20261113.OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds
import KnotHolonomy.ProofExecution20261113.OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings
import KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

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
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open OriginalEveryPhysicalNullExceptionPullsBackToTheTrueAffineLiftInBothCharts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalASDMeasuredRawHasItsActualDomainGaugeAdmission
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured weakArrow)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalEveryAdmittedWeakGaugeActsOnTheTrueZeroTraceAndLeavesOnlyLocalOrTailJetLoss OriginalTheChosenPositiveWeakGaugeJetControlsItsActualActedMatrixInEveryTrueFrame OriginalTheTrueAffineConnectionKeepsItsReferenceLawAndAllActualDirectionalReadings OriginalTheActualEscapingSamplesAndTheirTrueFirstDerivativesReturnThePhysicalCauchySlots OriginalTheEntireGlobalContinuousGaugeHasAllActualLocalJetsAndNeedsOnlyItsTwoExteriorBounds OriginalEveryOpenAgreementWithAnActualGaugeDeterminesAllItsNativeWeakJetsOnThatSameOpenSet
set_option maxHeartbeats 1950000000
set_option maxRecDepth 195000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueEscapingSlotKeepsTheVerySameGlobalActingGaugeAtBothPhysicalEnds

universe u

private theorem two_ends {X B : Type*} [MeasurableSpace X] [NormedAddCommGroup B]
    {μ : Measure X} {f : X → B} {U V W : Set X} (hs : W ⊆ U ∪ V)
    (hu : MemLp f 2 (μ.restrict U)) (hv : MemLp f 2 (μ.restrict V)) :
    MemLp f 2 (μ.restrict W) := by
  have hm := hu.aestronglyMeasurable.add_measure hv.aestronglyMeasurable
  have h := (memLp_two_iff_integrable_sq_norm hm).mpr
    (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).add_measure
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv))
  exact h.mono_measure ((Measure.restrict_mono hs le_rfl).trans (Measure.restrict_union_le U V))

theorem every_escape_forces_native_mass_at_unbounded_height_for_the_actual_glued_gauges_with_their_own_weak_arrows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let H := ASDAdjoint.CovariantTensor E 1
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : X) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let M := Completion.Ambient disk
    let k := S.order - 1
    let e := S4StereographicMetric.basis
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) x h
    let End := S.endGeometry
    letI := End.fiberBundle
    letI := End.vectorBundle
    letI := End.smoothBundle
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (ψ : ℕ → ℕ) (γ : ℕ → ASDWeightedGauge.ContinuousGauge E),
      (∀ n, ∃ (K : Set M) (O₁ O₂ : Set P) (u₁ u₂ : S.Gauge),
        IsCompact K ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
        (Subtype.val : P → M) ⁻¹' Kᶜ ⊆ O₁ ∪ O₂ ∧
        (∀ p ∈ O₁, (γ n).map p = u₁.val.1.map p) ∧
        (∀ p ∈ O₂, (γ n).map p = u₂.val.1.map p)) →
      (∀ n, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F ((γ n).map p s)) →
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
          (U : Set M) (O : Set X) (N : ℕ),
          let b₀ := ctr i
          let W := Metric.ball b₀ R
          let seq := fun n : ℕ => N + n
          p₀ ∈ U ∧ IsOpen U ∧ IsCompact (closure U) ∧ SameOriginalChartRows S x i R A ∧
          (∀ Z : Set M, IsCompact Z → Z ⊆ U →
            let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
            IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
          IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
          0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
          α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
          ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
            (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
              f n j z = t • ∑ l : Fin 4, (L₀ (e j)).ofLp l • A (ψ (seq n)) l (α z)) ∧
            (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
            (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
            (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
              Y n z * matrixRead (f n j z)) ∧
            (∀ᵐ z ∂(volume : Measure X).restrict O,
              ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
            (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
              ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
                ∀ s, op (Y n z) (F s) = F ((γ (seq n)).map p s))) →
      StrictMono ψ →
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : ℕ → S.Configuration,
        (∀ n, S.Equivalent (x (φ n)) (z n)) → ¬ CauchySeq z) →
      let h := fun p : P => actualCompletedHeight disk p.val
      ∀ d : ℕ → P → ℝ,
        (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t →
          (∫ p in {p : P | t ≤ h p}, d j p ∂μ) < η) →
        ∃ (u : ℕ → S.Configuration) (B : ℕ → H) (w : ℕ → S.Gauge)
          (T : ℕ → ASDWeightedGauge.WeakJets E S.order),
          (∀ n, (w n).val.1 = γ n ∧
            ASDWeightedGauge.WeakJetRealization E End S.metricData.metric μ S.reference.val.val
              S.nativeEnd S.order (γ n) (w n).val.2 (T n) ∧
            weakArrow S (w n) (x (ψ n)) (u n) ∧ S.Equivalent (x (ψ n)) (u n) ∧ Phys (u n) (B n)) ∧
          (∀ (j : Fin (k+1)) (p₀ : M), ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
            ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              eLpNorm (fun p => (u m).val j p - (u n).val j p) 2
                (μ.restrict ((Subtype.val : P → M) ⁻¹' U)) < ENNReal.ofReal ε) ∧
          ∃ (j : Fin (k+1)) (δ : ℝ), 0 < δ ∧
            ∃ (φ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono φ ∧ StrictMono (ψ ∘ φ) ∧
              Tendsto R atTop atTop ∧
              ∀ n, ENNReal.ofReal δ ≤
                eLpNorm ((u (φ n)).val j) 2 (μ.restrict {p : P | R n ≤ h p}) ∧
                (∫ p in {p : P | R n ≤ h p}, d (ψ (φ n)) p ∂μ) < 1 / ((n : ℝ) + 1) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ V X I C χ ctr H op Tr proj obs Frame M k e valid₀ Phys End
  let _ := End.fiberBundle
  let _ := End.vectorBundle
  let _ := End.smoothBundle
  intro hg hmeas hν horder x ψ γ hends hatlas hlifts hψ hbad h d hd
  let _ : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  have hm : 0 < S.order := by omega
  have hraw := fun n : ℕ =>
    every_true_local_strong_matrix_reading_supplies_one_gauge_jet_on_the_whole_complement_with_only_exterior_mass_remaining
      S hg hmeas hν horder (γ n) hm (by
        intro p₀
        obtain ⟨i, R, A, L₀, t, α, Z, O, Y, hp, hZ, himage, hsub, hrows,
          hopen, hsmall, ht, hα, hball, hstrong, hmap⟩ := hatlas n p₀
        obtain ⟨hR, hvalid, r, _, hlaw, hnormalize⟩ :=
          the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis
            S hg x i R A hrows
        obtain ⟨L, _, ha, _⟩ := hnormalize L₀ t α ht hα hball
        have he : (fun z => ctr i + L z) = ⇑α := funext fun z => (ha z).symm
        refine ⟨i, R, r, L, Z, O, Y, hp, ?_, ?_, ?_, hR, hvalid, ?_, ?_,
          hopen, ?_, ?_, hstrong, ?_⟩
        · rw [← he] at hZ; exact hZ
        · rw [← he] at himage; exact himage
        · rw [← he] at hsub; exact hsub
        · intro s hs
          subst i
          exact hlaw.1
        · cases i with
          | inl a => exact hlaw
          | inr s =>
            obtain ⟨Y₁, hcov, hj⟩ := hlaw.2
            refine ⟨Y₁, hcov, ?_⟩
            intro j z hz₀
            rw [EuclideanSpace.basisFun_apply]
            exact hj j z hz₀
        · exact hsmall.trans ((Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1)).trans
            Metric.ball_subset_closedBall)
        · rw [← he] at hball; exact hball
        · intro z hz
          have hread := hmap z hz
          rw [ha z] at hread
          cases i with
          | inl a => exact hread ((χ a).symm (ctr (.inl a) + L z)) rfl
          | inr s =>
            intro hy
            exact hread (ASDAdjoint.coverPoint ν (C s).chart ⟨ctr (.inr s) + L z, hy⟩) rfl)
  choose T hT using hraw
  obtain ⟨w, u, hu, loss⟩ :=
    the_actual_weak_jet_gauge_gives_one_equivalent_representative_and_only_two_possible_obstructions_to_compactness
      S hg hmeas (x ∘ ψ) γ T (by
        intro n
        obtain ⟨hz, hfit, _, _, hadmit, _⟩ := hT n
        refine ⟨hz, hadmit ?_⟩
        intro j
        obtain ⟨K, O₁, O₂, u₁, u₂, hk, h₁, h₂, hs, he₁, he₂⟩ := hends n
        have hread :=
          a_local_agreement_with_a_true_gauge_recovers_every_positive_slot_on_the_whole_open_region
            S hg (γ n) (T n) hfit
        exact ⟨K, hk, two_ends hs (hread u₁ O₁ h₁ he₁ j).1 (hread u₂ O₂ h₂ he₂ j).1⟩)
  have jet (n : ℕ) : ASDWeightedGauge.WeakJetRealization E End S.metricData.metric μ
      S.reference.val.val S.nativeEnd S.order (w n).val.1 (w n).val.2 (T n) := by
    rw [(hu n).1]
    exact (hu n).2.1
  let frame := fun n : ℕ =>
    the_same_first_weak_jet_and_every_actual_physical_input_determine_the_acted_matrix_in_all_frames
      S (x (ψ n)) (u n) (w n) (T n) (hu n).2.2.1 (jet n)
  have existsB (n : ℕ) : ∃ B, Phys (u n) B := (frame n).1
  choose B hB using existsB
  have hlocal (j : Fin (k+1)) (p₀ : M) : ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        eLpNorm (fun p => (u m).val j p - (u n).val j p) 2
          (μ.restrict ((Subtype.val : P → M) ⁻¹' U)) < ENNReal.ofReal ε := by
    obtain ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, hcU, hrows, hproj, hopen,
      hsmall, ht, hα, hball, Y, c, f, hf, hstrong, hc, heq, hframe, hmap⟩ := hlifts p₀
    obtain ⟨Z, hz, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hp)
    have hcZ : IsCompact Z := hcU.of_isClosed_subset hclosed (hsub.trans subset_closure)
    obtain ⟨hY, himage, hinc⟩ := hproj Z hcZ hsub
    refine ⟨interior Z, isOpen_interior, mem_interior_iff_mem_nhds.mpr hz, ?_⟩
    intro ε hε
    obtain ⟨hR, hvalid, r, _, hlaw, hnormalize⟩ :=
      the_same_normalization_supplies_actual_fixed_reference_rows_and_every_physical_affine_input_including_the_axis
        S hg x i R A hrows
    have hnormal : ∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0 := by
      intro s hs
      subst i
      exact hlaw.1
    obtain ⟨L, hL, ha, _⟩ := hnormalize L₀ t α ht hα hball
    have he : (fun z => ctr i + L z) = ⇑α := funext fun z => (ha z).symm
    let seq := fun n : ℕ => N + n
    obtain ⟨n₀, hbound⟩ :=
      the_actual_samples_in_one_extracted_lift_need_only_the_literal_covariant_first_row_for_every_native_slot
        S hg hν horder (γ ∘ seq) (T ∘ seq) (u ∘ seq) (B ∘ seq) x (ψ ∘ seq) hm
        (fun n => hB (seq n)) (by
          intro n D hD
          dsimp only [Function.comp_apply]
          rw [← (hu (seq n)).1]
          exact (frame (seq n)).2 D (B (seq n)) hD (hB (seq n)) hm)
        i R A L₀ t α Z O hrows hnormal hcZ hY himage hinc hopen hsmall ht hα hball
        Y c f hf hc heq hframe hmap (by
          intro r₁ _ hlaw₁ r₀ n
          have hder := (hT (seq n)).2.2.2.2.2 i R r₁ L O (Y n) (by
            refine ⟨hR, hvalid, hnormal, ?_, hopen, ?_, ?_, hstrong n, ?_⟩
            · cases i with
              | inl a => exact hlaw₁
              | inr s =>
                obtain ⟨Y₁, hcov, hj⟩ := hlaw₁.2
                refine ⟨Y₁, hcov, ?_⟩
                intro j z hz₀
                rw [EuclideanSpace.basisFun_apply]
                exact hj j z hz₀
            · exact hsmall.trans ((Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1)).trans
                Metric.ball_subset_closedBall)
            · rw [← he] at hball; exact hball
            · intro z hz'
              have hread := hmap n z hz'
              rw [ha z] at hread
              cases i with
              | inl a => exact hread ((χ a).symm (ctr (.inl a) + L z)) rfl
              | inr s =>
                intro hy
                exact hread (ASDAdjoint.coverPoint ν (C s).chart ⟨ctr (.inr s) + L z, hy⟩) rfl)
          filter_upwards [hder] with z hdz
          intro l
          have hv := hdz l
          simp only [EuclideanSpace.basisFun_apply] at hv
          rw [hL (EuclideanSpace.single l (1 : ℝ))] at hv
          dsimp only [r₀]
          rw [ha z]
          exact hv) j ε hε
    refine ⟨N + n₀, ?_⟩
    intro m hm₁ n hn₁
    have em : seq (m - N) = m := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right N n₀) hm₁)
    have en : seq (n - N) = n := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right N n₀) hn₁)
    have hb := hbound (m - N) (by omega) (n - N) (by omega)
    dsimp only [Function.comp_apply] at hb
    rw [em, en] at hb
    have hμ : μ.restrict ((Subtype.val : P → M) ⁻¹' interior Z) ≤
        μ.restrict ((Subtype.val : P → M) ⁻¹' Z) :=
      Measure.restrict_mono (Set.preimage_mono interior_subset) le_rfl
    exact lt_of_le_of_lt
      (eLpNorm_mono_measure (fun p => (u m).val j p - (u n).val j p) hμ) hb
  refine ⟨u, B, w, T, fun n => ⟨(hu n).1, (hu n).2.1, (hu n).2.2.1,
    (hu n).2.2.2, hB n⟩, hlocal, ?_⟩
  rcases loss with hc | ⟨j, p₀, hloss⟩ | ⟨j, δ, hδ, htailLoss⟩
  · exact (hbad ψ hψ u (fun n => (hu n).2.2.2) hc).elim
  · obtain ⟨U, hU, hp, hC⟩ := hlocal j p₀
    obtain ⟨ε, hε, hbadU⟩ := hloss U hU hp
    obtain ⟨N, hN⟩ := hC ε hε
    obtain ⟨m, hm₁, n, hn₁, hmn⟩ := hbadU N
    exact False.elim ((not_lt_of_ge hmn) (hN m hm₁ n hn₁))
  · have hlarge : ∀ (Z : Set M), IsCompact Z → ∀ a : ℕ, ∃ m > a, ENNReal.ofReal δ ≤
        eLpNorm ((u m).val j) 2 (μ.restrict ((Subtype.val : P → M) ⁻¹' Zᶜ)) := by
      intro Z hZ a
      obtain ⟨m, hm', hgt⟩ := ((htailLoss Z hZ).and_eventually (eventually_gt_atTop a)).exists
      exact ⟨m, hgt, hm'⟩
    refine ⟨j, δ, hδ, ?_⟩
    choose r hr htail using fun n : ℕ => hd (1 / ((n : ℝ) + 1)) (by positivity)
    let R := fun n : ℕ => max (n : ℝ) (r n)
    let Z := fun n : ℕ => {p : M | actualCompletedHeight disk p ≤ R n}
    have hZ (n : ℕ) : IsCompact (Z n) :=
      actualCompletedHeight_sublevel_isCompact disk (R n)
        (le_trans (Nat.cast_nonneg n) (le_max_left _ _))
    choose pick hpick hnorm using fun n a : ℕ => hlarge (Z n) (hZ n) a
    let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (pick 0 0) (fun n m => pick (n+1) m)
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun n => hpick (n+1) (φ n))
    refine ⟨φ, R, hφ, hψ.comp hφ, tendsto_atTop_mono (fun n => le_max_left (n : ℝ) (r n))
      tendsto_natCast_atTop_atTop, ?_⟩
    intro n
    refine ⟨?_, htail n (ψ (φ n)) (R n) (le_max_right _ _)⟩
    have hn : ENNReal.ofReal δ ≤ eLpNorm ((u (φ n)).val j) 2
        (μ.restrict ((Subtype.val : P → M) ⁻¹' (Z n)ᶜ)) := by
      cases n with
      | zero => exact hnorm 0 0
      | succ l => exact hnorm (l+1) (φ l)
    refine hn.trans (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl))
    intro p hp
    change ¬ actualCompletedHeight disk p.val ≤ R n at hp
    exact (lt_of_not_ge hp).le

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueEscapingSlotKeepsTheVerySameGlobalActingGaugeAtBothPhysicalEnds

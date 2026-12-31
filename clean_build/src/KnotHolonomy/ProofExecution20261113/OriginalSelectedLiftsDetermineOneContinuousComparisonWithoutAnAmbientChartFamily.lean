import KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseWindowsReadTheSameSpecialUnitaryActionInTheOrdinaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalCoherentOrdinaryGermsGiveBothContinuousActionsOnTheCoveredOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalSmoothInverseWindowsReadTheSameSpecialUnitaryActionInTheOrdinaryFrame OriginalCoherentOrdinaryGermsGiveBothContinuousActionsOnTheCoveredOpenSet
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
set_option maxHeartbeats 180000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedLiftsDetermineOneContinuousComparisonWithoutAnAmbientChartFamily

universe u

/-- A single chart supplies physical representatives for the whole sequence.
The ordinary chart at a returning lift needs its own reference coefficients
and radius, but no normalization or global family of windows. -/
private theorem ordinary_rows_from_one_selected_chart :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let _E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    ∀ (x : ℕ → S.Configuration) (i : P ⊕ Completion.Surface disk)
      (ρ : ℝ) (A : ℕ → Fin 4 → E4 → V),
      SameOriginalChartRows S x i ρ A →
      ∀ a : P, ∃ R D, SameOriginalChartRows S x (.inl a) R D := by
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
  intro x i ρ A hrow a
  let phys := fun n H => ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) H
  have hsample : ∀ n, ∃ H : ASDAdjoint.CovariantTensor E 1, phys n H := by
    intro n
    cases i with
    | inl p =>
      obtain ⟨_, _, _, H, hH, _⟩ := hrow
      exact ⟨H n, hH n⟩
    | inr s =>
      obtain ⟨_, _, _, hcover⟩ := hrow
      obtain ⟨H, _, _, hH, _⟩ := hcover n
      exact ⟨H, hH⟩
  choose H hH using hsample
  let χ := extChartAt (𝓡 4) a
  let T := trivializationAt V (ASDAdjoint.Fiber E) a
  let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) a) T.open_baseSet
  have ha : χ a ∈ U := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change χ.symm (χ a) ∈ T.baseSet
    rw [χ.left_inv (mem_extChartAt_source a)]
    exact mem_baseSet_trivializationAt V (ASDAdjoint.Fiber E) a
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  have hclosed : Metric.closedBall (χ a) (R / 2) ⊆ U :=
    fun _ hz => hRU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  obtain ⟨r, hs, hc, _⟩ :=
    the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
  let b := ASDDomains.coefficientBasis
  let D := fun (n : ℕ) (j : Fin 4) (z : Model 4) => r j z +
    ∑ l, CovariantWeakSobolev.tensorCoefficient V b (H n) a ![j] l z • b l
  exact ⟨R / 2, D, half_pos hR, hclosed, r, H, hH, hs, hc, rfl⟩

/-- The compact-image condition gives a witness in the *same* window,
even though the original open set need not be compact. -/
private theorem a_lift_of_a_singleton
    {M : Type} [TopologicalSpace M]
    (q : E4 → M) (valid : Set E4) (W O : Set M) (m : M)
    (hW : W ⊆ closure O) (hm : m ∈ W)
    (hcompact : ∀ K : Set M, IsCompact K → K ⊆ closure O →
      q '' (valid ∩ q ⁻¹' K) = K) :
    ∃ y ∈ valid ∩ q ⁻¹' W, q y = m := by
  have hsub : ({m} : Set M) ⊆ closure O :=
    Set.singleton_subset_iff.mpr (hW hm)
  have himage := hcompact {m} isCompact_singleton hsub
  have hmem : m ∈ q '' (valid ∩ q ⁻¹' {m}) := by
    rw [himage]
    exact Set.mem_singleton m
  obtain ⟨y, hy, he⟩ := hmem
  have hyW : q y ∈ W := he.symm ▸ hm
  exact ⟨y, ⟨hy.1, hyW⟩, he⟩

/-- The canonical center is used only to recover a prescription over its
base point. No selected lift is required to equal the returning lift. -/
private theorem return_to_the_center
    {P : Type} (A : P → Type u)
    (R : ∀ p, A p → Matrix2 → Prop)
    (r : E4 → P) (c : E4) (D : Set E4) (a : P)
    (hc : c ∈ D) (hr : r c = a)
    (hread : ∀ z ∈ D, ∃ B Y, R (r z) B Y) :
    ∃ B Y, R a B Y := by
  have h := hread c hc
  rw [hr] at h
  exact h

/-- Equality of domains is required for both continuity assertions.
The forward inclusion uses the original projection of a witness.
The reverse inclusion uses a germ at a lift of each covered point. -/
private theorem domain_of_all_readings
    {P M ι : Type}
    (baseProj : P → M) (W : ι → Set M) (q : ι → E4 → M) (X : ι → Set E4)
    (A : P → Type u) (R : ∀ p, A p → Matrix2 → Prop)
    (hproject : ∀ k, ∀ z ∈ X k, q k z ∈ W k)
    (hwitness : ∀ p B Y, R p B Y → ∃ k, ∃ z ∈ X k, q k z = baseProj p)
    (hlift : ∀ k p, baseProj p ∈ W k → ∃ z ∈ X k, q k z = baseProj p)
    (hreturn : ∀ k, ∀ z ∈ X k, ∀ p, q k z = baseProj p → ∃ B Y, R p B Y) :
    {p : P | ∃ B Y, R p B Y} = {p : P | ∃ k, baseProj p ∈ W k} := by
  ext p
  constructor
  · rintro ⟨B, Y, hR⟩
    obtain ⟨k, z, hz, hq⟩ := hwitness p B Y hR
    refine ⟨k, ?_⟩
    rw [← hq]
    exact hproject k z hz
  · rintro ⟨k, hk⟩
    obtain ⟨z, hz, hq⟩ := hlift k p hk
    exact hreturn k z hz p hq

/-- Transfer the prescribed domain through the projection of the total
space, for the two actions of the same comparison. -/
private theorem total_actions_on_equal_domains
    {P : Type} {Z : Type u} [TopologicalSpace P] [TopologicalSpace Z]
    (baseProj : Z → P) (U V : Set P) (forward inverse : Z → Z)
    (heq : U = V) (hopen : IsOpen U)
    (hforward : ContinuousOn forward (baseProj ⁻¹' U))
    (hinverse : ContinuousOn inverse (baseProj ⁻¹' U)) :
    IsOpen V ∧ ContinuousOn forward (baseProj ⁻¹' V) ∧
      ContinuousOn inverse (baseProj ⁻¹' V) := by
  subst V
  exact ⟨hopen, hforward, hinverse⟩

theorem selected_physical_lifts_determine_one_comparison_and_both_continuous_actions :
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
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Reads := fun (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber p ≃L[ℂ] E.Fiber p) => ∀ v, op Y (A v) = A (f v)
    let B₂ := Metric.ball (0 : E4) (1 / 8)
    let Z := ASDWeightedGauge.OriginalTotal E
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) {ι : Type} (j : ι → I)
      (R : ι → ℝ) (A₀ : ι → ℕ → Fin 4 → E4 → V)
      (L : ι → E4 ≃L[ℝ] E4) (t : ι → ℝ) (α : ι → E4 ≃ₜ E4) (O : ι → Set M),
      let q := fun k => proj (j k) ∘ α k
      let lifts := fun (k : ι) (K : Set M) => (α k ⁻¹' valid (j k)) ∩ q k ⁻¹' K
      (∀ k, SameOriginalChartRows S x (j k) (R k) (A₀ k)) →
      (∀ k, 0 < t k ∧ (∀ z, α k z = L k ((L k).symm (ctr (j k)) + t k • z)) ∧
        α k '' ClosedBall ⊆ Metric.ball (ctr (j k)) (R k)) →
      (∀ k K, IsCompact K → K ⊆ closure (O k) →
        lifts k K ⊆ B₂ ∧ q k '' lifts k K = K) →
      ∀ (W : ι → Set M) (Y : ι → E4 → Matrix2)
        (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, W k ⊆ closure (O k) ∧ IsOpen (X k) ∧ X k ⊆ B₂) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ᵐ z ∂(volume : Measure E4).restrict (X k),
            ∃ p : P, q k z = p.val ∧
              ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
                Reads p A (Y k z) (g p)) →
        ∃ f : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
          (∀ p v w, E.Hermitian p (f p v) (f p w) = E.Hermitian p v w) ∧
          (∀ p v w, E.Determinant p (f p v) (f p w) = E.Determinant p v w) ∧
          IsOpen U ∧
          ContinuousOn (fun z : Z => (⟨z.proj, f z.proj z.snd⟩ : Z)) Z₀ ∧
          ContinuousOn (fun z : Z => (⟨z.proj, (f z.proj).symm z.snd⟩ : Z)) Z₀ ∧
          ∀ k, ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (f p) := by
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
  intro I C χ T ctr proj obs valid M Frame op Reads B₂ Z hG x ι j R A₀ L t α O q lifts
    hrows hscale hlifts W Y g X U Z₀ hwindows hmatrices
  let A := fun p : P => E.Fiber p ≃ₗᵢ[ℂ] SU2Model
  let Q := fun k : ι => q k
  let source := fun (k : ι) (z : E4) => Frame (j k) (α k z)
  let Pres := fun (p : P) (B : A p) (Y₀ : Matrix2) =>
    ∃ k, ∃ z ∈ X k, Q k z = p.val ∧ source k z p B ∧ Y k z = Y₀
  let domain := {p : P | ∃ B Y₀, Pres p B Y₀}
  let Germ := fun (a : P) (D : Set E4) (N : E4 → Matrix2) =>
    IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
    (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn N D ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict D,
      let p := (χ a).symm z
      ∀ h : p ∈ (T a).baseSet, Reads p (J.unitaryFrame a p h) (N z) (g p)) ∧
    ∀ z ∈ D, N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      let p := (χ a).symm z
      ∃ B Y₀, Pres p B Y₀ ∧
        ∀ h : p ∈ (T a).baseSet, ∀ f, Reads p B Y₀ f ↔
          Reads p (J.unitaryFrame a p h) (N z) f
  have hlocal :
      ∀ k, ∀ y ∈ X k, ∀ a : P, Q k y = a.val →
        ∃ D N, Germ a D N ∧
          ∀ B : A a, source k y a B →
            ∀ h : a ∈ (T a).baseSet, ∀ f,
              Reads a B (Y k y) f ↔ Reads a (J.unitaryFrame a a h) (N (χ a a)) f := by
    intro k y hy a ha
    obtain ⟨R', A', ha'⟩ :=
      ordinary_rows_from_one_selected_chart S x (j k) (R k) (A₀ k) (hrows k) a
    obtain ⟨ht, hα, himage⟩ := hscale k
    obtain ⟨_, hopen, hsmall⟩ := hwindows k
    obtain ⟨hY, hunitary, hae⟩ := hmatrices k
    obtain ⟨D, N, hD, hc, htarget, hbase, hN, hg, hcenter, hevery⟩ :=
      each_prescribed_physical_lift_realizes_the_actual_comparison_in_a_continuous_canonical_ordinary_germ
        S hG x (j k) (R k) (A₀ k) (L k) (t k) (α k)
        (O k) (X k) y a R' A'
        (hrows k) ha' ht hα himage (hlifts k)
        hopen hsmall hy ha g (Y k) hY hunitary hae
    refine ⟨D, N, ⟨hD, hc, htarget, hbase, hN, hg, ?_⟩, hcenter⟩
    intro z hz
    obtain ⟨hSU, w, hw, hq, B, hB, hread⟩ := hevery z hz
    exact ⟨hSU, B, Y k w, ⟨k, w, hw, hq, hB, rfl⟩, hread⟩
  have hlift : ∀ k, ∀ p : P, p.val ∈ W k → ∃ z ∈ X k, Q k z = p.val := by
    intro k p hp
    exact a_lift_of_a_singleton (Q k) (α k ⁻¹' valid (j k)) (W k)
      (O k) p.val (hwindows k).1 hp
      (fun K hK hsub => (hlifts k K hK hsub).2)
  have hreturn :
      ∀ k, ∀ y ∈ X k, ∀ p : P, Q k y = p.val → ∃ B Y₀, Pres p B Y₀ := by
    intro k y hy p hp
    obtain ⟨D, N, ⟨_, hc, _, _, _, _, hall⟩, _⟩ := hlocal k y hy p hp
    have hsrc : p ∈ (χ p).source := mem_extChartAt_source p
    refine return_to_the_center A Pres (χ p).symm (χ p p) D p hc
      ((χ p).left_inv hsrc) ?_
    intro z hz
    obtain ⟨B, Y₀, hpres, _⟩ := (hall z hz).2
    exact ⟨B, Y₀, hpres⟩
  have heq : domain = U := by
    refine domain_of_all_readings (fun p : P => p.val) W Q X A Pres ?_ ?_ hlift hreturn
    · intro k z hz
      exact hz.2
    · intro p B Y₀ hpres
      obtain ⟨k, z, hz, hq, _, _⟩ := hpres
      exact ⟨k, z, hz, hq⟩
  have hcompatible :
      ∀ a B Y₀, Pres a B Y₀ →
        Y₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ∃ (D : Set E4) (N : E4 → Matrix2),
          IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
          (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧ ContinuousOn N D ∧
          (∀ᵐ z ∂(volume : Measure E4).restrict D,
            let p := (χ a).symm z
            ∀ h : p ∈ (T a).baseSet, Reads p (J.unitaryFrame a p h) (N z) (g p)) ∧
          (∀ h : a ∈ (T a).baseSet, ∀ f,
            Reads a B Y₀ f ↔ Reads a (J.unitaryFrame a a h) (N (χ a a)) f) ∧
          ∀ z ∈ D, N z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            let p := (χ a).symm z
            ∃ B' Y', Pres p B' Y' ∧
              ∀ h : p ∈ (T a).baseSet, ∀ f, Reads p B' Y' f ↔
                Reads p (J.unitaryFrame a p h) (N z) f := by
    intro a B Y₀ hpres
    obtain ⟨k, y, hy, ha, hB, hmatrix⟩ := hpres
    subst Y₀
    obtain ⟨D, N, ⟨hD, hc, htarget, hbase, hN, hg, hall⟩, hcenter⟩ :=
      hlocal k y hy a ha
    exact ⟨(hmatrices k).2.1 y hy, D, N, hD, hc, htarget, hbase, hN, hg,
      hcenter B hB, hall⟩
  obtain ⟨f, hHerm, hDet, hread, hopen, hforward, hinverse⟩ :=
    the_same_form_preserving_comparison_has_continuous_forward_and_inverse_actions_on_the_whole_prescribed_open_set
      S Pres g hcompatible
  obtain ⟨hU, hF, hI⟩ :=
    total_actions_on_equal_domains (fun z : Z => z.proj) domain U
      (fun z : Z => (⟨z.proj, f z.proj z.snd⟩ : Z))
      (fun z : Z => (⟨z.proj, (f z.proj).symm z.snd⟩ : Z))
      heq hopen hforward hinverse
  refine ⟨f, hHerm, hDet, hU, hF, hI, ?_⟩
  intro k z hz p hp B hB
  exact hread p B (Y k z) ⟨k, z, hz, hp, hB, rfl⟩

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
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Reads := fun (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (Y : Matrix2) (f : E.Fiber p ≃L[ℂ] E.Fiber p) => ∀ v, op Y (A v) = A (f v)
    let B₂ := Metric.ball (0 : E4) (1 / 8)
    let Z := ASDWeightedGauge.OriginalTotal E
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) {ι : Type} (j : ι → I)
      (R : ι → ℝ) (A₀ : ι → ℕ → Fin 4 → E4 → V)
      (L : ι → E4 ≃L[ℝ] E4) (t : ι → ℝ) (α : ι → E4 ≃ₜ E4) (O : ι → Set M),
      let q := fun k => proj (j k) ∘ α k
      let lifts := fun (k : ι) (K : Set M) => (α k ⁻¹' valid (j k)) ∩ q k ⁻¹' K
      (∀ k, SameOriginalChartRows S x (j k) (R k) (A₀ k)) →
      (∀ k, 0 < t k ∧ (∀ z, α k z = L k ((L k).symm (ctr (j k)) + t k • z)) ∧
        α k '' ClosedBall ⊆ Metric.ball (ctr (j k)) (R k)) →
      (∀ k K, IsCompact K → K ⊆ closure (O k) →
        lifts k K ⊆ B₂ ∧ q k '' lifts k K = K) →
      ∀ (W : ι → Set M) (Y : ι → E4 → Matrix2)
        (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, W k ⊆ closure (O k) ∧ IsOpen (X k) ∧ X k ⊆ B₂) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ᵐ z ∂(volume : Measure E4).restrict (X k),
            ∃ p : P, q k z = p.val ∧
              ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
                Reads p A (Y k z) (g p)) →
        ∃ f : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
          (∀ p v w, E.Hermitian p (f p v) (f p w) = E.Hermitian p v w) ∧
          (∀ p v w, E.Determinant p (f p v) (f p w) = E.Determinant p v w) ∧
          IsOpen U ∧
          ContinuousOn (fun z : Z => (⟨z.proj, f z.proj z.snd⟩ : Z)) Z₀ ∧
          ContinuousOn (fun z : Z => (⟨z.proj, (f z.proj).symm z.snd⟩ : Z)) Z₀ ∧
          ∀ k, ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (f p) := selected_physical_lifts_determine_one_comparison_and_both_continuous_actions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedLiftsDetermineOneContinuousComparisonWithoutAnAmbientChartFamily

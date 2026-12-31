import KnotHolonomy.ProofExecution20261113.OriginalSelectedLiftsDetermineOneContinuousComparisonWithoutAnAmbientChartFamily
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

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

open OriginalSelectedLiftsDetermineOneContinuousComparisonWithoutAnAmbientChartFamily

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwisePhysicalReadingsControlBothActionsThroughoutTheCoveredRegion

universe u

/-- Restriction to a smaller target keeps all valid preimages. In particular,
no new choice of a branch is involved when the target meets the surface. -/
private theorem restrict_valid_preimages
    {M : Type} (q : E4 → M) (D B : Set E4) (O : Set M)
    (hbound : D ∩ q ⁻¹' O ⊆ B)
    (honto : q '' (D ∩ q ⁻¹' O) = O)
    (K : Set M) (hK : K ⊆ O) :
    D ∩ q ⁻¹' K ⊆ B ∧ q '' (D ∩ q ⁻¹' K) = K := by
  constructor
  · intro z hz
    exact hbound ⟨hz.1, hK hz.2⟩
  · apply Set.Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact hz.2
    · intro y hy
      have hmem : y ∈ q '' (D ∩ q ⁻¹' O) := by
        rw [honto]
        exact hK hy
      obtain ⟨z, hz, he⟩ := hmem
      have hzK : q z ∈ K := he.symm ▸ hy
      exact ⟨z, ⟨hz.1, hzK⟩, he⟩

/-- The closed window controls compact tests in its closure as well as
the entire open interior, which need not be compact. -/
private theorem compact_window_and_interior
    {M : Type} [TopologicalSpace M] [T2Space M]
    (q : E4 → M) (D B : Set E4) (O : Set M)
    (hc : IsCompact O)
    (hbound : D ∩ q ⁻¹' O ⊆ B)
    (honto : q '' (D ∩ q ⁻¹' O) = O) :
    (∀ K : Set M, IsCompact K → K ⊆ closure O →
      D ∩ q ⁻¹' K ⊆ B ∧ q '' (D ∩ q ⁻¹' K) = K) ∧
    D ∩ q ⁻¹' interior O ⊆ B ∧
    q '' (D ∩ q ⁻¹' interior O) = interior O := by
  have hrestrict := restrict_valid_preimages q D B O hbound honto
  refine ⟨?_, hrestrict (interior O) interior_subset⟩
  intro K _ hK
  rw [hc.isClosed.closure_eq] at hK
  exact hrestrict K hK

/-- Almost everywhere the projection gives a physical point. At this
stage it is essential to retain the universal quantifier over its frames,
even if only one frame was used to witness existence. -/
private theorem readings_on_the_restricted_measure
    {P M : Type} (val : P → M) (q : E4 → M) (X : Set E4)
    (A : P → Type u) (Frame Reads : E4 → ∀ p, A p → Prop)
    (hopen : IsOpen X)
    (hphysical : ∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, q z = val p ∧ ∃ a, Frame z p a)
    (hpoint : ∀ z ∈ X, ∀ p, q z = val p → ∀ a, Frame z p a → Reads z p a) :
    ∀ᵐ z ∂(volume : Measure E4).restrict X,
      ∃ p : P, q z = val p ∧ ∀ a, Frame z p a → Reads z p a := by
  filter_upwards [ae_restrict_mem hopen.measurableSet, hphysical] with z hz hp
  obtain ⟨p, he, _⟩ := hp
  exact ⟨p, he, hpoint z hz p he⟩

/-- Pointwise recovery uses the image of the interior, without throwing
away a null set at the selected base point. -/
private theorem frame_above_each_interior_point
    {P M : Type} (val : P → M) (q : E4 → M) (X B : Set E4) (W : Set M)
    (A : P → Type u) (Frame : E4 → ∀ p, A p → Prop)
    (hsmall : X ⊆ B) (himage : q '' X = W)
    (hframes : ∀ z ∈ B, ∀ p, q z = val p → ∃ a, Frame z p a)
    (p : P) (hp : val p ∈ W) :
    ∃ z ∈ X, q z = val p ∧ ∃ a, Frame z p a := by
  have hmem : val p ∈ q '' X := by
    rw [himage]
    exact hp
  obtain ⟨z, hz, he⟩ := hmem
  exact ⟨z, hz, he, hframes z (hsmall hz) p he⟩

theorem pointwise_physical_readings_control_both_actions_throughout_the_covered_region :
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
      (∀ k, IsCompact (O k) ∧ lifts k (O k) ⊆ B₂ ∧ q k '' lifts k (O k) = O k) →
      ∀ (Y : ι → E4 → Matrix2) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let W := fun k => interior (O k)
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, IsOpen (X k)) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (g p)) →
        IsOpen U ∧
        (∀ p ∈ U, ∀ v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
        (∀ p ∈ U, ∀ v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
        ContinuousOn (fun z : Z => (⟨z.proj, g z.proj z.snd⟩ : Z)) Z₀ ∧
        ContinuousOn (fun z : Z => (⟨z.proj, (g z.proj).symm z.snd⟩ : Z)) Z₀ := by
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
    hrows hscale hcompact Y g W X U Z₀ hopen hmatrices
  let A := fun p : P => E.Fiber p ≃ₗᵢ[ℂ] SU2Model
  let source := fun (k : ι) (z : E4) => Frame (j k) (α k z)
  have hgeometry : ∀ k,
      (∀ K : Set M, IsCompact K → K ⊆ closure (O k) →
        lifts k K ⊆ B₂ ∧ q k '' lifts k K = K) ∧
      X k ⊆ B₂ ∧ q k '' X k = W k := by
    intro k
    obtain ⟨hc, hb, he⟩ := hcompact k
    exact compact_window_and_interior (q k) (α k ⁻¹' valid (j k)) B₂ (O k) hc hb he
  have hwindows : ∀ k,
      W k ⊆ closure (O k) ∧ IsOpen (X k) ∧ X k ⊆ B₂ := by
    intro k
    have hsub : W k ⊆ O k := interior_subset
    exact ⟨hsub.trans subset_closure, hopen k, (hgeometry k).2.1⟩

  -- The two uses of the chart theorem share the scale and index.
  have hframes : ∀ k,
      (∀ z ∈ B₂, ∀ p : P, q k z = p.val →
        ∃ a : A p, source k z p a) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict (X k),
        ∃ p : P, q k z = p.val ∧ ∃ a : A p, source k z p a) := by
    intro k
    obtain ⟨ht, hα, himage⟩ := hscale k
    obtain ⟨hpoint, _, hae⟩ :=
      actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
        S hG x (j k) (R k) (A₀ k) (L k) (t k) (α k) (O k)
        (hrows k) ht hα himage (hgeometry k).1
    exact ⟨hpoint, hae (X k) (hopen k) (hgeometry k).2.1⟩

  have hinput : ∀ k,
      ContDiffOn ℝ 1 (Y k) (X k) ∧
      (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict (X k),
        ∃ p : P, q k z = p.val ∧
          ∀ a : A p, source k z p a → Reads p a (Y k z) (g p) := by
    intro k
    obtain ⟨hY, hunit, hread⟩ := hmatrices k
    refine ⟨hY, hunit, ?_⟩
    exact readings_on_the_restricted_measure (fun p : P => p.val) (q k) (X k)
      A (source k) (fun z p a => Reads p a (Y k z) (g p))
      (hopen k) (hframes k).2 hread

  obtain ⟨f, hHerm, hDet, hU, hf, hback, hreturn⟩ :=
    selected_physical_lifts_determine_one_comparison_and_both_continuous_actions
      S hG x j R A₀ L t α O hrows hscale (fun k => (hgeometry k).1)
      W Y g hwindows hinput

  -- Read both actions at exactly the same point, in exactly the same frame.
  have heq : ∀ p ∈ U, f p = g p := by
    intro p hp
    obtain ⟨k, hk⟩ := hp
    obtain ⟨z, hz, hq, a, ha⟩ :=
      frame_above_each_interior_point (fun p : P => p.val) (q k) (X k) B₂ (W k)
        A (source k) (hgeometry k).2.1 (hgeometry k).2.2 (hframes k).1 p hk
    have hleft : Reads p a (Y k z) (f p) :=
      hreturn k z hz p hq a ha
    have hright : Reads p a (Y k z) (g p) :=
      (hmatrices k).2.2 z hz p hq a ha
    apply ContinuousLinearEquiv.ext
    funext v
    exact a.injective ((hleft v).symm.trans (hright v))

  -- Equality on the base pulls back to equality of both total maps.
  have hforward : EqOn
      (fun z : Z => (⟨z.proj, g z.proj z.snd⟩ : Z))
      (fun z : Z => (⟨z.proj, f z.proj z.snd⟩ : Z)) Z₀ := by
    intro z hz
    have hp : z.proj ∈ U := hz
    exact congrArg (fun e : E.Fiber z.proj ≃L[ℂ] E.Fiber z.proj =>
      (⟨z.proj, e z.snd⟩ : Z)) (heq z.proj hp).symm
  have hinverse : EqOn
      (fun z : Z => (⟨z.proj, (g z.proj).symm z.snd⟩ : Z))
      (fun z : Z => (⟨z.proj, (f z.proj).symm z.snd⟩ : Z)) Z₀ := by
    intro z hz
    have hp : z.proj ∈ U := hz
    exact congrArg (fun e : E.Fiber z.proj ≃L[ℂ] E.Fiber z.proj =>
      (⟨z.proj, e.symm z.snd⟩ : Z)) (heq z.proj hp).symm
  refine ⟨hU, ?_, ?_, hf.congr hforward, hback.congr hinverse⟩
  · intro p hp v w
    rw [← heq p hp]
    exact hHerm p v w
  · intro p hp v w
    rw [← heq p hp]
    exact hDet p v w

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
      (∀ k, IsCompact (O k) ∧ lifts k (O k) ⊆ B₂ ∧ q k '' lifts k (O k) = O k) →
      ∀ (Y : ι → E4 → Matrix2) (g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let W := fun k => interior (O k)
        let X := fun k => lifts k (W k)
        let U := {p : P | ∃ k, p.val ∈ W k}
        let Z₀ := (fun z : Z => z.proj) ⁻¹' U
        (∀ k, IsOpen (X k)) →
        (∀ k, ContDiffOn ℝ 1 (Y k) (X k) ∧
          (∀ z ∈ X k, Y k z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          ∀ z ∈ X k, ∀ p : P, q k z = p.val →
            ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame (j k) (α k z) p A →
              Reads p A (Y k z) (g p)) →
        IsOpen U ∧
        (∀ p ∈ U, ∀ v w, E.Hermitian p (g p v) (g p w) = E.Hermitian p v w) ∧
        (∀ p ∈ U, ∀ v w, E.Determinant p (g p v) (g p w) = E.Determinant p v w) ∧
        ContinuousOn (fun z : Z => (⟨z.proj, g z.proj z.snd⟩ : Z)) Z₀ ∧
        ContinuousOn (fun z : Z => (⟨z.proj, (g z.proj).symm z.snd⟩ : Z)) Z₀ := pointwise_physical_readings_control_both_actions_throughout_the_covered_region.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPointwisePhysicalReadingsControlBothActionsThroughoutTheCoveredRegion

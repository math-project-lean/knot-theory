import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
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
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport

universe u

/-- A local right inverse pulls back full-measure assertions.  The exceptional
set itself need not be measurable. Only points where the forward map is
differentiable are included when taking its image. -/
private theorem pullback_by_local_right_inverse
    (X D : Set (Model 4))
    (f H : Model 4 → Model 4)
    (hX : IsOpen X)
    (hD : IsOpen D)
    (hmap : MapsTo H D X)
    (hinv : ∀ z ∈ D, f (H z) = z)
    (hdiff : DifferentiableOn ℝ f (H '' D))
    (P₀ : Model 4 → Prop)
    (hP : ∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z) := by
  let N := {u | u ∈ H '' D ∧ ¬ P₀ u}
  have hN : N ⊆ H '' D := fun _ hu => hu.1
  have hbad : (volume : Measure (Model 4)) {u | ¬ (u ∈ X → P₀ u)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' hX.measurableSet).mp hP)
  have hnull : (volume : Measure (Model 4)) N = 0 := by
    refine measure_mono_null ?_ hbad
    intro u hu
    have hx : u ∈ X := by
      obtain ⟨z, hz, rfl⟩ := hN hu
      exact hmap hz
    exact fun himp => hu.2 (himp hx)
  have hforward : (volume : Measure (Model 4)) (f '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (hdiff.mono hN) hnull
  apply (ae_restrict_iff' hD.measurableSet).mpr
  apply ae_iff.mpr
  refine measure_mono_null ?_ hforward
  intro z hz
  change ¬ (z ∈ D → P₀ (H z)) at hz
  have hmem : z ∈ D := by
    by_contra hn
    exact hz (fun h => False.elim (hn h))
  have hfail : ¬ P₀ (H z) := fun hp => hz (fun _ => hp)
  exact ⟨H z, ⟨⟨z, hmem, rfl⟩, hfail⟩, hinv z hmem⟩

/-- Restrict the inverse germ in the ordinary chart. Both the chart
radius and the prescribed open window are retained in the restriction. -/
private theorem inverse_window
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (X : Set (Model 4)) (y w : Model 4) (R' : ℝ)
    (hX : IsOpen X) (hy : y ∈ X)
    (hR : 0 < R')
    (hs : α y ∈ F.source) (hw : F (α y) = w)
    (hg : ContDiffOn ℝ ∞ F.symm F.target)
    (ha : ContDiff ℝ ∞ α.symm) :
    let H := fun z => α.symm (F.symm z)
    let D := F.target ∩ (Metric.ball w R' ∩ H ⁻¹' X)
    IsOpen D ∧ w ∈ D ∧ H w = y ∧
      MapsTo H D X ∧ ContDiffOn ℝ ∞ H D := by
  intro H D
  have hsub : D ⊆ F.target := fun _ hz => hz.1
  have hH : ContDiffOn ℝ ∞ H F.target :=
    ha.comp_contDiffOn hg
  have hopen : IsOpen (F.target ∩ H ⁻¹' X) :=
    hH.continuousOn.isOpen_inter_preimage F.open_target hX
  have hD : IsOpen D := by
    have heq :
        D = (F.target ∩ H ⁻¹' X) ∩ Metric.ball w R' := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩,
        fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    rw [heq]
    exact hopen.inter Metric.isOpen_ball
  have htarget : w ∈ F.target := hw ▸ F.map_source hs
  have hback : F.symm w = α y := by
    rw [← hw, F.left_inv hs]
  have hcenter : H w = y := by
    change α.symm (F.symm w) = y
    rw [hback, α.symm_apply_apply]
  have hpre : w ∈ H ⁻¹' X := by
    change H w ∈ X
    rw [hcenter]
    exact hy
  exact ⟨hD, ⟨htarget, Metric.mem_ball_self hR, hpre⟩,
    hcenter, fun _ hz => hz.2.2, hH.mono hsub⟩

/-- On the inverse image of the window the actual forward composite
takes values through the source of the partial homeomorphism. -/
private theorem forward_on_inverse_window
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (D : Set (Model 4))
    (hD : D ⊆ F.target)
    (ha : ContDiff ℝ ∞ α)
    (hf : ContDiffOn ℝ ∞ F F.source) :
    let H := fun z => α.symm (F.symm z)
    (∀ z ∈ D, F (α (H z)) = z) ∧
      DifferentiableOn ℝ (fun u => F (α u)) (H '' D) := by
  intro H
  have hcancel : ∀ z, α (H z) = F.symm z :=
    fun z => α.apply_symm_apply (F.symm z)
  have hmap : MapsTo α (H '' D) F.source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hcancel]
    exact F.map_target (hD hz)
  have hcomp : ContDiffOn ℝ ∞ (fun u => F (α u)) (H '' D) :=
    hf.comp ha.contDiffOn hmap
  refine ⟨?_, hcomp.differentiableOn (by simp)⟩
  intro z hz
  rw [hcancel]
  exact F.right_inv (hD hz)

/-- Read the projection and every section at the same inverse point.
The fiber transformation is expressed in its original direction. -/
private theorem inverse_readings
    {Y : Type} {Γ : Type*}
    (p q : Model 4 → Y) (a b : Γ → Model 4 → V)
    (α : Model 4 ≃ₜ Model 4)
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (φ : Model 4 → V ≃ₗᵢ[ℝ] V)
    (D : Set (Model 4))
    (hD : D ⊆ F.target)
    (hg : ContDiffOn ℝ ∞ F.symm F.target)
    (hφ : ContDiffOn ℝ ∞
      (fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap) F.source)
    (heq : ∀ u ∈ F.source, p u = q (F u) ∧
      ∀ γ, a γ u = φ u (b γ (F u))) :
    let H := fun z => α.symm (F.symm z)
    let τ := fun z => φ (F.symm z)
    ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
    ∀ z ∈ D, p (α (H z)) = q z ∧
      ∀ γ, a γ (α (H z)) = τ z (b γ z) := by
  intro H τ
  have hmap : MapsTo F.symm D F.source :=
    fun _ hz => F.map_target (hD hz)
  refine ⟨hφ.comp (hg.mono hD) hmap, ?_⟩
  intro z hz
  have hsource := hmap hz
  have hread := heq (F.symm z) hsource
  have hright := F.right_inv (hD hz)
  have hleft : α (H z) = F.symm z :=
    α.apply_symm_apply (F.symm z)
  rw [hright] at hread
  rw [hleft]
  exact hread

theorem an_actual_lift_has_a_smooth_local_inverse_from_the_original_centered_chart_transporting_all_sections_and_null_sets :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∃ (D : Set (Model 4)) (H : Model 4 → Model 4) (τ : Model 4 → V ≃ₗᵢ[ℝ] V),
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
        (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧
        H (χ a a) = y ∧ Set.MapsTo H D X ∧ ContDiffOn ℝ ∞ H D ∧
        ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
        (∀ P₀ : Model 4 → Prop, (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z)) ∧
        ∀ z ∈ D, q (H z) = ((χ a).symm z).val ∧
          Function.Surjective (fun γ => obs i γ (α (H z))) ∧
          (∀ γ, obs i γ (α (H z)) = τ z (obs (.inl a) γ z)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG
  intro x i R A₀ L t α X y a R' A' q B₂
  intro hi hj ht hα himage hX hsmall hy hbase
  let w := χ a a
  let Ω := Metric.ball (ctr i) R
  have hclosed : B₂ ⊆ ClosedBall := by
    intro z hz
    have hdist : dist z (0 : Model 4) < (1 / 8 : ℝ) :=
      Metric.mem_ball.mp hz
    exact Metric.mem_closedBall.mpr (hdist.le.trans (by norm_num))
  have hinside : MapsTo α X Ω := by
    intro z hz
    exact himage ⟨z, hclosed (hsmall hz), rfl⟩
  have hR : 0 < R' := hj.1
  have hordinary :
      Metric.closedBall w R' ⊆
        (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    hj.2.1
  have hw : w ∈ Metric.ball (ctr (.inl a)) R' :=
    Metric.mem_ball_self hR
  have hcenter : (χ a).symm w = a :=
    extChartAt_to_inv (I := 𝓡 4) a
  have heq : proj i (α y) = proj (.inl a) w := by
    change q y = ((χ a).symm w).val
    rw [hcenter]
    exact hbase
  obtain ⟨F, φ, r, hs, hFw, hoverlap⟩ :=
    the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section
      S hG x i (.inl a) R R' A₀ A' hi hj
      (fun _ _ => ⟨a, rfl⟩) (α y) (hinside hy) w hw heq
  obtain ⟨hF, hFinv, hφ, _, hread, _⟩ := hoverlap
  obtain ⟨hsurj, _, ha, hainv, _⟩ :=
    the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A₀ hi L t α ht hα himage
  let H := fun z => α.symm (F.symm z)
  let D := F.target ∩ (Metric.ball w R' ∩ H ⁻¹' X)
  let τ := fun z => φ (F.symm z)
  have htarget : D ⊆ F.target := fun _ hz => hz.1
  have hchart : D ⊆ (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet) :=
    fun _ hz => hordinary (Metric.ball_subset_closedBall hz.2.1)
  obtain ⟨hopen, hwD, hHy, hmap, hH⟩ :=
    inverse_window α F X y w R' hX hy hR hs hFw hFinv hainv
  obtain ⟨hright, hdiff⟩ :=
    forward_on_inverse_window α F D htarget ha hF
  obtain ⟨hτ, hsections⟩ :=
    inverse_readings (proj i) (proj (.inl a)) (obs i) (obs (.inl a))
      α F φ D htarget hFinv hφ hread
  refine ⟨D, H, τ, hopen, hwD, fun _ hz => (hchart hz).1,
    fun _ hz => (hchart hz).2, hHy, hmap, hH, hτ, ?_, ?_⟩
  · exact pullback_by_local_right_inverse X D (fun u => F (α u)) H
      hX hopen hmap hright hdiff
  intro z hz
  have hproj : proj i (α (H z)) = ((χ a).symm z).val :=
    (hsections z hz).1
  have hoff : proj i (α (H z)) ∉ range (Completion.surfaceMap disk) := by
    rw [hproj]
    exact ((χ a).symm z).property
  exact ⟨hproj, hsurj _ (hinside (hmap hz)) hoff, (hsections z hz).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport

import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport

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
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame
open private pullback_by_local_right_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOnTheSamePhysicalInverseWindowTheActualChosenLiftRetainsTheAffineShiftAndDerivative

universe u

/-- Smoothness is needed for the chosen inverse, independently of the
second germ. The normalization formula gives smoothness on the whole model. -/
private theorem smooth_normalized_inverse
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (c : Model 4)
    (α : Model 4 ≃ₜ Model 4)
    (hα : ∀ z, α z = L (L.symm c + t • z))
    (H : Model 4 → Model 4) (D₀ : Set (Model 4))
    (hH : ContDiffOn ℝ ∞ H D₀) :
    ContDiffOn ℝ ∞ (fun z => α (H z)) D₀ := by
  have hscale : ContDiff ℝ ∞ (fun z : Model 4 => t • z) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => t)).smul
      (contDiff_id : ContDiff ℝ ∞ (id : Model 4 → Model 4))
  have hshift : ContDiff ℝ ∞ (fun z : Model 4 => L.symm c + t • z) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => L.symm c)).add hscale
  have ha : ContDiff ℝ ∞ (fun z => α z) := by
    have he : (fun z => α z) = (fun z => L (L.symm c + t • z)) :=
      funext hα
    rw [he]
    exact L.contDiff.comp hshift
  exact ha.comp_contDiffOn hH

/-- The compact test for the physical overlap is taken in its source.
Both original radii apply to the closed ball, including the boundary. -/
private theorem compact_overlap_ball
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (Ω Ω' : Set (Model 4)) (c : Model 4)
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hs : c ∈ F.source) (hc : c ∈ Ω) (hf : F c ∈ Ω') :
    ∃ K : Set (Model 4), IsCompact K ∧ c ∈ interior K ∧
      K ⊆ Ω ∧ K ⊆ F.source ∧ F '' K ⊆ Ω' := by
  let U := (F.source ∩ F ⁻¹' Ω') ∩ Ω
  have hU : IsOpen U :=
    (F.continuousOn.isOpen_inter_preimage F.open_source hΩ').inter hΩ
  have hmem : c ∈ U := ⟨⟨hs, hf⟩, hc⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hmem)
  let K := Metric.closedBall c δ
  have hint : c ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds c hδ)
  have hK : K ⊆ Ω := fun _ hu => (hsub hu).2
  have hsource : K ⊆ F.source := fun _ hu => (hsub hu).1.1
  have him : F '' K ⊆ Ω' := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hsub hu).1.2
  exact ⟨K, isCompact_closedBall c δ, hint, hK, hsource, him⟩

/-- Retain the same inverse function while imposing the additional
ordinary neighborhood and the interior of the compact test. -/
private theorem restrict_chosen_inverse
    (g : Model 4 → Model 4) (w : Model 4)
    (D₀ W K : Set (Model 4))
    (hD₀ : IsOpen D₀) (hw : w ∈ D₀)
    (hW : IsOpen W) (hwW : w ∈ W)
    (hg : ContDiffOn ℝ ∞ g D₀) (hc : g w ∈ interior K) :
    ∃ D : Set (Model 4), IsOpen D ∧ w ∈ D ∧
      D ⊆ W ∧ D ⊆ D₀ ∧ MapsTo g D (interior K) := by
  let U := D₀ ∩ g ⁻¹' interior K
  have hU : IsOpen U :=
    hg.continuousOn.isOpen_inter_preimage hD₀ isOpen_interior
  have hwU : w ∈ U := ⟨hw, hc⟩
  let D := W ∩ U
  have hsub : D ⊆ D₀ := fun _ hz => hz.2.1
  have hmap : MapsTo g D (interior K) := fun _ hz => hz.2.2
  exact ⟨D, hW.inter hU, ⟨hwW, hwU⟩, inter_subset_left, hsub, hmap⟩

/-- The overlap need only be differentiable on the actual image of
the inverse. Every exceptional set for the compact test remains null
after restricting to the interior and pulling back by this inverse. -/
private theorem transfer_compact_test
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (g : Model 4 → Model 4) (D K : Set (Model 4))
    (hD : IsOpen D) (hK : K ⊆ F.source)
    (hg : MapsTo g D (interior K))
    (hfg : ∀ z ∈ D, F (g z) = z)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (P₀ : Model 4 → Prop)
    (hP : ∀ᵐ u ∂(volume : Measure (Model 4)).restrict K, P₀ u) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (g z) := by
  have himage : g '' D ⊆ F.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK (interior_subset (hg hz))
  have hdiff : DifferentiableOn ℝ F (g '' D) :=
    (hF.mono himage).differentiableOn (by simp)
  have hint : ∀ᵐ u ∂(volume : Measure (Model 4)).restrict (interior K), P₀ u :=
    ae_restrict_of_ae_restrict_of_subset interior_subset hP
  exact pullback_by_local_right_inverse (interior K) D F g
    isOpen_interior hD hg hfg hdiff P₀ hint


theorem every_lift_of_an_ordinary_center_retains_the_entire_affine_law_on_a_prescribed_smaller_inverse_window :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∀ W : Set (Model 4), IsOpen W → χ a a ∈ W →
      ∃ (D : Set (Model 4)) (H F : Model 4 → Model 4)
        (φ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V),
        let g := fun z => α (H z)
        let σ := fun z => φ (g z)
        let T₀ := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
        let e := S4StereographicMetric.basis
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ W ∧ D ⊆ (χ a).target ∧
        (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧
        H (χ a a) = y ∧ MapsTo H D X ∧ ContDiffOn ℝ ∞ H D ∧ ContDiffOn ℝ ∞ g D ∧
        ContDiffOn ℝ ∞ (fun z => T₀ (g z)) D ∧
        (∀ k, ContinuousOn (fun z => r k (g z)) D) ∧
        (∀ P₀ : Model 4 → Prop, (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z)) ∧
        (∀ z ∈ D, F (g z) = z ∧ ContDiffAt ℝ ∞ F (g z) ∧ ContDiffAt ℝ ∞ T₀ (g z) ∧
          q (H z) = ((χ a).symm z).val ∧
          (∀ γ, obs i γ (g z) = σ z (obs (.inl a) γ z)) ∧
          ∃ B : E.Fiber ((χ a).symm z) ≃ₗᵢ[ℂ] SU2Model,
            Frame i (g z) ((χ a).symm z) B) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
          (∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
            ∀ v : V, matrixRead (σ z v) = M * matrixRead v * star M) ∧
          (∀ k v, (fderiv ℝ T₀ (g z) (e k)) v = bracket (σ z v) (r k (g z))) ∧
          ∀ n k, A₀ n k (g z) =
            σ z (∑ j : Fin 4, (fderiv ℝ F (g z) (e k)) j • A' n j z) + r k (g z) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame hG
    x i R A₀ L t α O X y a R' A' q B₂ lifts
    hi hj ht hα himage hlifts hX hsmall hy hbase W hW hwW
  obtain ⟨D₀, H, τ, hD₀, hw₀, htarget, htriv, hHy, hmap, hH,
      _, hnull, hread⟩ :=
    each_chosen_lift_transports_all_readings_to_the_canonical_unitary_frame_on_a_full_ordinary_patch
      S hG x i R A₀ L t α O X y a R' A'
        hi hj ht hα himage hlifts hX hsmall hy hbase
  let g := fun z => α (H z)
  have hg : ContDiffOn ℝ ∞ g D₀ :=
    smooth_normalized_inverse L t (ctr i) α hα H D₀ hH
  -- Recover a physical germ at the same point, without replacing H.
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
  obtain ⟨hF, _, hφ, hr, hphysical, hlaw⟩ := hoverlap
  let Ω' := Metric.ball (ctr (.inl a)) R'
  have hfw : F (α y) ∈ Ω' := by
    rw [hFw]
    exact hw
  obtain ⟨K, hcompact, hc, hKΩ, hKs, hK'⟩ :=
    compact_overlap_ball F Ω Ω' (α y) Metric.isOpen_ball Metric.isOpen_ball
      hs (hinside hy) hfw
  have hgw : g w ∈ interior K := by
    change α (H (χ a a)) ∈ interior K
    rw [hHy]
    exact hc
  obtain ⟨D, hD, hwD, hDW, hsub, hgi⟩ :=
    restrict_chosen_inverse g w D₀ W K hD₀ hw₀ hW hwW hg hgw
  have hgK : MapsTo g D K := fun _ hz => interior_subset (hgi hz)
  have hgs : MapsTo g D F.source := fun _ hz => hKs (hgK hz)
  have hzt : D ⊆ (χ a).target := hsub.trans htarget
  have hFt : ∀ z ∈ D, F (g z) ∈ (χ a).target := by
    intro z hz
    have hball : F (g z) ∈ Ω' := hK' ⟨g z, hgK hz, rfl⟩
    exact (hordinary (Metric.ball_subset_closedBall hball)).1
  have hproj : ∀ z ∈ D, q (H z) = ((χ a).symm z).val :=
    fun z hz => (hread z (hsub hz)).1
  -- Equality of projections is upgraded to equality of chart arguments
  -- using both target memberships, even when the source is branched.
  have hfg : ∀ z ∈ D, F (g z) = z := by
    intro z hz
    have he : q (H z) = ((χ a).symm (F (g z))).val :=
      (hphysical (g z) (hgs hz)).1
    have hp : (χ a).symm (F (g z)) = (χ a).symm z :=
      Subtype.ext (he.symm.trans (hproj z hz))
    exact (χ a).symm.injOn (hFt z hz) (hzt hz) hp
  let T₀ := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
  have hgD : ContDiffOn ℝ ∞ g D := hg.mono hsub
  have hT : ContDiffOn ℝ ∞ (fun z => T₀ (g z)) D :=
    hφ.comp hgD hgs
  have hrD : ∀ k, ContinuousOn (fun z => r k (g z)) D := by
    intro k
    exact ((hr k).comp hgD hgs).continuousOn
  have hHnull : ∀ P₀ : Model 4 → Prop,
      (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z) := by
    intro P₀ hP
    exact ae_restrict_of_ae_restrict_of_subset hsub (hnull P₀ hP)
  refine ⟨D, H, F, φ, r, hD, hwD, hDW, hzt,
    fun z hz => htriv z (hsub hz), hHy, fun _ hz => hmap (hsub hz),
    hH.mono hsub, hgD, hT, hrD, hHnull, ?_, ?_⟩
  · intro z hz
    have hn : F.source ∈ 𝓝 (g z) := F.open_source.mem_nhds (hgs hz)
    have hsec : ∀ γ, obs i γ (g z) = φ (g z) (obs (.inl a) γ z) := by
      intro γ
      have hval := (hphysical (g z) (hgs hz)).2 γ
      rw [hfg z hz] at hval
      exact hval
    have hframe := (hread z (hsub hz)).2.2.2 ((χ a).symm z) (hproj z hz)
    exact ⟨hfg z hz, hF.contDiffAt hn, hφ.contDiffAt hn,
      hproj z hz, hsec, hframe.1⟩
  have htest := hlaw K hcompact hKΩ hKs hK'
  have htransport := transfer_compact_test F g D K hD hKs hgi hfg hF _ htest
  filter_upwards [htransport, ae_restrict_mem hD.measurableSet] with z hrow hz
  refine ⟨hrow.1, hrow.2.1, ?_⟩
  intro n k
  have he := hrow.2.2 n k
  rw [hfg z hz] at he
  exact he

end KnotHolonomy.ProofExecution20261113.OriginalOnTheSamePhysicalInverseWindowTheActualChosenLiftRetainsTheAffineShiftAndDerivative

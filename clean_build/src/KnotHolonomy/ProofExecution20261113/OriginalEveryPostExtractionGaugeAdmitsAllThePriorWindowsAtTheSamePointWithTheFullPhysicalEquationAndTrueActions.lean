import KnotHolonomy.ProofExecution20261113.OriginalAClassicalGaugeOnTheMovingWindowSuppliesTheExactSmoothPhysicalReadAndAllOrdersOfTheFirstEstimateOnTheFixedWindow
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall Ball)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped Matrix Matrix.Norms.Elementwise Classical
open OriginalAClassicalGaugeOnTheMovingWindowSuppliesTheExactSmoothPhysicalReadAndAllOrdersOfTheFirstEstimateOnTheFixedWindow OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 436000000
set_option maxRecDepth 130000
set_option synthInstance.maxHeartbeats 4200000
set_option synthInstance.maxSize 6000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPostExtractionGaugeAdmitsAllThePriorWindowsAtTheSamePointWithTheFullPhysicalEquationAndTrueActions

universe u

theorem a_matched_pair_of_lifts_supplies_a_common_prior_neighborhood_with_the_actual_classical_gauge_and_its_bounded_rows :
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
    ∀ (x : ℕ → S.Configuration) (s : ℕ → ℕ),
    let good := fun (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (A : ℕ → Fin 4 → E4 → V) =>
      SameOriginalChartRows S x i R A ∧ 0 < t ∧
      (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧ α '' ClosedBall ⊆ Metric.ball (ctr i) R
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    let correct := fun (D : Set E4) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (A : ℕ → Fin 4 → E4 → V) (n : ℕ) (a : Fin 4 → E4 → V)
      (u : E4 → SU2) (b : E4 → Fin 4 → V) =>
      let U := fun z => (u z : Matrix2)
      (∀ k, ContinuousOn (a k) D) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict D,
        ∀ k, a k z = t • ∑ d : Fin 4, (L (e k)) d • A (s n) d (α z)) ∧
      ContDiffOn ℝ 1 U D ∧
      ∀ z ∈ D, ∀ k, fderiv ℝ U z (e k) =
        U z * matrixRead (a k z) - matrixRead (b z k) * U z
    let control := fun (Z : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → Fin 4 → V) =>
      (∀ x ∈ Z, ‖f x‖ ≤ L) ∧
      (∀ x ∈ Z, ∀ y ∈ Z, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ Z, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ Z, ∀ y ∈ Z, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    ∀ (i j : I) (R R' : ℝ) (L L' : E4 ≃L[ℝ] E4) (t t' : ℝ) (α β : E4 ≃ₜ E4)
        (A B : ℕ → Fin 4 → E4 → V),
      good i R L t α A → good j R' L' t' β B →
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
    ∀ (O : Set E4) (z y : E4), IsOpen O → O ⊆ B₂ → z ∈ B₂ → y ∈ O →
      proj i (α z) = proj j (β y) →
    ∀ (p : ℝ) (nextStep : Prop), 0 < p → p ≤ 1 →
    ∀ (a : ℕ → Fin 4 → E4 → V) (u : ℕ → E4 → SU2) (b : ℕ → E4 → Fin 4 → V),
      (∀ n, correct O L' t' β B n (a n) (u n) (b n)) →
      (∀ K : Set E4, IsCompact K → K ⊆ O → ∃ C : ℝ, 0 < C ∧ ∀ n, control K p nextStep C (b n)) →
    ∃ (W : Set E4) (F H : OpenPartialHomeomorph E4 E4) (σ : E4 → V ≃ₗᵢ[ℝ] V)
      (a₀ : ℕ → Fin 4 → E4 → V) (u₀ : ℕ → E4 → SU2) (b₀ : ℕ → E4 → Fin 4 → V) (C : ℝ),
      IsOpen W ∧ z ∈ W ∧ W ⊆ B₂ ∧ W ⊆ H.source ∧ H z = y ∧ MapsTo H W O ∧
      H.source = α ⁻¹' F.source ∧ H.target = β ⁻¹' F.target ∧
      (∀ x, β (H x) = F (α x)) ∧
      (∀ x ∈ F.source, proj i x = proj j (F x)) ∧
      (∀ x ∈ H.source, ∀ γ, obs i γ (α x) = σ x (obs j γ (β (H x)))) ∧
      ContDiffOn ℝ ∞ F.symm F.target ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) H.source ∧
      0 < C ∧ ∀ n, correct W L t α A n (a₀ n) (u₀ n) (b₀ n) ∧
        control W p nextStep C (b₀ n) ∧
        ∀ x ∈ W, ∀ v, actualAd (u₀ n x) (σ x v) = σ x (actualAd (u n (H x)) v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x s good B₂ e correct control
    i j R R' L L' t t' α β A B hi hj horient O z y hO hOB hz hy hmatch
    p step hp hp1 a u b hcorrect hbound
  obtain ⟨hA, ht, hα, ha⟩ := hi
  obtain ⟨hB, ht', hβ, hb⟩ := hj
  have hsmall : B₂ ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hclosed : B₂ ⊆ ClosedBall := hsmall.trans Metric.ball_subset_closedBall
  have ha' : α '' B₂ ⊆ Metric.ball (ctr i) R := (Set.image_mono hclosed).trans ha
  have hb' : β '' B₂ ⊆ Metric.ball (ctr j) R' := (Set.image_mono hclosed).trans hb
  obtain ⟨F, τ, r, hsrc, hfy, hphysical⟩ :=
    the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section
      S hG x i j R R' A B hA hB horient (α z) (ha' ⟨z, hz, rfl⟩)
        (β y) (hb' ⟨y, hOB hy, rfl⟩) hmatch
  obtain ⟨H, σ, D, hs, htarget, hcomm, _, _, hH, hHi, hσ, hD, hobs, hbuffer⟩ :=
    the_same_physical_pair_normalizes_with_its_full_observed_frame_and_all_affine_equalities_on_every_buffer
      (proj i) (proj j) (obs i) (obs j) (Metric.ball (ctr i) R) (Metric.ball (ctr j) R')
      A B L L' (ctr i) (ctr j) t t' α β ht ht' hα hβ ha' hb' F τ r hphysical
  have hzH : z ∈ H.source := by rw [hs]; exact hsrc
  have hzy : H z = y := β.injective ((hcomm z).trans hfy)
  -- The larger open ball carries the physical equation and the null-set pullback.
  have hn : (B₂ ∩ H.source) ∩ H ⁻¹' O ∈ 𝓝 z := by
    refine inter_mem (inter_mem (Metric.isOpen_ball.mem_nhds hz)
      (H.open_source.mem_nhds hzH)) ?_
    exact (H.continuousAt hzH).preimage_mem_nhds (hO.mem_nhds (hzy.symm ▸ hy))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let U := Metric.ball z δ
  have ho : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self hδ
  have hcl : closure U ⊆ (B₂ ∩ H.source) ∩ H ⁻¹' O :=
    Metric.closure_ball_subset_closedBall.trans hδsub
  have hclS : closure U ⊆ B₂ ∩ H.source := fun _ hx => (hcl hx).1
  have hclO : H '' closure U ⊆ O := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hcl hw).2
  have hUS : U ⊆ H.source := fun _ hw => (hclS (subset_closure hw)).2
  have hUB : U ⊆ B₂ := fun _ hw => (hclS (subset_closure hw)).1
  have hUO : MapsTo H U O := fun _ hw => (hcl (subset_closure hw)).2
  obtain ⟨hframe, hder, hrows⟩ := hbuffer U ho hclS (hclO.trans hOB)
  have hae :=
    (one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      H U hH hHi ho (hUB.trans hsmall) (fun _ hw => (hclS hw).2)).2.2.2.1
  obtain ⟨hcont, hcontrol, hgauge⟩ :=
    one_smooth_affine_pullback_transports_the_whole_classical_equation_and_the_actual_gauge_action_with_the_same_holder_orders
      U O H σ D ho hO hUO (hH.mono hUS) (hσ.mono hUS) (fun k => (hD k).mono hUS)
        hframe hder
  -- Fix the inner compact ball before making any choices indexed by n.
  obtain ⟨ρ, hρ, hKU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hzU)
  let K := Metric.closedBall z ρ
  let W := Metric.ball z ρ
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hWU := hWK.trans hKU
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKO : H '' K ⊆ O := by
    rintro _ ⟨w, hw, rfl⟩
    exact hUO (hKU hw)
  obtain ⟨M, hM, hbM⟩ :=
    hbound (H '' K) (hK.image_of_continuousOn (H.continuousOn.mono (hKU.trans hUS))) hKO
  obtain ⟨N, hN, hNall⟩ :=
    hcontrol K hK (convex_closedBall _ _) hKU p step M hp hp1 hM.le
  let pull := fun (f : E4 → Fin 4 → V) (w : E4) (k : Fin 4) =>
    σ w (∑ l : Fin 4, (fderiv ℝ (fun q => H q) w (e k)).ofLp l • f (H w) l) + D k w
  let a' := fun (n : ℕ) (w : E4) (k : Fin 4) => a n k w
  let a₀ := fun n k w => pull (a' n) w k
  let b₀ := fun n => pull (b n)
  choose u₀ hu₀ using fun n => hgauge (u n) (a' n) (b n)
    (hcorrect n).2.2.1 (hcorrect n).2.2.2
  refine ⟨W, F, H, σ, a₀, u₀, b₀, N, Metric.isOpen_ball, Metric.mem_ball_self hρ,
    hWU.trans hUB, hWU.trans hUS, hzy, hUO.mono_left hWU, hs, htarget, hcomm,
    fun w hw => (hphysical.2.2.2.2.1 w hw).1, hobs, hphysical.2.1, hHi, hσ, hN, ?_⟩
  intro n
  obtain ⟨hcn, heqn, had⟩ := hu₀ n
  refine ⟨⟨fun k => (hcont (a' n) (hcorrect n).1 k).mono hWU, ?_, hcn.mono hWU,
    fun w hw => heqn w (hWU hw)⟩, ?_, fun w hw => had w (hWU hw)⟩
  · have hpull := hae (fun w => ∀ k, a n k w =
        t' • ∑ d : Fin 4, (L' (e k)) d • B (s n) d (β w))
        (ae_restrict_of_ae_restrict_of_subset hclO (hcorrect n).2.1)
    apply ae_restrict_of_ae_restrict_of_subset hWU
    filter_upwards [hpull, hrows (s n)] with w hw hrow
    intro k
    have hv : a' n (H w) = (fun l => t' • ∑ d : Fin 4,
        (L' (e l)) d • B (s n) d (β (H w))) := funext hw
    unfold a₀ pull
    rw [hv]
    exact (hrow k).symm
  · obtain ⟨hv, hi', hd⟩ := hNall (b n) (hbM n)
    refine ⟨fun w hw => hv w (hWK hw),
      fun w hw q hq => hi' w (hWK hw) q (hWK hq), ?_⟩
    intro hstep
    exact ⟨fun w hw => (hd hstep).1 w (hWK hw),
      fun w hw q hq => (hd hstep).2 w (hWK hw) q (hWK hq)⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryPostExtractionGaugeAdmitsAllThePriorWindowsAtTheSamePointWithTheFullPhysicalEquationAndTrueActions

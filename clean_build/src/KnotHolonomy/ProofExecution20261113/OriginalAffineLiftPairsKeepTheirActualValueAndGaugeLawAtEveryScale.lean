import KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale.SamePhysicalOverlap {X : Type} {Γ : Type*}
    (p q : E4 → X) (a b : Γ → E4 → V) (Ω Ω' : Set E4)
    (A B : ℕ → Fin 4 → E4 → V)
    (F : OpenPartialHomeomorph E4 E4) (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V) : Prop :=
    let e := S4StereographicMetric.basis
    let T := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
    let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => F y) z (e i)).ofLp j
    ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
    ContDiffOn ℝ ∞ T F.source ∧ (∀ i, ContDiffOn ℝ ∞ (r i) F.source) ∧
    (∀ z ∈ F.source, p z = q (F z) ∧ ∀ v, a v z = τ z (b v (F z))) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ Ω → K ⊆ F.source → F '' K ⊆ Ω' →
      ∀ᵐ z ∂(volume : Measure E4).restrict K,
        (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D) ∧
        (∀ i v, (fderiv ℝ T z (e i)) v = bracket (τ z v) (r i z)) ∧
        ∀ n i, A n i z = τ z (∑ j, P i j z • B n j (F z)) + r i z

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale

universe u

/-- The normalized buffer supplies both unit-ball inclusions needed by the
change of variables, including the image of its entire closure. -/
private theorem normalized_buffer
    (H : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (hs : closure O ⊆ Metric.ball 0 (1 / 8 : ℝ) ∩ H.source)
    (ht : H '' closure O ⊆ Metric.ball 0 (1 / 8 : ℝ)) :
    IsCompact (closure O) ∧
    O ⊆ Ball ∧
    closure O ⊆ H.source ∧
    H '' closure O ⊆ Ball := by
  have hcore : closure O ⊆ Metric.ball 0 (1 / 8 : ℝ) := by
    intro x hx
    exact (hs hx).1
  have hsource : closure O ⊆ H.source := by
    intro x hx
    exact (hs hx).2
  have hclosed : closure O ⊆ Metric.closedBall 0 (1 / 8 : ℝ) :=
    hcore.trans Metric.ball_subset_closedBall
  have hcompact : IsCompact (closure O) :=
    (isCompact_closedBall (0 : E4) (1 / 8 : ℝ)).of_isClosed_subset
      isClosed_closure hclosed
  have hsmall : Metric.ball (0 : E4) (1 / 8 : ℝ) ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num)
  have hinside : O ⊆ Ball :=
    subset_closure.trans (hcore.trans hsmall)
  exact ⟨hcompact, hinside, hsource, ht.trans hsmall⟩

/-- Pull the closed test back to the physical overlap. Both physical
containments refer to the one compact set on which the data are supplied. -/
private theorem physical_test
    (F H : OpenPartialHomeomorph E4 E4)
    (α β : E4 ≃ₜ E4) (D Ω Ω' : Set E4)
    (ha : α '' D ⊆ Ω) (hb : β '' D ⊆ Ω')
    (hs : H.source = α ⁻¹' F.source)
    (hf : ∀ x, β (H x) = F (α x))
    (K : Set E4) (hk : IsCompact K)
    (hleft : K ⊆ D ∩ H.source) (hright : H '' K ⊆ D) :
    IsCompact (α '' K) ∧
    α '' K ⊆ Ω ∧
    α '' K ⊆ F.source ∧
    F '' (α '' K) ⊆ Ω' := by
  have hcompact : IsCompact (α '' K) :=
    hk.image α.continuous
  have hdomain : α '' K ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact ha ⟨x, (hleft hx).1, rfl⟩
  have hsource : α '' K ⊆ F.source := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : x ∈ H.source := (hleft hx).2
    rw [hs] at hmem
    exact hmem
  have htarget : F '' (α '' K) ⊆ Ω' := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hmem : H x ∈ D := hright ⟨x, hx, rfl⟩
    exact hb ⟨H x, hmem, hf x⟩
  exact ⟨hcompact, hdomain, hsource, htarget⟩

/-- Pointwise evaluation uses the full physical source, even away from
the smaller balls used in the measure-theoretic assertions. -/
private theorem all_observations
    {X : Type} {Γ : Type u}
    (p q : E4 → X) (a b : Γ → E4 → V)
    (F H : OpenPartialHomeomorph E4 E4)
    (α β : E4 ≃ₜ E4)
    (τ σ : E4 → V ≃ₗᵢ[ℝ] V)
    (hs : H.source = α ⁻¹' F.source)
    (hf : ∀ x, β (H x) = F (α x))
    (hσ : ∀ x, σ x = τ (α x))
    (hobs : ∀ y ∈ F.source,
      p y = q (F y) ∧ ∀ v, a v y = τ y (b v (F y))) :
    (∀ x ∈ H.source, p (α x) = q (β (H x))) ∧
    (∀ x ∈ H.source, ∀ v, a v (α x) = σ x (b v (β (H x)))) := by
  have hmem (x : E4) (hx : x ∈ H.source) : α x ∈ F.source := by
    rw [hs] at hx
    exact hx
  constructor
  · intro x hx
    have hp := (hobs (α x) (hmem x hx)).1
    calc
      p (α x) = q (F (α x)) := hp
      _ = q (β (H x)) := congrArg q (hf x).symm
  · intro x hx v
    have hv := (hobs (α x) (hmem x hx)).2 v
    calc
      a v (α x) = τ (α x) (b v (F (α x))) := hv
      _ = σ x (b v (β (H x))) := by rw [hσ x, hf x]

/-- Project the joint physical law on a fixed compact test to the frame
law and each of the sampled connection laws with the same restriction. -/
private theorem physical_laws
    (F : OpenPartialHomeomorph E4 E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (A B : ℕ → Fin 4 → E4 → V) (K : Set E4) :
    let e := S4StereographicMetric.basis
    let T := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
    let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => F y) z (e i)).ofLp j
    let η := (volume : Measure E4).restrict K
    let U := fun z => ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
      ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D
    let W := fun z => ∀ i v,
      (fderiv ℝ T z (e i)) v = bracket (τ z v) (r i z)
    let C := fun n z => ∀ i,
      A n i z = τ z (∑ j, P i j z • B n j (F z)) + r i z
    (∀ᵐ z ∂η, U z ∧ W z ∧ ∀ n, C n z) →
    (∀ᵐ z ∂η, U z ∧ W z) ∧
    ∀ n, ∀ᵐ z ∂η, C n z := by
  intro e T P η U W C hall
  constructor
  · filter_upwards [hall] with z hz
    exact ⟨hz.1, hz.2.1⟩
  · intro n
    filter_upwards [hall] with z hz
    exact hz.2.2 n

/-- The pullback of each row is fixed pointwise. Restricting the measure
after identifying all samples allows the same row witness on every buffer. -/
private theorem sample_pullback
    (L : E4 ≃L[ℝ] E4) (t : ℝ)
    (α : E4 ≃ₜ E4) (A : ℕ → Fin 4 → E4 → V) :
    let e := S4StereographicMetric.basis
    let pull := fun (v : Fin 4 → V) (i : Fin 4) =>
      t • ∑ k : Fin 4, (L (e i)).ofLp k • v k
    let A₀ := fun (n : ℕ) (i : Fin 4) x =>
      t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α x)
    ∀ n i, A₀ n i =ᵐ[μ] fun x =>
      pull (fun k => A n k (α x)) i := by
  intro e pull A₀ n i
  exact Filter.Eventually.of_forall (fun _ => rfl)

theorem the_same_physical_pair_normalizes_with_its_full_observed_frame_and_all_affine_equalities_on_every_buffer :
  ∀ {X : Type} {Γ : Type u} (p q : E4 → X) (a b : Γ → E4 → V) (Ω Ω' : Set E4)
    (A B : ℕ → Fin 4 → E4 → V)
    (L L' : E4 ≃L[ℝ] E4) (c c' : E4) (t t' : ℝ) (α β : E4 ≃ₜ E4),
    let D : Set E4 := Metric.ball 0 (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    let A₀ := fun (n : ℕ) (i : Fin 4) x => t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α x)
    let B₀ := fun (n : ℕ) (i : Fin 4) x => t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β x)
    0 < t → 0 < t' →
    (∀ x, α x = L (L.symm c + t • x)) → (∀ y, β y = L' (L'.symm c' + t' • y)) →
    α '' D ⊆ Ω → β '' D ⊆ Ω' →
    ∀ (F : OpenPartialHomeomorph E4 E4) (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
      SamePhysicalOverlap p q a b Ω Ω' A B F τ r →
      ∃ (H : OpenPartialHomeomorph E4 E4) (σ : E4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → E4 → V),
        H.source = α ⁻¹' F.source ∧ H.target = β ⁻¹' F.target ∧
        (∀ z, β (H z) = F (α z)) ∧ (∀ z, σ z = τ (α z)) ∧
        (∀ z ∈ H.source, p (α z) = q (β (H z))) ∧
        let T := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
        let P := fun (i j : Fin 4) z => (fderiv ℝ (fun y => H y) z (e i)).ofLp j
        ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
        ContDiffOn ℝ ∞ T H.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) H.source) ∧
        (∀ z ∈ H.source, ∀ v, a v (α z) = σ z (b v (β (H z)))) ∧
        ∀ O : Set E4, IsOpen O → closure O ⊆ D ∩ H.source → H '' closure O ⊆ D →
          let η := (volume : Measure E4).restrict O
          (∀ᵐ z ∂η, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
            ∀ v : V, matrixRead (σ z v) = M * matrixRead v * star M) ∧
          (∀ᵐ z ∂η, ∀ i v, (fderiv ℝ T z (e i)) v = bracket (σ z v) (R i z)) ∧
          ∀ n, ∀ᵐ z ∂η, ∀ i, A₀ n i z =
            σ z (∑ j, P i j z • B₀ n j (H z)) + R i z := by
  intro X Γ p q a b Ω Ω' A B L L' c c' t t' α β
  intro D e A₀ B₀ ht ht' hα hβ hΩ hΩ' F τ r hphysical
  have ha : (α : E4 → E4) = (fun x => L (L.symm c + t • x)) :=
    funext hα
  have hb : (β : E4 → E4) = (fun x => L' (L'.symm c' + t' • x)) :=
    funext hβ
  unfold SamePhysicalOverlap at hphysical
  obtain ⟨hF, hFi, hT, hr, hobs, htests⟩ := hphysical

  -- Identify both charts simultaneously before using the overlap test.
  -- In particular the target row must be pulled back by β, even when
  -- the source and target use distinct centers and scales.
  have hchange :=
    the_normalized_change_supplies_the_same_actual_frame_derivative_and_connection_difference_almost_everywhere
      F L L' c c' t t' ht ht' hF hFi τ r hT hr
  -- Rewrite the two function arguments before extracting the normalized
  -- map, so the compact test and both row formulas use the given charts.
  rw [← ha, ← hb] at hchange
  obtain ⟨H, hs, htgt, hfwd, _, hH, hHi, hσsmooth, hRsmooth, hlaw⟩ :=
    hchange

  let σ : E4 → V ≃ₗᵢ[ℝ] V := fun x => τ (α x)
  let R : Fin 4 → E4 → V := fun i x =>
    t • ∑ j : Fin 4, (L (e i)).ofLp j • r j (α x)
  have hσ : ∀ x, σ x = τ (α x) := fun _ => rfl
  obtain ⟨hbase, hframe⟩ :=
    all_observations p q a b F H α β τ σ hs hfwd hσ hobs
  refine ⟨H, σ, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs
  · exact htgt
  · exact hfwd
  · exact hσ
  · exact hbase
  intro T P
  have hTσ : ContDiffOn ℝ ∞ T H.source := hσsmooth
  have hR : ∀ i, ContDiffOn ℝ ∞ (R i) H.source := hRsmooth
  refine ⟨hH, hHi, hTσ, hR, hframe, ?_⟩

  intro O ho hleft hright η
  obtain ⟨hk, hball, hsrc, htarget⟩ :=
    normalized_buffer H O hleft hright
  -- The physical law is evaluated on the image of the closure, even
  -- though the final equalities use volume restricted to the open set.
  obtain ⟨hcompact, hdom, hsource, himage⟩ :=
    physical_test F H α β D Ω Ω' hΩ hΩ' hs hfwd
      (closure O) hk hleft hright
  let physicalMeasure :=
    (volume : Measure E4).restrict (α '' closure O)
  let physicalFrame := fun z =>
    (τ z).toContinuousLinearEquiv.toContinuousLinearMap
  let physicalJac := fun (i j : Fin 4) z =>
    (fderiv ℝ (fun y => F y) z (e i)).ofLp j
  have hjoint :
      ∀ᵐ z ∂physicalMeasure,
        (∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
          ∀ v : V, matrixRead (τ z v) = M * matrixRead v * star M) ∧
        (∀ i v, (fderiv ℝ physicalFrame z (e i)) v =
          bracket (τ z v) (r i z)) ∧
        ∀ n i, A n i z =
          τ z (∑ j, physicalJac i j z • B n j (F z)) + r i z :=
    htests (α '' closure O) hcompact hdom hsource himage
  obtain ⟨hphysicalFrame, hphysicalRows⟩ :=
    physical_laws F τ r A B (α '' closure O) hjoint
  have hsample (m : ℕ) :
      ∀ᵐ z ∂physicalMeasure, ∀ i,
        A m i z = τ z (∑ j, physicalJac i j z • B m j (F z)) + r i z :=
    hphysicalRows m

  obtain ⟨hunitary, hderivative, hconnection⟩ :=
    hlaw O ho hball hsrc hphysicalFrame
  constructor
  · exact hunitary
  constructor
  · exact hderivative
  intro n

  -- Identify the prescribed coefficients before applying the row law.
  have hA (i : Fin 4) :
      A₀ n i =ᵐ[μ] fun x =>
        t • ∑ k : Fin 4, (L (e i)).ofLp k • A n k (α x) :=
    sample_pullback L t α A n i
  have hB (i : Fin 4) :
      B₀ n i =ᵐ[μ] fun x =>
        t' • ∑ k : Fin 4, (L' (e i)).ofLp k • B n k (β x) :=
    sample_pullback L' t' β B n i
  have hrows :
      ∀ᵐ z ∂η, ∀ i, A₀ n i z =
        σ z (∑ j, P i j z • B₀ n j (H z)) + R i z :=
    hconnection (A n) (B n) (A₀ n) (B₀ n)
      (hsample n) hA hB htarget
  exact hrows

end KnotHolonomy.ProofExecution20261113.OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale

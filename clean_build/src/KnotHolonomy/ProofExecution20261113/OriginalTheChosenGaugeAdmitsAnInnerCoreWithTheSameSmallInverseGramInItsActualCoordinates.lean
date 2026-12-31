import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenGaugeAdmitsAnInnerCoreWithTheSameSmallInverseGramInItsActualCoordinates

private theorem smooth_metric_from_entries
    (G : MetricField)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z => G z i j)) :
    ContDiff ℝ ∞ G := by
  let term := fun (i j : Fin 4) (z : E4) =>
    G z i j • (Matrix.single i j 1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hterm : ∀ i j, ContDiff ℝ ∞ (term i j) := by
    intro i j
    exact (hG i j).smul contDiff_const
  have hrow : ∀ i, ContDiff ℝ ∞ (fun z => ∑ j, term i j z) := by
    intro i
    exact ContDiff.sum (f := term i) fun j _ => hterm i j
  have hsum : ContDiff ℝ ∞ (fun z => ∑ i, ∑ j, term i j z) :=
    ContDiff.sum (f := fun i z => ∑ j, term i j z) fun i _ => hrow i
  have heq : G = (fun z => ∑ i, ∑ j, term i j z) := by
    funext z
    simpa only [term, Matrix.smul_single, smul_eq_mul, mul_one] using
      Matrix.matrix_eq_sum_single (G z)
  exact heq.symm ▸ hsum

private theorem inverse_entries_at_center
    (G : MetricField)
    (hG : ContDiff ℝ ∞ G)
    (hzero : G 0 = 1)
    (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ z : E4 in 𝓝 0, ∀ i j : Fin 4,
      |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (G z)⁻¹ i j| ≤ θ := by
  have hdet : (G 0).det ≠ 0 := by
    rw [hzero, Matrix.det_one]
    exact one_ne_zero
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) (G 0).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hinv : ContinuousAt (fun z : E4 => (G z)⁻¹) 0 :=
    (continuousAt_matrix_inv (G 0) hscalar).comp hG.continuous.continuousAt
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have hentry : ContinuousAt (fun z : E4 => (G z)⁻¹ i j) 0 :=
    (continuous_id.matrix_elem i j).continuousAt.comp hinv
  have hdist : ∀ᶠ z : E4 in 𝓝 0, dist ((G z)⁻¹ i j) ((G 0)⁻¹ i j) < θ :=
    Metric.tendsto_nhds.mp hentry θ hθ
  filter_upwards [hdist] with z hz
  rw [dist_comm, Real.dist_eq, hzero, inv_one] at hz
  exact hz.le

private theorem closed_core_geometry
    (r : ℝ) (hr : r < 1 / 8) :
    Metric.closedBall (0 : E4) r ⊆ Ball ∧
    Metric.closedBall (0 : E4) r ⊆ ClosedBall ∧
    Metric.closedBall (0 : E4) r ⊆
      {z : E4 | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
  have hr₁ : r < 1 := hr.trans (by norm_num)
  have hball : Metric.closedBall (0 : E4) r ⊆ Ball := by
    intro z hz
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hr₁)
  have hclosed : Metric.closedBall (0 : E4) r ⊆ ClosedBall :=
    hball.trans Metric.ball_subset_closedBall
  refine ⟨hball, hclosed, ?_⟩
  intro z hz i
  have hz₁ : ‖z‖ < 1 := by
    simpa only [dist_zero_right] using Metric.mem_ball.mp (hball hz)
  have hcoord : |z.ofLp i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  exact abs_lt.mp (hcoord.trans_lt (hz₁.trans hπ))

private theorem choose_closed_metric_core
    (h G : MetricField)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z => G z i j))
    (hpos : ∀ z ∈ ClosedBall, (G z).PosDef)
    (heq : ∀ z ∈ ClosedBall, h z = G z)
    (hzero : h 0 = 1)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (h z)⁻¹ i j| ≤ θ := by
  have h₀ : (0 : E4) ∈ ClosedBall :=
    Metric.mem_closedBall_self zero_le_one
  have hG₀ : G 0 = 1 := (heq 0 h₀).symm.trans hzero
  have hsmooth : ContDiff ℝ ∞ G := smooth_metric_from_entries G hG
  let good : Set E4 := {z | ∀ i j : Fin 4,
    |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (G z)⁻¹ i j| ≤ θ}
  have hgood : good ∈ 𝓝 (0 : E4) :=
    inverse_entries_at_center G hsmooth hG₀ θ hθ
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
  let r : ℝ := min s (1 / 16)
  have hr : 0 < r := lt_min hs (by norm_num)
  have hrs : r ≤ s := min_le_left _ _
  have hr₈ : r < 1 / 8 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨hball, hclosed, hbox⟩ := closed_core_geometry r hr₈
  have hsmall : Metric.closedBall (0 : E4) r ⊆ good :=
    (Metric.closedBall_subset_closedBall hrs).trans hsub
  have hsmooth' : ContDiffOn ℝ ∞ h (Metric.ball 0 r) := by
    apply hsmooth.contDiffOn.congr
    intro z hz
    exact heq z (hclosed (Metric.ball_subset_closedBall hz))
  refine ⟨r, hr, hr₈, hball, hbox, hsmooth', ?_⟩
  intro z hz
  have hz' : z ∈ ClosedBall := hclosed hz
  rw [heq z hz']
  exact ⟨hpos z hz', hsmall hz⟩

private theorem lift_smaller_center
    (α : E4 ≃ₜ E4) (c : E4) (hcenter : α 0 = c)
    (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ ∧
      Metric.closedBall c η ⊆ α '' Metric.ball 0 (r / 4) := by
  have hquarter : 0 < r / 4 := div_pos hr (by norm_num)
  have hmem : c ∈ α '' Metric.ball 0 (r / 4) :=
    ⟨0, Metric.mem_ball_self hquarter, hcenter⟩
  have hopen : IsOpen (α '' Metric.ball 0 (r / 4)) :=
    α.isOpenMap _ Metric.isOpen_ball
  have hnhds : α '' Metric.ball 0 (r / 4) ∈ 𝓝 c :=
    hopen.mem_nhds hmem
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
  have hmin : 0 < min s ρ := lt_min hs hρ
  have hle : min s ρ ≤ ρ := min_le_right _ _
  have hinc : Metric.closedBall c (min s ρ) ⊆ Metric.closedBall c s :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  exact ⟨min s ρ, hmin, hle, hinc.trans hsub⟩

theorem every_selected_physical_gauge_keeps_all_its_data_on_a_smaller_core_with_arbitrarily_small_inverse_gram_error :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    SameSelectedPhysicalGauge m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ θ : ℝ, 0 < θ →
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    ∃ r η : ℝ, 0 < r ∧ r < 1 / 8 ∧ 0 < η ∧ η ≤ ρ ∧
      Metric.closedBall c η ⊆ α '' Metric.ball 0 (r / 4) ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆ {z : E4 | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧ h 0 = 1 ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j - (h z)⁻¹ i j| ≤ θ) ∧
      SameSelectedPhysicalGauge m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α η vs Us as_ := by
  intro _ _ m basisColor X tr δ C E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ hselected θ hθ P h
  obtain ⟨hsign, hdet, hdeck, hcenter, hmeas, hcont, hdiff, hpos,
    hcov, M, hM, hbound, e, he, hα, hforward, hbackward, hα₀,
    hρ, houter, hdata⟩ := hselected
  have hrestrict : ∀ η : ℝ, 0 < η → η ≤ ρ →
      SameSelectedPhysicalGauge m basisColor X tr δ C E Q C₃ C₆ C_sec
        ν ell sgn₀ c K U g A J L t α η vs Us as_ := by
    intro η hη hηρ
    have hsub : Metric.closedBall c η ⊆ Metric.closedBall c ρ :=
      Metric.closedBall_subset_closedBall hηρ
    have houter' : Metric.closedBall c η ⊆ α '' Metric.ball 0 (1 / 8 : ℝ) :=
      hsub.trans houter
    exact ⟨hsign, hdet, hdeck, hcenter, hmeas, hcont, hdiff, hpos,
      hcov, M, hM, hbound, e, he, hα, hforward, hbackward, hα₀,
      hη, houter', hdata⟩
  obtain ⟨hchange, ht, ht₁, hdomain, G, H, d, normal, hG, hagree,
    hremaining⟩ := hdata
  let x₀ := L.symm c
  let ψ := fun z : E4 => x₀ + t • z
  let g₀ := fun y : E4 => Pᵀ * (g (L y) * P)
  have hnormalize : g₀ x₀ = 1 := hcenter
  have hψ : ψ 0 = x₀ := by
    simp only [ψ, smul_zero, add_zero]
  have hchart : ∀ z : E4, α z = L (ψ z) := by
    intro z
    exact congrFun hα z
  have hpullback : ∀ z : E4, h z = g₀ (ψ z) := by
    intro z
    change Pᵀ * (g (α z) * P) = Pᵀ * (g (L (ψ z)) * P)
    rw [hchart z]
  have hzero : h 0 = 1 := by
    rw [hpullback 0, hψ]
    exact hnormalize
  have hpositive : ∀ z ∈ ClosedBall, (G z).PosDef := by
    intro z hz
    exact (hagree z hz).1
  have hequal : ∀ z ∈ ClosedBall, h z = G z := by
    intro z hz
    have hlocal : G z = g₀ (ψ z) := (hagree z hz).2.1
    exact (hpullback z).trans hlocal.symm
  obtain ⟨r, hr, hr₈, hball, hbox, hsmooth, hinv⟩ :=
    choose_closed_metric_core h G hG hpositive hequal hzero θ hθ
  obtain ⟨η, hη, hηρ, hlift⟩ :=
    lift_smaller_center α c hα₀ r ρ hr hρ
  exact ⟨r, η, hr, hr₈, hη, hηρ, hlift, hball, hbox, hsmooth,
    hzero, hinv, hrestrict η hη hηρ⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenGaugeAdmitsAnInnerCoreWithTheSameSmallInverseGramInItsActualCoordinates

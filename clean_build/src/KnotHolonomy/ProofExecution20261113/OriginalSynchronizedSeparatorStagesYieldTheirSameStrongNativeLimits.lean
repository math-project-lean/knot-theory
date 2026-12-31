import KnotHolonomy.ProofExecution20261113.OriginalSeparatorGoodCoverHasItsActualSynchronizedCoulombStages
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombStagesYieldTheirNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorStagesYieldTheirSameStrongNativeLimits

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate
  (E4 V MetricField Ball ClosedBall Sphere μ σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
  (BoundaryTrace metricDelta traceNormal)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead curvatureRow)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge
  (integerDeck integerLift integerRotationEntry)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (positiveProjectedPair nativePairRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)


open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

set_option Elab.async false
set_option maxRecDepth 4096

private theorem d196_chart_geometry :
    let Kchart := Metric.closedBall (0 : E4) (5 / 32)
    let Ochart := Metric.ball (0 : E4) (9 / 64)
    let Pstar := Metric.closedBall (0 : E4) (1 / 8)
    IsCompact Kchart ∧ IsOpen Ochart ∧ Ochart ⊆ Kchart ∧
    Kchart ⊆ OriginalGoodBallCoulombHasItsSameHolderFields.innerBall ∧
    IsCompact Pstar ∧ Pstar ⊆ Ochart ∧
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
      (∀ x ∈ Pstar, χ x = 1 ∧
        ∀ j : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) := by
  dsimp only
  refine ⟨isCompact_closedBall _ _, Metric.isOpen_ball, ?_, ?_,
    isCompact_closedBall _ _, Metric.closedBall_subset_ball (by norm_num), ?_⟩
  · exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  · exact Metric.closedBall_subset_ball (show (5 / 32 : ℝ) < 1 / 4 by norm_num)
  · let bump : ContDiffBump (0 : E4) := ⟨33 / 256, 35 / 256, by norm_num, by norm_num⟩
    refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_, ?_⟩
    · rw [bump.tsupport_eq]
      exact Metric.closedBall_subset_ball (by norm_num [bump])
    · intro x hx
      have hInside : x ∈ Metric.ball (0 : E4) bump.rIn :=
        Metric.closedBall_subset_ball (by norm_num [bump]) hx
      have hGerm : (bump : E4 → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        bump.eventuallyEq_one_of_mem_ball hInside
      refine ⟨bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hInside), fun j => ?_⟩
      rw [hGerm.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem d196_finite_diagonal {α : Type*} (centers : Finset α)
    (Good : α → (ℕ → ℕ) → Prop)
    (extend : ∀ c ∈ centers, ∀ r : ℕ → ℕ, StrictMono r →
      ∃ t : ℕ → ℕ, StrictMono t ∧ Good c (r ∘ t))
    (persist : ∀ c ∈ centers, ∀ r t : ℕ → ℕ, StrictMono t → Good c r → Good c (r ∘ t)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ c ∈ centers, Good c τ := by
  classical
  induction centers using Finset.induction_on with
  | empty =>
      exact ⟨id, strictMono_id, by simp⟩
  | @insert c rest hc ih =>
      obtain ⟨r, hr, hrest⟩ := ih
        (fun d hd => extend d (Finset.mem_insert_of_mem hd))
        (fun d hd => persist d (Finset.mem_insert_of_mem hd))
      obtain ⟨t, ht, hcNew⟩ := extend c (Finset.mem_insert_self c rest) r hr
      refine ⟨r ∘ t, hr.comp ht, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with hdc | hdr
      · subst d
        exact hcNew
      · exact persist d (Finset.mem_insert_of_mem hdr) r t ht (hrest d hdr)

theorem the_actual_synchronized_separator_stages_yield_their_same_strong_native_limits :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν] (K₀ O U Cpt : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M α : ℝ) (ι : ℕ → ℕ)
      (Y : ℕ → E4) (s : ℕ → ℝ) (radius : E4 → ℝ) (centers : Finset E4),
      let D := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      let observed := fun n => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x))
      let base := fun n (x : E4) => Y n + s n • x
      let baseEnergy := fun n x => (s n)^4 * e (ι n) (base n x)
      let l := fun n c => s n * radius c
      let ψ := fun n c (x : E4) => base n c + l n c • x
      let eChart := fun n c x => (l n c)^4 * e (ι n) (ψ n c x)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ k x, x ∈ U → D k x ∈ U → ∀ i j : Fin 4,
        g₀ (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      (∀ n x, 0 ≤ e n x) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
      0 < α → α < ε^2 →
      Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) →
      (∀ n, 0 < s n) →
      IsCompact Cpt → (centers : Set E4) ⊆ Cpt →
      Cpt ⊆ ⋃ c ∈ centers, Metric.ball c (radius c / 8) →
      (∀ c ∈ centers, 0 < radius c ∧ radius c ≤ 1 / 8) →
      (∀ᶠ n in atTop, ∀ c ∈ centers,
        observed (ι n) (Metric.closedBall (base n c) (l n c)) < ENNReal.ofReal α) →
      ∃ (N : ℕ) (τ : ℕ → ℕ),
        let tail := fun n : ℕ => n + N
        StrictMono tail ∧ StrictMono τ ∧
        (StrictMono ι → StrictMono (ι ∘ tail ∘ τ)) ∧
        (∀ n, (∫ x in Cpt, baseEnergy (tail n) x) ≤ (centers.card : ℝ) * α) ∧
        (∀ n c, c ∈ centers →
          observed (ι (tail n)) (Metric.closedBall (base (tail n) c) (l (tail n) c)) < ENNReal.ofReal α) ∧
      ∀ c ∈ centers,
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
            x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
            fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
              matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
            metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (physicalVolume Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
            (∫ x in Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) ∧
          let Kchart := Metric.closedBall (0 : E4) (5 / 32)
          let Ochart := Metric.ball (0 : E4) (9 / 64)
          let Pstar := Metric.closedBall (0 : E4) (1 / 8)
          let μK : Measure E4 := volume.restrict Kchart
          let μP : Measure E4 := volume.restrict Pstar
          ∃ (χ : E4 → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
            (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
          ∃ (v : ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
            (L : Fin m → Fin 4 → (Kchart →ᵇ ℝ)) (Djet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
          let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
            @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
              (fun hx => L c i ⟨x, hx⟩) (fun _ => 0)
          let aLim := fun i x => recoverNativeColorValue basisColor (fun c => uLim c i) x
          let jLim := fun j i x => recoverNativeColorValue basisColor (fun c x => Djet c j i x) x
          let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
          (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
            v n c i ⟨x, hx⟩ = colorRead basisColor c ((a (τ n) i).val.1 x)) ∧
          (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) ∧
          (∀ c j i, MemLp (fun x : E4 => Djet c j i x) 6 μK) ∧
          OriginalNativeAffineWeakRows Kchart Ochart aLim jLim ∧
          (∀ᵐ x ∂((volume : Measure E4).restrict Ochart), (∑ i : Fin 4, jLim i i x) = 0) ∧
          (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
            nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
          (∀ n i j, MemLp (fun x => Fg (τ n) x i j) 2 μP) ∧
          (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
          (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (τ n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ x, ‖f (τ n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) := by
  classical
  intro m basisColor
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, hSynchronized⟩ :=
    OriginalSeparatorGoodCoverHasItsActualSynchronizedCoulombStages.the_same_separator_good_cover_has_its_actual_synchronized_coulomb_stages
      m basisColor
  refine ⟨X, tr, ε, δ, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
    D d₀ F₀ ξ₀ observed base baseEnergy l ψ eChart
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
    hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
    hCompact hCenters hCover hRadius hSelectedMass
  obtain ⟨N, hTailMono, _, hResidualMass, hSelectedPhysical, hActualCharts⟩ :=
    @hSynchronized ν ell hν K₀ O U Cpt x₀ g₀ A J e M α ι Y s radius centers
      hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPos hOriginalMetricDeck hWeak
      hOriginalConnectionDeck he heNonneg hM hSource hα hαε hY hs hsPos
      hCompact hCenters hCover hRadius hSelectedMass
  let tail : ℕ → ℕ := fun n => n + N
  let Kchart := Metric.closedBall (0 : E4) (5 / 32)
  let Ochart := Metric.ball (0 : E4) (9 / 64)
  let Pstar := Metric.closedBall (0 : E4) (1 / 8)
  have hTail : StrictMono tail := hTailMono
  obtain ⟨hKchart, hOchart, hOchartK, hKinner, hPstar, hPstarO,
    χ, hχ, hχCompact, hχO, hPlateau⟩ := d196_chart_geometry
  have hKclosed : Kchart ⊆ ClosedBall :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hKsmall : Kchart ⊆ Metric.closedBall (0 : E4) (3 / 16) :=
    Metric.closedBall_subset_closedBall (by norm_num)

  -- This is literally the original stage package and its native limit on τ.
  -- Persistence below transports only the subsequence, never the stage data or the limit.
  let Good (c : E4) (τ : ℕ → ℕ) : Prop :=
        ∃ (localOrder : ℕ) (_ : NeZero localOrder) (q G gm : ℕ → MetricField)
          (d : ℕ → E4 → ℝ) (normal : ℕ → Sphere → Fin 4 → ℝ)
          (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (F : ℕ → Curvature 2) (aGauge : ℕ → E4 → SU2) (v : ℕ → GaugeSecondJet)
          (Ain a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ),
          let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
          let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
          let fixed := ∀ n (k : ℤ), integerDeck ν k (base n c - x₀) = base n c - x₀
          (fixed → localOrder = ν) ∧ (¬ fixed → localOrder = 1) ∧
          (∀ n k x, ψ (tail n) c (integerDeck localOrder k x) =
            x₀ + integerDeck localOrder k (ψ (tail n) c x - x₀)) ∧
          (∀ n, 0 < l (tail n) c ∧ l (tail n) c ≤ 1 ∧ ψ (tail n) c '' ClosedBall ⊆ U) ∧
          (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) ∧
          (∀ n x, x ∈ ClosedBall → (q n x).PosDef ∧ q n x = g₀ (ψ (tail n) c x) ∧
            q n x = gm n x ∧ (1 / 2 : ℝ) ≤ d n x ∧ d n x ≤ 2) ∧
          (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable (fun x => (gm n x)⁻¹ j i)) ∧
          (∀ n j i k, Measurable (fun x => Γ n x j i k)) ∧
          (∀ n x j i k, x ∈ Metric.closedBall (0 : E4) (3 / 16) →
            Γ n x j i k = OriginalMovedRescalingCombinesItsActualMetricAndForcing.nativeChristoffel (q n) x j i k) ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ‖gm n x - 1‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j, ‖(gm n x)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖ ≤ ε') ∧
          (∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) (3 / 16),
            ∀ i j k, ‖Γ n x j i k‖ ≤ ε') ∧
          (∀ n i, (fun x => (Ain n i).val.1 x) =ᵐ[μ] fun x =>
            l (tail n) c • A (ι (tail n)) i (ψ (tail n) c x)) ∧
          (∀ n j i, (fun x => (Ain n i).val.2 j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • J (ι (tail n)) j i (ψ (tail n) c x)) ∧
          (∀ n i j, (fun x => F n i j x) =ᵐ[μ] fun x =>
            (l (tail n) c)^2 • F₀ (ι (tail n)) (ψ (tail n) c x) i j) ∧
          (∀ n, weakMatrixSecond (v n) ∧ Measurable (aGauge n) ∧
            ((fun x : E4 => (v n).1 x) =ᵐ[μ] fun x => (aGauge n x : Matrix2))) ∧
          (∀ n (k : ℤ), (fun x => aGauge n (integerDeck localOrder k x)) =ᵐ[μ]
            fun x => integerLift localOrder ell k * aGauge n x * (integerLift localOrder ell k)⁻¹) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i, (v n).2.1 i x =
            (aGauge n x : Matrix2) * matrixRead ((Ain n i).val.1 x) -
              matrixRead ((a n i).val.1 x) * (aGauge n x : Matrix2)) ∧
          (∀ n, ‖a₄ n‖ ≤ δ ∧ traceNormal tr (normal n) (a n) =ᵐ[σ] (0 : Sphere → V) ∧
            metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V) ∧
            SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E 8 Q C₃ C₆ C_sec M) ∧
          (∀ n i, (fun x => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
          (∀ n, ∀ᵐ x ∂μ, ∀ i j, Fg n x i j = actualAd (aGauge n x) (F n i j x)) ∧
          (∀ n p, MemLp (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
            ⊤ (physicalVolume Ball (d n)) ∧
            eLpNorm (fun x => (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p)
              ⊤ (physicalVolume Ball (d n)) ≤ ENNReal.ofReal ((l (tail n) c)^2 * M)) ∧
          (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
            let ξ := (l (tail n) c)^2 • ξ₀ (ι (tail n)) (ψ (tail n) c x) p
            ‖ξ‖ ≤ (l (tail n) c)^2 * M ∧
              positiveProjectedPair (q n x) (nativePairRead (fun i j => F n i j x)) p = ξ) ∧
          (∀ n, f n =ᵐ[μ] eChart (tail n) c) ∧
          (∀ n, Integrable (eChart (tail n) c) (volume : Measure E4) ∧
            (∫ x in Ball, eChart (tail n) c x) < ε^2) ∧
          (∀ n, (∫ x in Metric.closedBall (0 : E4) (1 / 8), f n x) =
            (∫ x in Metric.closedBall (0 : E4) (1 / 8), eChart (tail n) c x)) ∧
          (∀ n (B : Set E4), MeasurableSet B →
            (∫ x in B, eChart (tail n) c x) =
              (∫ x in ψ (tail n) c '' B, e (ι (tail n)) x)) ∧
          let Kchart := Metric.closedBall (0 : E4) (5 / 32)
          let Ochart := Metric.ball (0 : E4) (9 / 64)
          let Pstar := Metric.closedBall (0 : E4) (1 / 8)
          let μK : Measure E4 := volume.restrict Kchart
          let μP : Measure E4 := volume.restrict Pstar
          ∃ (χ : E4 → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ochart ∧
            (∀ x ∈ Pstar, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
          ∃ (v : ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
            (L : Fin m → Fin 4 → (Kchart →ᵇ ℝ)) (Djet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 μK),
          let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
            @dite ℝ (x ∈ Kchart) (Classical.propDecidable (x ∈ Kchart))
              (fun hx => L c i ⟨x, hx⟩) (fun _ => 0)
          let aLim := fun i x => recoverNativeColorValue basisColor (fun c => uLim c i) x
          let jLim := fun j i x => recoverNativeColorValue basisColor (fun c x => Djet c j i x) x
          let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
          (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
            v n c i ⟨x, hx⟩ = colorRead basisColor c ((a (τ n) i).val.1 x)) ∧
          (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (L c i))) ∧
          (∀ c j i, MemLp (fun x : E4 => Djet c j i x) 6 μK) ∧
          OriginalNativeAffineWeakRows Kchart Ochart aLim jLim ∧
          (∀ᵐ x ∂((volume : Measure E4).restrict Ochart), (∑ i : Fin 4, jLim i i x) = 0) ∧
          (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
            nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
          (∀ n i j, MemLp (fun x => Fg (τ n) x i j) 2 μP) ∧
          (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
          (∀ i j, Tendsto (fun n => eLpNorm (fun x => Fg (τ n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ x, ‖f (τ n) x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ x, ‖eChart (tail (τ n)) c x - coordinateTwoSquare (FLim x)‖ ∂μP) atTop (𝓝 0)

  have hRefine (c : E4) (hc : c ∈ centers) (r : ℕ → ℕ) (hr : StrictMono r) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ Good c (r ∘ t) := by
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel⟩ := hActualCharts c hc
    let ρ : ℕ → ℝ := fun n => l (tail (r n)) c
    let ξ : ℕ → E4 → Fin 6 → V := fun n x p =>
      (ρ n)^2 • ξ₀ (ι (tail (r n))) (ψ (tail (r n)) c x) p
    have hρ : Tendsto ρ atTop (𝓝 0) := by
      simpa only [ρ, l, Function.comp_apply, zero_mul] using
        (hs.comp (hTail.comp hr).tendsto_atTop).mul_const (radius c)
    have hGmK (n : ℕ) (x : E4) (hx : x ∈ Kchart) :
        gm (r n) x = q (r n) x ∧ 0 ≤ d (r n) x ∧ d (r n) x ≤ 2 := by
      obtain ⟨_, _, hqgm, hdlo, hdhi⟩ := hMetric (r n) x (hKclosed hx)
      exact ⟨hqgm.symm, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hdlo, hdhi⟩
    obtain ⟨t, reps, L, Djet, ht, hRep, hLim, hJet, hWeakRows, hDiv, hASD,
      hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩ :=
      OriginalGoodCoulombStagesYieldTheirNativeLimit.the_same_actual_good_coulomb_stages_yield_their_native_limit
        Kchart Ochart Pstar hKchart hOchart hOchartK hKinner hPstar hPstarO
        m basisColor X tr (a ∘ r) (a₄ ∘ r) (aGauge ∘ r)
        (fun n i j x => F (r n) i j x) ξ (q ∘ r) (G ∘ r) (gm ∘ r) (d ∘ r)
        (normal ∘ r) ρ (Γ ∘ r) (fun n => eChart (tail (r n)) c)
        E 8 Q C₃ C₆ C_sec δ M hGraph (fun n i => hRead₄ (r n) i)
        hE.le (by norm_num) hQ hC₃.le hC₆.le hCsec.le hδ.le hM
        (fun n => (hCoulomb (r n)).1) (fun n => (hCoulomb (r n)).2.2.2)
        (fun n => hMeas (r n)) (fun n j i => hInvMeas (r n) j i)
        (fun n j i k => hΓMeas (r n) j i k) hGmK
        (fun n x j i k hx => hΓNative (r n) x j i k (hKsmall hx))
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hGram ε' hε')).mono
          fun _ hn x hx => hn x (hKsmall hx))
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hInv ε' hε')).mono
          fun _ hn x hx j i => hn x (hKsmall hx) j i)
        (fun ε' hε' => (hr.tendsto_atTop.eventually (hΓ ε' hε')).mono
          fun _ hn x hx j i k => hn x (hKsmall hx) i j k)
        hρ (fun n i j => hSmooth (r n) i j)
        (fun n x hx => (hMetric (r n) x hx).1) (fun n => hCoefficient (r n))
        (fun n => (hGaugeJet (r n)).2.1) (fun n => (hCoulomb (r n)).2.2.1)
        (fun n p => (hForceLp (r n) p).1) (fun n => hForceRows (r n))
        (fun n => hCurvature (r n)) (fun n => hDensity (r n))
        χ hχ hχCompact hχO hPlateau
    refine ⟨t, ht, ?_⟩
    dsimp only [Good]
    exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      (reps ∘ t), L, Djet, (fun n => hRep (t n)), hLim, hJet, hWeakRows,
      hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩

  have hPersist (c : E4) (_hc : c ∈ centers) (r t : ℕ → ℕ) (ht : StrictMono t)
      (hold : Good c r) : Good c (r ∘ t) := by
    dsimp only [Good] at hold ⊢
    obtain ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      reps, L, Djet, hRep, hLim, hJet, hWeakRows,
      hDiv, hASD, hMemStage, hMemLim, hStrong, hDensityStrong, hEnergyStrong⟩ := hold
    exact ⟨ord, hord, q, G, gm, d, normal, Γ, F, aGauge, vGauge, Ain, a, a₄,
      hFixed, hNonFixed, hDeck, hChartU, hSmooth, hMetric, hCoefficient, hMeas,
      hInvMeas, hΓMeas, hΓNative, hGram, hInv, hΓ, hA, hJ, hF, hGaugeJet,
      hGaugeDeck, hGaugeFirst, hCoulomb, hRead₄, hCurvature, hForceLp, hForceRows,
      hDensity, hEnergy, hCentral, hBorel, χ, hχ, hχCompact, hχO, hPlateau,
      (reps ∘ t), L, Djet, (fun n => hRep (t n)),
      (fun c' i => (hLim c' i).comp ht.tendsto_atTop), hJet, hWeakRows,
      hDiv, hASD, (fun n => hMemStage (t n)), hMemLim,
      (fun i j => (hStrong i j).comp ht.tendsto_atTop),
      hDensityStrong.comp ht.tendsto_atTop, hEnergyStrong.comp ht.tendsto_atTop⟩

  obtain ⟨τ, hτ, hCommon⟩ := d196_finite_diagonal centers Good hRefine hPersist
  exact ⟨N, τ, hTail, hτ, (fun hι => hι.comp (hTail.comp hτ)), hResidualMass,
    hSelectedPhysical, hCommon⟩

#print axioms the_actual_synchronized_separator_stages_yield_their_same_strong_native_limits

end KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorStagesYieldTheirSameStrongNativeLimits

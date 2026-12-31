import KnotHolonomy.ProofExecution20261113.OriginalOneFixedDeckBallGaugesAllWeakConnectionsWithoutACoreMassFloor
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields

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

open OriginalOneFixedDeckBallGaugesAllWeakConnectionsWithoutACoreMassFloor
open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 1100000
set_option maxHeartbeats 28000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySufficientlySmallFixedDeckBallHasItsSameHolderSubsequence

theorem all_the_actual_fixed_ball_gauges_keep_the_original_weak_equations_and_one_common_holder_subsequence :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (ε δ C E Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < ε ∧ 0 < δ ∧ 0 < C ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ (ν ell : ℕ) [NeZero ν]
      (K₀ O U : Set E4) (x₀ : E4) (g₀ : MetricField)
      (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
      (e : ℕ → E4 → ℝ) (M : ℝ),
      let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
      let d₀ := fun x : E4 => Real.sqrt ((g₀ x).det)
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ →
      x₀ ∈ U → g₀ x₀ = 1 → Measurable g₀ →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g₀ x i j) U) →
      (∀ x ∈ U, (g₀ x).PosDef) →
      (∀ (k : ℤ) x, x ∈ U → centered k x ∈ U → ∀ i j : Fin 4,
        g₀ (centered k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
          integerRotationEntry ν k i p * g₀ x p q * integerRotationEntry ν k j q) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
        ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
      (∀ n, Integrable (e n) (volume : Measure E4) ∧
        e n =ᵐ[((volume : Measure E4).restrict U)] fun x =>
          protectedCurvatureDensity (d₀ x) g₀ x (F₀ n x)) →
      0 ≤ M → (∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
        eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M) →
    ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0 < r n) →
      (∀ᶠ n in atTop, ∀ j, (∫ x in Ball, (r n)^4 * e j (x₀ + r n • x)) < ε^2) →
      ∀ᶠ n in atTop,
        let t := r n
        let ψ := fun x : E4 => x₀ + t • x
        0 < t ∧ t ≤ 1 ∧ ψ '' ClosedBall ⊆ U ∧
        ∃ (g G : MetricField) (d : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ),
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
          (∀ x ∈ ClosedBall, (g x).PosDef ∧ g x = g₀ (ψ x) ∧ (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
          physicalCoefficientRows g d G normal ∧
          (∀ k x, ψ (integerDeck ν k x) = centered k (ψ x)) ∧
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) ∧
          ∃ (Axs : ℕ → Fin 4 → X) (Fs : ℕ → Curvature 2) (vs : ℕ → GaugeSecondJet)
            (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X) (as₄ : ℕ → Fin 4 → Lp V 4 μ),
          (∀ j : ℕ,
            let Ain := Axs j
            let F := Fs j
            let v := vs j
            let U := Us j
            let a := as_ j
            let a₄ := as₄ j
            let eStage := fun x : E4 => t ^ 4 * e j (ψ x)
            let ξ := fun (x : E4) (p : Fin 6) => t ^ 2 • ξ₀ j (ψ x) p
          (∀ i, (fun x : E4 => (Ain i).val.1 x) =ᵐ[μ] fun x => t • A j i (ψ x)) ∧
          (∀ k i, (fun x : E4 => (Ain i).val.2 k x) =ᵐ[μ] fun x => t ^ 2 • J j k i (ψ x)) ∧
          (∀ i l, (fun x : E4 => F i l x) =ᵐ[μ] fun x => t ^ 2 • F₀ j (ψ x) i l) ∧
          actualWeakBallCurvatureEnergy g d F = ENNReal.ofReal (∫ x in Ball, eStage x) ∧
          weakMatrixSecond v ∧ Measurable U ∧
          ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
          (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
            fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
          (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
            (U x : Matrix2) * matrixRead ((Ain i).val.1 x) -
              matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
          traceNormal tr normal a =ᵐ[σ] (0 : Sphere → V) ∧
          metricDelta d G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
          ‖a₄‖ < δ ∧
          ‖(fun i => (a i).val)‖ + ‖a₄‖ ≤ C * Real.sqrt (actualWeakBallCurvatureEnergy g d F).toReal ∧
          (∀ᵐ x ∂μ, ∀ i j,
            curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x) i j =
              actualAd (U x) (F i j x)) ∧
          (∀ p, MemLp (fun x => ξ x p) ⊤ (physicalVolume Ball d) ∧
            eLpNorm (fun x => ξ x p) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (t ^ 2 * M)) ∧
          (∀ᵐ x ∂physicalVolume Ball d, ∀ p,
            ‖ξ x p‖ ≤ t ^ 2 * M ∧
              positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) ∧
          (fun x => protectedCurvatureDensity (d x) g x
            (curvatureRow (fun k => (a k).val.1 x) (fun k l => (a l).val.2 k x))) =ᵐ[μ] eStage ∧
          SamePhysicalLocalW16 basisColor a a₄ d E 8 Q C₃ C₆ C_sec M) ∧
          ∀ K : Set E4, IsCompact K → K ⊆ innerBall →
          ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (BoundedContinuousFunction K ℝ)) (s : ℕ → ℕ) (l : Fin m → Fin 4 → (BoundedContinuousFunction K ℝ))
          (W : ℕ → Fin 4 → (BoundedContinuousFunction K V)) (A : Fin 4 → (BoundedContinuousFunction K V)),
        SameHolderTransfer (H) (fun n => fieldColor basisColor (as_ n)) w s l ∧
        (∀ n i x, W n i x = ∑ c : Fin m, w n c i x • basisColor c) ∧
        (∀ i x, A i x = ∑ c : Fin m, l c i x • basisColor c) ∧
        (∀ n i, ∀ᵐ x ∂physicalVolume K d, ∀ hx : x ∈ K, W n i ⟨x,hx⟩ = (as_ n i).val.1 x) ∧
        ∀ i, Tendsto (fun n => W (s n) i) atTop (nhds (A i))
  ) := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m basisColor
  obtain ⟨X, tr, ε, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hC, hE, hQ, hC₃, hC₆, hCsec, hwindows⟩ :=
    all_actual_weak_rows_admit_their_original_coulomb_gauges_on_each_sufficiently_small_common_deck_ball
      m basisColor
  refine ⟨X, tr, ε, δ, C, E, Q, C₃, C₆, C_sec, hGraph, hClosed, hComplete,
    hε, hδ, hC, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro ν ell hν K₀ O U x₀ g₀ A J e M centered d₀ F₀ ξ₀
    hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth hgPositive hgDeck hWeak hOriginalADeck
    he hM hSource r hr hrPos hSmallEnergy
  have hready := hwindows ν ell K₀ O U x₀ g₀ A J e M hK₀ hO hU hUO hOK hx₀
    hgAt hgMeas hgSmooth hgPositive hgDeck hWeak hOriginalADeck he hM hSource r hr hrPos hSmallEnergy
  refine hready.mono ?_
  intro n hn t ψ
  obtain ⟨ht, ht₁, hImage, g, G, d, normal, hsmooth, hmetric, hcoef, hcenter, hdeck, hrows⟩ := hn
  choose Axs Fs vs Us as_ as₄ hkeep using hrows
  refine ⟨ht, ht₁, hImage, g, G, d, normal, hsmooth, hmetric, hcoef, hcenter, hdeck,
    Axs, Fs, vs, Us, as_, as₄, hkeep, ?_⟩
  intro K hK hKi
  obtain ⟨C₀, hC₀, hholder⟩ :=
    the_same_actual_good_ball_coulomb_returns_its_physical_holder_fields K hK hKi
  let R₃ := fun z : ℝ => C₃ * (2 * M + (1 + E + 8) *
    ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * z)))
  let R₆ := fun z : ℝ => C₆ * (2 * M + (1 + E + 8) * R₃ z + Q * R₃ z ^ 2)
  have h₃ (z : ℝ) (hz : 0 ≤ z) : 0 ≤ R₃ z := by unfold R₃; positivity
  have h₆ : 0 ≤ R₆ δ := by unfold R₆ R₃; positivity
  have hbudget (j : ℕ) :
      (∀ c, ∃ v : Graph6, SameGraph6 v (fieldColor basisColor (as_ j) c)
        (derivativeColor basisColor (as_ j) c)) ∧
      (∀ c i, (eLpNorm (fieldColor basisColor (as_ j) c i) 6
        ((volume : Measure E4).restrict innerBall)).toReal ≤ C_sec * R₃ δ) ∧
      (∀ c k i, (eLpNorm (derivativeColor basisColor (as_ j) c k i) 6
        ((volume : Measure E4).restrict innerBall)).toReal ≤ R₆ δ) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsmall, _, _, _, _, _, hW16⟩ := hkeep j
    obtain ⟨_, _, hu, hJ, _, _, hbu, hbJ, _, _, _, _, _, v₆, _, _, _, hv, hvJ⟩ := hW16
    have hm₃ : R₃ ‖as₄ j‖ ≤ R₃ δ := by
      unfold R₃
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall.le (by norm_num))
            (by positivity)) (by positivity))) hC₃.le
    have hm₆ : R₆ ‖as₄ j‖ ≤ R₆ δ := by
      unfold R₆
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm₃ (by positivity)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₃ _ (norm_nonneg _)) hm₃ 2) hQ))
        hC₆.le
    refine ⟨fun c => ⟨v₆ c, hv c, hvJ c⟩, ?_, ?_⟩
    · intro c i
      have hb := hbu c i
      rw [Lp.norm_toLp] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hm₃ hCsec.le)
    · intro c k i
      have hb := hbJ c k i
      rw [Lp.norm_toLp] at hb
      exact hb.trans hm₆
  have h₀ := mul_nonneg hCsec.le (h₃ δ hδ.le)
  refine ⟨C₀ * (C_sec * R₃ δ + 4 * R₆ δ),
    mul_nonneg hC₀.le (add_nonneg h₀ (mul_nonneg (by norm_num) h₆)), ?_⟩
  exact hholder m basisColor d X as_ (C_sec * R₃ δ) (R₆ δ) h₀ h₆
    (fun j => (hbudget j).1) (fun j => (hbudget j).2.1) (fun j => (hbudget j).2.2)

end KnotHolonomy.ProofExecution20261113.OriginalEverySufficientlySmallFixedDeckBallHasItsSameHolderSubsequence

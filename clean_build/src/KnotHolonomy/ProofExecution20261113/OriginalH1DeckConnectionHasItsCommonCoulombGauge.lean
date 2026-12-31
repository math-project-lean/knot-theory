import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 240000

namespace KnotHolonomy.ProofExecution20261113.OriginalH1DeckConnectionHasItsCommonCoulombGauge

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd curvatureRow)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)

open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerLift integerRotationEntry)

def ExpectedActualH1ConnectionHasItsCommonEnergyCoulombGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℝ), 0 < m →
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η δ ε C : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧ 0 < η ∧ 0 < δ ∧ 0 < ε ∧ 0 < C ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      (∀ x ∈ ClosedBall, m ≤ ρ x) →
        ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2),
          (∀ (γ δ : Γ) x, O (γ * δ) x = O γ (O δ x)) →
          (∀ (γ δ : Γ) v, actualAd (τ (γ * δ))⁻¹ v =
            actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v)) →
          (∀ (γ : Γ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (O γ x) i j = ∑ a : Fin 4, ∑ b : Fin 4,
              rotationEntry (O γ) i a * G x a b * rotationEntry (O γ) j b) →
          ∀ (A : Fin 4 → X),
            (∀ (γ : Γ) i, (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, rotationEntry (O γ) j i • actualAd (τ γ)⁻¹ ((A j).val.1 (O γ x))) →
            ∃ F : Curvature 2,
              (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
                curvatureRow (fun k => (A k).val.1 x) (fun k j => (A j).val.2 k x) i j) ∧
              actualWeakBallCurvatureEnergy g ρ F ≠ ⊤ ∧
              (actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε ^ 2) →
                ∃ (v : GaugeSecondJet) (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                  weakMatrixSecond v ∧ Measurable U ∧
                  ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
                  (∀ γ, (fun x : E4 => U (O γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹) ∧
                  (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
                    (U x : Matrix2) * matrixRead ((A i).val.1 x) -
                      matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
                  traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
                  metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
                  (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                  ‖a₄‖ < δ ∧
                  ‖(fun j => (a j).val)‖ + ‖a₄‖ ≤
                    C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal ∧
                  (∀ᵐ x ∂μ, ∀ i j,
                    curvatureRow (fun k => (a k).val.1 x) (fun k j => (a j).val.2 k x) i j =
                      actualAd (U x) (F i j x)))

def ExpectedActualIntegerDeckConnectionHasItsCommonEnergyCoulombGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℝ), 0 < m →
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η δ ε C : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧ 0 < η ∧ 0 < δ ∧ 0 < ε ∧ 0 < C ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      (∀ x ∈ ClosedBall, m ≤ ρ x) →
        ∀ (ν ell : ℕ) [NeZero ν],
          (∀ (k : ℤ) x, x ∈ ClosedBall → ∀ i j : Fin 4,
            G (integerDeck ν k x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
              integerRotationEntry ν k i p * G x p q * integerRotationEntry ν k j q) →
          ∀ (A : Fin 4 → X),
            (∀ (k : ℤ) i, (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
              ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ ((A j).val.1 (integerDeck ν k x))) →
            ∃ F : Curvature 2,
              (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] fun x =>
                curvatureRow (fun k => (A k).val.1 x) (fun k j => (A j).val.2 k x) i j) ∧
              actualWeakBallCurvatureEnergy g ρ F ≠ ⊤ ∧
              (actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε ^ 2) →
                ∃ (v : GaugeSecondJet) (U : E4 → SU2) (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
                  weakMatrixSecond v ∧ Measurable U ∧
                  ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
                  (∀ k : ℤ, (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
                    fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹) ∧
                  (∀ᵐ x ∂μ, ∀ i, v.2.1 i x =
                    (U x : Matrix2) * matrixRead ((A i).val.1 x) -
                      matrixRead ((a i).val.1 x) * (U x : Matrix2)) ∧
                  traceNormal tr n a =ᵐ[σ] (0 : Sphere → V) ∧
                  metricDelta ρ G (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) ∧
                  (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) ∧
                  ‖a₄‖ < δ ∧
                  ‖(fun j => (a j).val)‖ + ‖a₄‖ ≤
                    C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal ∧
                  (∀ᵐ x ∂μ, ∀ i j,
                    curvatureRow (fun k => (a k).val.1 x) (fun k j => (a j).val.2 k x) i j =
                      actualAd (U x) (F i j x)))


set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalH1GaugeHasItsActualWeakSecondJet
  (the_same_h1_gauge_has_its_actual_bounded_weak_second_jet)
open OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
  (the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy
  (the_same_weak_curvature_keeps_its_actual_weighted_energy_limit)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (DeckGroup actualFiniteDeckLift the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)

open private Field₂ GaugeSample GaugeSample.field GaugeSample.a GaugeSample.a₄ GaugeSample.v GaugeSample.U
  SampleRows SampleRows.weak SampleRows.measurable SampleRows.gaugeRead SampleRows.deck
  SampleRows.derivative SampleRows.boundary SampleRows.delta SampleRows.criticalRead SampleRows.curvature
  tendsto_bounded one_smooth_sample limit_samples
  from KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge


theorem the_same_actual_h1_connection_has_its_common_energy_coulomb_gauge :
    ExpectedActualH1ConnectionHasItsCommonEnergyCoulombGauge.{u} := by
  classical
  intro m hm
  obtain ⟨X, tr, Y, tr₃, I, η, δ, ε₀, C, hTr, _, hClosed, _, hComplete, _, hI,
      hη, hδ, hε₀, hC, hSmoothGauge⟩ :=
    OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge.the_same_actual_smooth_dilation_returns_its_common_energy_coulomb_gauge.{u} m hm
  obtain ⟨Cᵥ, hCᵥ, hDescend⟩ := the_same_h1_gauge_has_its_actual_bounded_weak_second_jet
  let ε : ℝ := min ε₀ (δ / C)
  have hε : 0 < ε := lt_min hε₀ (div_pos hδ hC)
  have hεLe : ε ≤ ε₀ := min_le_left _ _
  have hCut : C * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ε₀ (δ / C))
  refine ⟨X, tr, η, δ, ε, C, hTr, hClosed, hComplete, hη, hδ, hε, hC, ?_⟩
  intro g G ρ normal hg hPos hMetric hInv hNear hFirst hDensity
  have hSmooth := hSmoothGauge g G ρ normal hg hPos hMetric hInv hNear hFirst hDensity
  obtain ⟨E, hContE, hEnergy, hOriginalEnergy, hConverges⟩ :=
    the_same_weak_curvature_keeps_its_actual_weighted_energy_limit g ρ hg hMetric.1
      (fun x hx => ⟨hPos x hx, (hMetric.2.2.1 x hx).1, (hMetric.2.2.1 x hx).2.1⟩) hInv
  intro Γ _ _ O τ hO hAd hMetricDeck A hDeck
  obtain ⟨As, Aₙ, A₄, A₄ₙ, F, Fₙ, hReadA, hDeckA, hALim, hReadA₄, hReadA₄ₙ,
    hA₄Lim, hReadF, hReadFₙ, hFLim⟩ :=
      the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit
        Γ O τ hO hAd X tr hTr A hDeck
  have hFinite : actualWeakBallCurvatureEnergy g ρ F ≠ ⊤ := by rw [← (hEnergy F).2]; exact ENNReal.ofReal_ne_top
  refine ⟨F, hReadF, hFinite, ?_⟩
  intro hSmall
  have hSmall₀ : actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε₀ ^ 2) :=
    hSmall.trans_le (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hεLe _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hConverges As Fₙ F hReadFₙ hFLim).2 ε₀ hε₀ hSmall₀)
  let shift (n : ℕ) := n + N
  have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat N
  let R (n : ℕ) := C * Real.sqrt (E (Fₙ (shift n)))
  let r := C * Real.sqrt (E F)
  have hRLim : Tendsto R atTop (𝓝 r) :=
    tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto (E F)).comp
      ((hContE.tendsto F).comp (hFLim.comp hShift)))
  let input (n : ℕ) : Field₂ := fun i => (Aₙ (shift n) i).val
  have hExists (n : ℕ) : ∃ s : GaugeSample X,
      SampleRows O τ tr normal ρ G (input n) (Fₙ (shift n)) s ∧
      ‖GaugeSample.field s‖ + ‖GaugeSample.a₄ s‖ ≤ R n ∧
      ‖GaugeSample.v s‖ ≤ Cᵥ * (1 + (‖A₄ₙ (shift n)‖ + ‖GaugeSample.a₄ s‖) ^ 2 + ‖input n‖ + ‖GaugeSample.field s‖) := by
    let m := shift n
    have hPosIndex : N ≤ m := Nat.le_add_left N n
    obtain ⟨v, U, b, b₄, _, hv, hU, hRead, hUDeck, hRows, _, hTrace, hDelta, hCrit, _, hb, hCurv⟩ :=
      hSmooth Γ O τ hMetricDeck (As m) (fun i => (hReadA m i).1)
        (fun γ x _ i => hDeckA m γ x i) (hN m hPosIndex)
    have hb' : ‖(fun i => (I (b i)).val)‖ + ‖b₄‖ ≤ R n := by
      rw [← hOriginalEnergy (As m) (Fₙ m) (hReadFₙ m), ENNReal.toReal_ofReal (hEnergy (Fₙ m)).1] at hb
      exact hb
    exact one_smooth_sample tr tr₃ I hI O τ normal ρ G Cᵥ hDescend (As m)
      (input n) (A₄ₙ m) (Fₙ m) (fun i => (hReadA m i).2.2) (hReadA₄ₙ m) (hReadFₙ m)
      b b₄ v U (R n) hv hU hRead hUDeck hRows hTrace hDelta (fun i => (hCrit i).1)
      hb' (hCurv.mono fun _ h => h.1)
  choose samples hSamples hSize hJet using hExists
  obtain ⟨M, hM, hRBound⟩ := tendsto_bounded hRLim
  obtain ⟨M₄, hM₄, hA₄Bound⟩ := tendsto_bounded (hA₄Lim.comp hShift)
  obtain ⟨M₂, hM₂, hA₂Bound⟩ := tendsto_bounded (hALim.comp hShift)
  have hSizeBound (n : ℕ) : ‖GaugeSample.field (samples n)‖ + ‖GaugeSample.a₄ (samples n)‖ ≤ M :=
    (hSize n).trans ((le_abs_self _).trans (hRBound n))
  have hFieldBound (n : ℕ) : ‖GaugeSample.field (samples n)‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hSizeBound n)
  have hCriticalBound (n : ℕ) : ‖GaugeSample.a₄ (samples n)‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hSizeBound n)
  let Mᵥ := Cᵥ * (1 + (M₄ + M) ^ 2 + M₂ + M)
  have hMᵥ : 0 ≤ Mᵥ := by dsimp [Mᵥ]; positivity
  have hVBound (n : ℕ) : ‖GaugeSample.v (samples n)‖ ≤ Mᵥ := by
    refine (hJet n).trans (mul_le_mul_of_nonneg_left ?_ hCᵥ.le)
    gcongr
    · exact hA₄Bound n
    · exact hCriticalBound n
    · exact hA₂Bound n
    · exact hFieldBound n
  have hInputCrit (n : ℕ) (i : Fin 4) :
      (fun x : E4 => A₄ₙ (shift n) i x) =ᵐ[μ] fun x => (input n i).1 x :=
    (hReadA₄ₙ (shift n) i).trans (hReadA (shift n) i).2.2.1.symm
  obtain ⟨result, hRows, hEstimate⟩ := limit_samples tr hTr hClosed g G ρ normal hg hPos hMetric O τ
    input (fun i => (A i).val) (A₄ₙ ∘ shift) A₄ (Fₙ ∘ shift) F samples R r M Mᵥ
    hM.le hMᵥ hSamples hSize hFieldBound hVBound hInputCrit hReadA₄
    (hA₄Lim.comp hShift) (hFLim.comp hShift) hRLim
  have hSqrt : Real.sqrt (E F) < ε := by
    apply (Real.sqrt_lt (hEnergy F).1 hε.le).2
    have ht := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hSmall
    rwa [← (hEnergy F).2, ENNReal.toReal_ofReal (hEnergy F).1, ENNReal.toReal_ofReal (sq_nonneg ε)] at ht
  have hStrict : ‖GaugeSample.a₄ result‖ < δ :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hEstimate).trans_lt
      ((mul_lt_mul_of_pos_left hSqrt hC).trans_le hCut)
  have hEstimate' : ‖GaugeSample.field result‖ + ‖GaugeSample.a₄ result‖ ≤
      C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal := by
    simpa only [← (hEnergy F).2, ENNReal.toReal_ofReal (hEnergy F).1] using hEstimate
  exact ⟨GaugeSample.v result, GaugeSample.U result, GaugeSample.a result, GaugeSample.a₄ result, SampleRows.weak hRows, SampleRows.measurable hRows,
    SampleRows.gaugeRead hRows, SampleRows.deck hRows, SampleRows.derivative hRows, SampleRows.boundary hRows, SampleRows.delta hRows,
    SampleRows.criticalRead hRows, hStrict, hEstimate', SampleRows.curvature hRows⟩


theorem the_same_actual_integer_deck_connection_has_its_common_energy_coulomb_gauge :
    ExpectedActualIntegerDeckConnectionHasItsCommonEnergyCoulombGauge := by
  intro m hm
  obtain ⟨X, tr, η, δ, ε, C, hGraph, hClosed, hComplete, hη, hδ, hε, hC, hGauge⟩ :=
    the_same_actual_h1_connection_has_its_common_energy_coulomb_gauge.{0} m hm
  refine ⟨X, tr, η, δ, ε, C, hGraph, hClosed, hComplete, hη, hδ, hε, hC, ?_⟩
  intro g G ρ n hg hPos hCoeff hInv hNear hDeriv hDensity
  have hForDeck := hGauge g G ρ n hg hPos hCoeff hInv hNear hDeriv hDensity
  intro ν ell _ hMetric A hConnection
  let : Fintype (DeckGroup ν) := inferInstanceAs (Fintype (ZMod ν))
  let τ : DeckGroup ν → SU2 := actualFiniteDeckLift ν ell
  obtain ⟨O, hO, _, _, _, hOMul, hτ, _, _, hAdMul, _⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  have hSpatial (k : ℤ) (x : E4) :
      O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x := hO k x
  have hLift (k : ℤ) : τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k := hτ k
  let representative (γ : DeckGroup ν) : ℤ := Int.ofNat (Multiplicative.toAdd γ).val
  have hRepresentative (γ : DeckGroup ν) :
      Multiplicative.ofAdd (representative γ : ZMod ν) = γ := by
    have hCast : (representative γ : ZMod ν) = Multiplicative.toAdd γ :=
      (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd γ))
    exact congrArg Multiplicative.ofAdd hCast
  have hSpatialRep (γ : DeckGroup ν) (x : E4) :
      O γ x = integerDeck ν (representative γ) x :=
    (congrArg (fun α => O α x) (hRepresentative γ).symm).trans (hSpatial (representative γ) x)
  have hLiftRep (γ : DeckGroup ν) : τ γ = integerLift ν ell (representative γ) :=
    (congrArg τ (hRepresentative γ).symm).trans (hLift (representative γ))
  have hEntryRep (γ : DeckGroup ν) (i j : Fin 4) :
      rotationEntry (O γ) i j = integerRotationEntry ν (representative γ) i j :=
    congrArg (inner ℝ (S4StereographicMetric.basis i))
      (hSpatialRep γ (S4StereographicMetric.basis j))
  have hMetricRep (γ : DeckGroup ν) (x : E4) (hx : x ∈ ClosedBall) (i j : Fin 4) :
      G (O γ x) i j = ∑ p : Fin 4, ∑ q : Fin 4,
        rotationEntry (O γ) i p * G x p q * rotationEntry (O γ) j q := by
    simpa only [hSpatialRep, hEntryRep] using hMetric (representative γ) x hx i j
  have hConnectionRep (γ : DeckGroup ν) (i : Fin 4) :
      (fun x : E4 => (A i).val.1 x) =ᵐ[μ] fun x =>
        ∑ j : Fin 4, rotationEntry (O γ) j i • actualAd (τ γ)⁻¹ ((A j).val.1 (O γ x)) := by
    simpa only [hEntryRep, hSpatialRep, hLiftRep] using hConnection (representative γ) i
  obtain ⟨F, hF, hFinite, hResult⟩ :=
    hForDeck (DeckGroup ν) O τ hOMul hAdMul hMetricRep A hConnectionRep
  refine ⟨F, hF, hFinite, ?_⟩
  intro hSmall
  obtain ⟨v, U, a, a₄, hWeak, hMeas, hRead, hDeck, hFirst, hNormal, hDelta,
      hRead₄, hCut, hBound, hCurvature⟩ := hResult hSmall
  have hDeckInteger (k : ℤ) : (fun x : E4 => U (integerDeck ν k x)) =ᵐ[μ]
      fun x => integerLift ν ell k * U x * (integerLift ν ell k)⁻¹ := by
    simpa only [hSpatial, hLift] using hDeck (Multiplicative.ofAdd (k : ZMod ν))
  exact ⟨v, U, a, a₄, hWeak, hMeas, hRead, hDeckInteger, hFirst, hNormal, hDelta,
    hRead₄, hCut, hBound, hCurvature⟩

end KnotHolonomy.ProofExecution20261113.OriginalH1DeckConnectionHasItsCommonCoulombGauge

#print axioms KnotHolonomy.ProofExecution20261113.OriginalH1DeckConnectionHasItsCommonCoulombGauge.the_same_actual_h1_connection_has_its_common_energy_coulomb_gauge

#print axioms KnotHolonomy.ProofExecution20261113.OriginalH1DeckConnectionHasItsCommonCoulombGauge.the_same_actual_integer_deck_connection_has_its_common_energy_coulomb_gauge

import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge
import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy
import KnotHolonomy.ProofExecution20261113.OriginalH1JetsHaveTheirActualSubcriticalStrongLimit
import KnotHolonomy.ProofExecution20261113.OriginalL2JetRowsHaveTheirActualCommonWeakLimit
import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeLimitKeepsItsActualCoulombRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 240000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge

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

def ExpectedActualSmallEnergyH1ConnectionHasItsCoulombGauge : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (η δ : ℝ),
    actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧ 0 < η ∧ 0 < δ ∧
    ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
      (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
      (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η) →
      (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
        |fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)| ≤ η) →
      ∃ (ε C : ℝ), 0 < ε ∧ 0 < C ∧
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


set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet smoothRead)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (sameTraceRead)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (originalCurvature originalBallCurvatureEnergy)
open OriginalH1GaugeHasItsActualWeakSecondJet
  (MatrixThirdJet the_same_h1_gauge_has_its_actual_bounded_weak_second_jet)
open OriginalDeckEquivariantH1ConnectionHasItsActualSmoothCore
  (the_same_actual_deck_equivariant_h1_connection_has_its_actual_smooth_core_and_curvature_limit)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy
  (the_same_weak_curvature_keeps_its_actual_weighted_energy_limit)
open OriginalH1JetsHaveTheirActualSubcriticalStrongLimit
  (WeakL2Row the_same_h1_jets_have_their_actual_subcritical_strong_limit)
open OriginalL2JetRowsHaveTheirActualCommonWeakLimit
  (the_same_l2_jet_rows_have_their_actual_common_weak_limit)
open OriginalH1GaugeLimitKeepsItsActualCoulombRows
  (the_same_h1_gauge_limit_keeps_its_actual_coulomb_trace_and_curvature)

private abbrev Field₂ := Fin 4 → Jet 2
private abbrev PhysicalValues (p : ℝ≥0∞) := Fin 4 → Lp V p μ

private structure GaugeSample (X : Submodule ℝ (Jet 2)) where
  a : Fin 4 → X
  U : E4 → SU2
  v : GaugeSecondJet
  a₄ : PhysicalValues 4

private abbrev GaugeSample.field {X : Submodule ℝ (Jet 2)} (s : GaugeSample X) :
    Field₂ := fun i => (s.a i).val

private structure SampleRows {Γ : Type u} {X : Submodule ℝ (Jet 2)}
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (tr : BoundaryTrace 2 X) (normal : Sphere → Fin 4 → ℝ) (ρ : E4 → ℝ) (G : MetricField)
    (A : Field₂) (F : Curvature 2) (s : GaugeSample X) : Prop where
  weak : weakMatrixSecond s.v
  measurable : Measurable s.U
  gaugeRead : (fun x : E4 => s.v.1 x) =ᵐ[μ] fun x => (s.U x : Matrix2)
  deck : ∀ γ, (fun x : E4 => s.U (O γ x)) =ᵐ[μ] fun x => τ γ * s.U x * (τ γ)⁻¹
  derivative : ∀ᵐ x ∂μ, ∀ i, s.v.2.1 i x =
    (s.U x : Matrix2) * matrixRead ((A i).1 x) - matrixRead ((s.field i).1 x) * (s.U x : Matrix2)
  boundary : traceNormal tr normal s.a =ᵐ[σ] (0 : Sphere → V)
  delta : metricDelta ρ G s.field =ᵐ[μ] (0 : E4 → V)
  criticalRead : ∀ i, (fun x : E4 => s.a₄ i x) =ᵐ[μ] fun x => (s.field i).1 x
  curvature : ∀ᵐ x ∂μ, ∀ i j,
    curvatureRow (fun k => (s.field k).1 x) (fun k j => (s.field j).2 k x) i j =
      actualAd (s.U x) (F i j x)

private lemma tendsto_bounded {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {a : E} (h : Tendsto f atTop (𝓝 a)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖f n‖ ≤ M := by
  obtain ⟨M, hM, hBound⟩ := (Metric.isBounded_range_of_tendsto f h).exists_pos_norm_le
  exact ⟨M, hM, fun n => hBound (f n) ⟨n, rfl⟩⟩

private lemma add_coordinate_bound {W : Type*} [NormedAddCommGroup W]
    (J : Lp W 2 μ × (Fin 4 → Lp W 2 μ)) :
    ‖J.1‖ + ∑ i : Fin 4, ‖J.2 i‖ ≤ 5 * ‖J‖ := by
  calc
    _ ≤ ‖J‖ + ∑ _ : Fin 4, ‖J‖ :=
      add_le_add (norm_fst_le J) (Finset.sum_le_sum fun i _ =>
        (norm_le_pi_norm J.2 i).trans (norm_snd_le J))
    _ = _ := by simp [Finset.sum_const]; ring

private lemma one_smooth_sample {Γ : Type u} {X : Submodule ℝ (Jet 2)}
    {Y : Submodule ℝ (Jet 3)} (tr : BoundaryTrace 2 X) (tr₃ : BoundaryTrace 3 Y)
    (I : Y →L[ℝ] X) (hI : sameTraceRead tr tr₃ I)
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (normal : Sphere → Fin 4 → ℝ) (ρ : E4 → ℝ) (G : MetricField)
    (Cᵥ : ℝ)
    (descend : ∀ (A a : Field₂) (A₄ a₄ : PhysicalValues 4) (v : MatrixThirdJet) (U : E4 → SU2),
      OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet v →
      ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
      (∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] fun x => (A i).1 x) →
      (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).1 x) →
      (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
        (fun i => v.2.1 i x) (fun k i => v.2.2 i k x) (fun i => (a i).1 x) (fun k i => (a i).2 k x)) →
      ∃ (w : GaugeSecondJet) (P : Fin 4 → Lp Matrix2 4 μ), weakMatrixSecond w ∧
        ((fun x : E4 => w.1 x) =ᵐ[μ] fun x => v.1 x) ∧
        ((fun x : E4 => w.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
        (∀ i, ((fun x : E4 => w.2.1 i x) =ᵐ[μ] fun x => v.2.1 i x) ∧
          ((fun x : E4 => P i x) =ᵐ[μ] fun x => w.2.1 i x)) ∧
        (∀ i j, (fun x : E4 => w.2.2 i j x) =ᵐ[μ] fun x => v.2.2 i j x) ∧
        (∀ᵐ x ∂μ, OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.ReverseGaugeRows
          (U x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
          (fun i => w.2.1 i x) (fun k i => w.2.2 i k x) (fun i => (a i).1 x) (fun k i => (a i).2 k x)) ∧
        ‖P‖ ≤ Cᵥ * (‖A₄‖ + ‖a₄‖) ∧
        ‖w‖ ≤ Cᵥ * (1 + (‖A₄‖ + ‖a₄‖) ^ 2 + ‖A‖ + ‖a‖))
    (As : Fin 4 → E4 → V) (A : Field₂) (A₄ : PhysicalValues 4) (F : Curvature 2)
    (hA : ∀ i, smoothRead (A i) (As i))
    (hA₄ : ∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] As i)
    (hF : ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] originalCurvature As i j)
    (b : Fin 4 → Y) (a₄ : PhysicalValues 4) (v : MatrixThirdJet) (U : E4 → SU2) (R : ℝ)
    (hWeak : OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.weakJet v)
    (hMeas : Measurable U)
    (hGauge : (fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2))
    (hDeck : ∀ γ, (fun x : E4 => U (O γ x)) =ᵐ[μ] fun x => τ γ * U x * (τ γ)⁻¹)
    (hRows : ∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => As i x)
      (fun k i => direction (As i) k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => (b i).val.1 x) (fun k i => (b i).val.2 k x))
    (hBoundary : traceNormal tr normal (fun j => I (b j)) =ᵐ[σ] (0 : Sphere → V))
    (hDelta : metricDelta ρ G (fun j => (b j).val) =ᵐ[μ] (0 : E4 → V))
    (ha₄ : ∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (b i).val.1 x)
    (hSize : ‖(fun i => (I (b i)).val)‖ + ‖a₄‖ ≤ R)
    (hCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (b k).val.1 x) (fun k j => (b j).val.2 k x) i j =
        actualAd (U x) (originalCurvature As i j x)) :
    ∃ s : GaugeSample X, SampleRows O τ tr normal ρ G A F s ∧
      ‖s.field‖ + ‖s.a₄‖ ≤ R ∧
      ‖s.v‖ ≤ Cᵥ * (1 + (‖A₄‖ + ‖s.a₄‖) ^ 2 + ‖A‖ + ‖s.field‖) := by
  let a : Fin 4 → X := fun i => I (b i)
  let field : Field₂ := fun i => (a i).val
  have hVal : ∀ᵐ x ∂μ, ∀ i, (field i).1 x = (b i).val.1 x :=
    ae_all_iff.mpr fun i => hI.1 (b i)
  have hDer : ∀ᵐ x ∂μ, ∀ j k, (field j).2 k x = (b j).val.2 k x :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hI.2.1 (b j) k
  have hInput : ∀ᵐ x ∂μ, ∀ i, (A i).1 x = As i x :=
    ae_all_iff.mpr fun i => (hA i).1
  have hInputDer : ∀ᵐ x ∂μ, ∀ i k, (A i).2 k x = direction (As i) k x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => (hA i).2 k
  have hA₄' (i : Fin 4) := (hA₄ i).trans (hA i).1.symm
  have ha₄' (i : Fin 4) := (ha₄ i).trans (hI.1 (b i)).symm
  have hRows' : ∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => (A i).1 x)
      (fun k i => (A i).2 k x) (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => (field i).1 x) (fun k i => (field i).2 k x) := by
    filter_upwards [hVal, hDer, hInput, hInputDer, hRows] with x hval hder hinput hinputDer hrow
    simpa only [hval, hder, hinput, hinputDer] using hrow
  obtain ⟨w, P, hw, _, hwU, _, _, hwRows, _, hwSize⟩ :=
    descend A field A₄ a₄ v U hWeak hGauge hA₄' ha₄' hRows'
  have hDelta' : metricDelta ρ G field =ᵐ[μ] (0 : E4 → V) := by
    filter_upwards [hVal, hDer, hDelta] with x hval hder hδ
    simpa only [metricDelta, physicalDelta, hval, hder] using hδ
  have hCurv' : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun k => (field k).1 x) (fun k j => (field j).2 k x) i j =
        actualAd (U x) (F i j x) := by
    have hReadF : ∀ᵐ x ∂μ, ∀ i j, F i j x = originalCurvature As i j x :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hF i)
    filter_upwards [hVal, hDer, hReadF, hCurv] with x hval hder hf hc i j
    simpa only [hval, hder, hf] using hc i j
  exact ⟨⟨a, U, w, a₄⟩, ⟨hw, hMeas, hwU, hDeck, hwRows.mono fun _ h => h.1,
    hBoundary, hDelta', ha₄', hCurv'⟩, hSize, hwSize⟩

private abbrev PhysicalSlot := Fin 4 ⊕ (Fin 4 × Fin 4)
private abbrev GaugeSlot := Unit ⊕ PhysicalSlot
private abbrev PhysicalRows := PhysicalSlot → Lp V 2 μ
private abbrev GaugeRows := GaugeSlot → Lp Matrix2 2 μ

private def packField (a : Field₂) : PhysicalRows
  | .inl i => (a i).1
  | .inr (i, k) => (a i).2 k

private def packGauge (v : GaugeSecondJet) : GaugeRows
  | .inl _ => v.1
  | .inr (.inl i) => v.2.1 i
  | .inr (.inr (i, k)) => v.2.2 i k

private def unpackField : PhysicalRows →L[ℝ] Field₂ :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (.inl i)).prod
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (.inr (i, k)))

private def unpackGauge : GaugeRows →L[ℝ] GaugeSecondJet :=
  (ContinuousLinearMap.proj (.inl ())).prod
    ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inr (.inl i))).prod
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
        ContinuousLinearMap.proj (.inr (.inr (i, k)))))

private lemma unpackField_pack (a : Field₂) : unpackField (packField a) = a := by
  funext i
  rfl

private lemma unpackGauge_pack (v : GaugeSecondJet) : unpackGauge (packGauge v) = v := by
  rfl

private lemma packField_bound (a : Field₂) : ‖packField a‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  rintro (i | ⟨i, k⟩)
  · exact (norm_fst_le (a i)).trans (norm_le_pi_norm a i)
  · exact ((norm_le_pi_norm (a i).2 k).trans (norm_snd_le (a i))).trans (norm_le_pi_norm a i)

private lemma packGauge_bound (v : GaugeSecondJet) : ‖packGauge v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  rintro (_ | (i | ⟨i, k⟩))
  · exact norm_fst_le v
  · exact ((norm_le_pi_norm v.2.1 i).trans (norm_fst_le v.2)).trans (norm_snd_le v)
  · exact (((norm_le_pi_norm (v.2.2 i) k).trans (norm_le_pi_norm v.2.2 i)).trans
      (norm_snd_le v.2)).trans (norm_snd_le v)

private lemma strong_coordinate_matches_weak {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → W} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {weak strong : W}
    (hw : ∀ ψ : W →L[ℝ] ℝ, Tendsto (fun n => ψ (f n)) l (𝓝 (ψ weak)))
    (hs : Tendsto f atTop (𝓝 strong)) : weak = strong := by
  obtain ⟨ψ, _, hψ⟩ := exists_dual_vector'' ℝ (weak - strong)
  have heq := tendsto_nhds_unique (hw ψ) ((ψ.continuous.tendsto strong).comp (hs.mono_left hl))
  rw [map_sub, heq, sub_self] at hψ
  exact sub_eq_zero.mp (norm_eq_zero.mp hψ.symm)


private lemma limit_samples {Γ : Type u} [Finite Γ] {X : Submodule ℝ (Jet 2)}
    (tr : BoundaryTrace 2 X) (hTr : actualTraceGraph X tr) (hClosed : IsClosed (X : Set (Jet 2)))
    (g G : MetricField) (ρ : E4 → ℝ) (normal : Sphere → Fin 4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) (hMetric : physicalCoefficientRows g ρ G normal)
    (O : Γ → E4 ≃ₗᵢ[ℝ] E4) (τ : Γ → SU2)
    (Aₙ : ℕ → Field₂) (A : Field₂) (A₄ₙ : ℕ → PhysicalValues 4) (A₄ : PhysicalValues 4)
    (Fₙ : ℕ → Curvature 2) (F : Curvature 2)
    (smp : ℕ → GaugeSample X) (R : ℕ → ℝ) (r Mₐ Mᵥ : ℝ)
    (hMₐ : 0 ≤ Mₐ) (hMᵥ : 0 ≤ Mᵥ)
    (hSamples : ∀ n, SampleRows O τ tr normal ρ G (Aₙ n) (Fₙ n) (smp n))
    (hSize : ∀ n, ‖(smp n).field‖ + ‖(smp n).a₄‖ ≤ R n)
    (hBoundA : ∀ n, ‖(smp n).field‖ ≤ Mₐ) (hBoundV : ∀ n, ‖(smp n).v‖ ≤ Mᵥ)
    (hA₄ₙ : ∀ n i, (fun x : E4 => A₄ₙ n i x) =ᵐ[μ] fun x => (Aₙ n i).1 x)
    (hA₄ : ∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] fun x => (A i).1 x)
    (hA₄Lim : Tendsto A₄ₙ atTop (𝓝 A₄)) (hFLim : Tendsto Fₙ atTop (𝓝 F))
    (hRLim : Tendsto R atTop (𝓝 r)) :
    ∃ sample : GaugeSample X, SampleRows O τ tr normal ρ G A F sample ∧
      ‖sample.field‖ + ‖sample.a₄‖ ≤ r := by
  obtain ⟨_, _, hRellichV⟩ := the_same_h1_jets_have_their_actual_subcritical_strong_limit V
  have hWeakA (n : ℕ) (i : Fin 4) : weakJet ((smp n).field i) := by
    change (smp n).field i ∈ {a | weakJet a}
    rw [← hTr.1]
    exact ((smp n).a i).property
  obtain ⟨s, a₃ₙ, _, a₂, a₃, a₄, hs, ha₃ₙ, haRead, haStrong, haAE⟩ :=
    hRellichV (Fin 4) (fun n i => ((smp n).field i).1) (fun n i => ((smp n).field i).2)
      (5 * Mₐ) (by positivity)
      (fun n j i φ hφ hSupp hBall => hWeakA n j φ hφ hSupp hBall i)
      (fun n i => (add_coordinate_bound ((smp n).field i)).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (smp n).field i).trans (hBoundA n)) (by norm_num)))
  obtain ⟨_, _, hRellichM⟩ := the_same_h1_jets_have_their_actual_subcritical_strong_limit Matrix2
  obtain ⟨t, _, _, v₂, _, _, ht, _, _, hvStrong, hvAE⟩ :=
    hRellichM Unit (fun n _ => (smp (s n)).v.1) (fun n _ => (smp (s n)).v.2.1)
      (5 * Mᵥ) (by positivity)
      (fun n _ i => (hSamples (s n)).weak.1 i)
      (fun n _ => (add_coordinate_bound ((smp (s n)).v.1, (smp (s n)).v.2.1)).trans
        (mul_le_mul_of_nonneg_left (by
          refine (max_le ?_ ?_).trans (hBoundV (s n))
          · exact norm_fst_le (smp (s n)).v
          · exact (norm_fst_le (smp (s n)).v.2).trans (norm_snd_le (smp (s n)).v))
          (by norm_num)))
  let k : ℕ → ℕ := s ∘ t
  have hk : Tendsto k atTop atTop := hs.tendsto_atTop.comp ht.tendsto_atTop
  obtain ⟨l, ap, vp, hl, hltop, hWeak, _, _⟩ :=
    the_same_l2_jet_rows_have_their_actual_common_weak_limit V Matrix2 PhysicalSlot GaugeSlot
      (fun n => packField (smp (k n)).field) (fun n => packGauge (smp (k n)).v)
      (Mₐ + Mᵥ) (add_nonneg hMₐ hMᵥ)
      (fun n => add_le_add ((packField_bound _).trans (hBoundA (k n)))
        ((packGauge_bound _).trans (hBoundV (k n))))
  let _ : l.NeBot := hl
  let a : Field₂ := unpackField ap
  let v : GaugeSecondJet := unpackGauge vp
  have hWeak' (φ : (Field₂ × GaugeSecondJet) →L[ℝ] ℝ) :
      Tendsto (fun n => φ ((smp (k n)).field, (smp (k n)).v)) l (𝓝 (φ (a, v))) := by
    have h := hWeak (φ.comp (unpackField.prodMap unpackGauge))
    change Tendsto (fun n => φ (unpackField (packField (smp (k n)).field),
      unpackGauge (packGauge (smp (k n)).v))) l (𝓝 (φ (a, v))) at h
    simpa only [unpackField_pack, unpackGauge_pack] using h
  have ha₂ (i : Fin 4) : (a i).1 = a₂ i := by
    apply strong_coordinate_matches_weak hltop ?_ ((haStrong i).1.comp ht.tendsto_atTop)
    intro φ
    let read : (PhysicalRows × GaugeRows) →L[ℝ] Lp V 2 μ :=
      (ContinuousLinearMap.proj (.inl i)).comp (ContinuousLinearMap.fst ℝ PhysicalRows GaugeRows)
    exact hWeak (φ.comp read)
  have hv₂ : v.1 = v₂ () := by
    apply strong_coordinate_matches_weak hltop ?_ (hvStrong ()).1
    intro φ
    let read : (PhysicalRows × GaugeRows) →L[ℝ] Lp Matrix2 2 μ :=
      (ContinuousLinearMap.proj (.inl ())).comp (ContinuousLinearMap.snd ℝ PhysicalRows GaugeRows)
    exact hWeak (φ.comp read)
  have hGaugeAE : ∀ᵐ x ∂μ, Tendsto (fun n => ((smp (k n)).U x : Matrix2)) atTop (𝓝 (v.1 x)) := by
    filter_upwards [hvAE, ae_all_iff.mpr (fun n => (hSamples (k n)).gaugeRead)] with x hv hRead
    have hsx : (fun n => ((smp (k n)).U x : Matrix2)) = fun n => (smp (k n)).v.1 x :=
      funext fun n => (hRead n).symm
    rw [hsx, hv₂]
    exact hv ()
  have ha₄AE : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => (smp (k n)).a₄ i x) atTop (𝓝 (a₄ i x)) := by
    have hSampleRead : ∀ᵐ x ∂μ, ∀ n i, (smp (k n)).a₄ i x = ((smp (k n)).field i).1 x :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr (hSamples (k n)).criticalRead
    have hLimitRead : ∀ᵐ x ∂μ, ∀ i, a₄ i x = a₂ i x := ae_all_iff.mpr fun i => (haRead i).2.1
    filter_upwards [haAE, hSampleRead, hLimitRead] with x hx hsr hlr i
    have hsx : (fun n => (smp (k n)).a₄ i x) = fun n => ((smp (k n)).field i).1 x :=
      funext fun n => hsr n i
    rw [hsx, hlr i]
    exact (hx i).comp ht.tendsto_atTop
  have haStrong₃ : Tendsto (fun n => a₃ₙ (k n)) atTop (𝓝 a₃) :=
    tendsto_pi_nhds.mpr fun i => (haStrong i).2.comp ht.tendsto_atTop
  have hR : Tendsto (fun n => R (k n)) l (𝓝 r) := (hRLim.comp hk).mono_left hltop
  obtain ⟨U, a₀, ha₀, hv, hU, hRead, hDeck, hDer, hTrace, hDelta, hEstimate, hCurv⟩ :=
    the_same_h1_gauge_limit_keeps_its_actual_coulomb_trace_and_curvature Γ O τ X tr hTr hClosed
      g G ρ normal hg hPos hMetric
      (fun n => Aₙ (k n)) A (fun n => (smp (k n)).a) a (fun n => (smp (k n)).U)
      (fun n => (smp (k n)).v) v (fun n => A₄ₙ (k n)) A₄ (fun n => a₃ₙ (k n)) a₃
      (fun n => (smp (k n)).a₄) a₄ (fun n => Fₙ (k n)) F l (fun n => R (k n)) r
      hl hltop hWeak'
      (fun n => ⟨(hSamples (k n)).weak, (hSamples (k n)).measurable,
        (hSamples (k n)).gaugeRead, (hSamples (k n)).deck⟩)
      hGaugeAE (fun n => hA₄ₙ (k n)) hA₄ (hA₄Lim.comp hk)
      (fun n i => ⟨(ha₃ₙ (k n) i).1, (hSamples (k n)).criticalRead i⟩)
      (fun i => by rw [ha₂ i]; exact ⟨(haRead i).1, (haRead i).2.1⟩)
      haStrong₃ ha₄AE (fun n => (hSamples (k n)).derivative)
      (fun n => (hSamples (k n)).boundary) (fun n => (hSamples (k n)).delta)
      (fun n => (hSamples (k n)).curvature) (hFLim.comp hk) hR
      (Eventually.of_forall fun n => hSize (k n))
  let result : GaugeSample X := ⟨a₀, U, v, a₄⟩
  have hResult : result.field = a := funext ha₀
  refine ⟨result, ⟨hv, hU, hRead, hDeck, ?_, hTrace, ?_, ?_, ?_⟩, hEstimate⟩
  · rw [hResult]
    exact hDer
  · rw [hResult]
    exact hDelta
  · intro i
    rw [hResult, ha₂ i]
    exact (haRead i).2.1
  · rw [hResult]
    exact hCurv


theorem the_same_small_energy_h1_connection_has_its_actual_coulomb_gauge :
    ExpectedActualSmallEnergyH1ConnectionHasItsCoulombGauge.{u} := by
  classical
  obtain ⟨X, tr, Y, tr₃, I, η, δ, hTr, _, hClosed, _, hComplete, _, hI, hη, hδ, hSmoothGauge⟩ :=
    OriginalSmallEnergyCoulombDilationReturnsItsActualUnitGauge.the_same_small_energy_coulomb_dilation_returns_its_actual_unit_gauge.{u}
  obtain ⟨Cᵥ, hCᵥ, hDescend⟩ := the_same_h1_gauge_has_its_actual_bounded_weak_second_jet
  refine ⟨X, tr, η, δ, hTr, hClosed, hComplete, hη, hδ, ?_⟩
  intro g G ρ normal hg hPos hMetric hInv hNear hFirst
  obtain ⟨ε₀, C, hε₀, hC, hSmooth⟩ := hSmoothGauge g G ρ normal hg hPos hMetric hInv hNear hFirst
  obtain ⟨E, hContE, hEnergy, hOriginalEnergy, hConverges⟩ :=
    the_same_weak_curvature_keeps_its_actual_weighted_energy_limit g ρ hg hMetric.1
      (fun x hx => ⟨hPos x hx, (hMetric.2.2.1 x hx).1, (hMetric.2.2.1 x hx).2.1⟩) hInv
  let ε : ℝ := min ε₀ (δ / C)
  have hε : 0 < ε := lt_min hε₀ (div_pos hδ hC)
  have hεLe : ε ≤ ε₀ := min_le_left _ _
  have hCut : C * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ε₀ (δ / C))
  refine ⟨ε, C, hε, hC, ?_⟩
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
      ‖s.field‖ + ‖s.a₄‖ ≤ R n ∧
      ‖s.v‖ ≤ Cᵥ * (1 + (‖A₄ₙ (shift n)‖ + ‖s.a₄‖) ^ 2 + ‖input n‖ + ‖s.field‖) := by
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
  have hSizeBound (n : ℕ) : ‖(samples n).field‖ + ‖(samples n).a₄‖ ≤ M :=
    (hSize n).trans ((le_abs_self _).trans (hRBound n))
  have hFieldBound (n : ℕ) : ‖(samples n).field‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hSizeBound n)
  have hCriticalBound (n : ℕ) : ‖(samples n).a₄‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hSizeBound n)
  let Mᵥ := Cᵥ * (1 + (M₄ + M) ^ 2 + M₂ + M)
  have hMᵥ : 0 ≤ Mᵥ := by dsimp [Mᵥ]; positivity
  have hVBound (n : ℕ) : ‖(samples n).v‖ ≤ Mᵥ := by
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
  have hStrict : ‖result.a₄‖ < δ :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hEstimate).trans_lt
      ((mul_lt_mul_of_pos_left hSqrt hC).trans_le hCut)
  have hEstimate' : ‖result.field‖ + ‖result.a₄‖ ≤
      C * Real.sqrt (actualWeakBallCurvatureEnergy g ρ F).toReal := by
    simpa only [← (hEnergy F).2, ENNReal.toReal_ofReal (hEnergy F).1] using hEstimate
  exact ⟨result.v, result.U, result.a, result.a₄, hRows.weak, hRows.measurable,
    hRows.gaugeRead, hRows.deck, hRows.derivative, hRows.boundary, hRows.delta,
    hRows.criticalRead, hStrict, hEstimate', hRows.curvature⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge

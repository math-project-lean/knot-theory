import KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeChartStagesSupplyTheirActualSamePairJets

universe u
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCoulombAtlasHasItsActualAffineOverlapJets (actualAtlasCoordinateTransition)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)

def ExpectedActualDelayedNativeChartStagesSupplyTheirSamePairJets : Prop :=
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (I : Type u) (c : I → E4) (radius : I → ℝ)
    (y : ℕ → E4) (ρ : ℕ → ℝ) (baseIndex : ℕ → ℕ)
    (A : ℕ → Fin 4 → E4 → V)
    (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)),
    let K := Metric.closedBall (0 : E4) (3 / 16)
    let P := Metric.closedBall (0 : E4) (1 / 8)
    let U := Metric.ball (0 : E4) (1 / 8)
    let O := Metric.ball (0 : E4) (3 / 16)
    let T := actualAtlasCoordinateTransition c radius
    let W := fun i j => U ∩ T i j ⁻¹' U
    let ψ := fun n i (x : E4) => (y n + ρ n • c i) + (ρ n * radius i) • x
    (∀ i, 0 < radius i) → (∀ n, 0 < ρ n) →
    ∀ (stage : I → ℕ → NativeCoulombStage X) (v : I → ℕ → GaugeSecondJet)
      (N start : I → ℕ) (g : ℕ → ℕ) (L : I → NativeCoulombLimit K m)
      (E Z Q C₃ C₆ Csec A₀ M : ℝ),
      let tail := fun i n => n + N i
      let stored := fun i n => stage i (g n - N i)
      let u := fun i n => (stored i n).aGauge
      let a := fun i n k (x : E4) => ((stored i n).a k).val.1 x
      let J := fun i n l k (x : E4) => ((stored i n).a k).val.2 l x
      let h := fun i j n => overlapGaugeValue (u i n) (u j n ∘ T i j)
      let aR := fun i j n k x => (radius i / radius j) • a j n k (T i j x)
      let JR := fun i j n l k x => (radius i / radius j)^2 • J j n l k (T i j x)
      0 ≤ A₀ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
      (∀ i n, ‖(stage i n).a₄‖ ≤ A₀ ∧
        SamePhysicalLocalW16 basis (stage i n).a (stage i n).a₄ (stage i n).d E Z Q C₃ C₆ Csec M) →
      (∀ i n, weakMatrixSecond (v i n) ∧
        ((fun x : E4 => (v i n).1 x) =ᵐ[μ] fun x => ((stage i n).aGauge x : Matrix2))) →
      (∀ i n, ∀ᵐ x ∂μ, ∀ k,
        (v i n).2.1 k x =
          ((stage i n).aGauge x : Matrix2) *
            matrixRead ((ρ (tail i n) * radius i) • A (baseIndex (tail i n)) k (ψ (tail i n) i x)) -
          matrixRead (((stage i n).a k).val.1 x) * ((stage i n).aGauge x : Matrix2)) →
      StrictMono g → (∀ i n, N i ≤ g (start i + n)) →
      (∀ i, NativeCoulombLimitOf O P basis (fun n => stored i (start i + n)) (L i)) →
      ∀ i j, IsOpen (W i j) ∧ T i j '' W i j = W j i ∧
        (∀ n x, ψ n j (T i j x) = ψ n i x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          let p := max (start i) (start j) + n
          let ν := (volume : Measure E4).restrict (W i j)
          let D := overlapRelativeRow (h i j p) (a i p) (aR i j p)
          let Q₂ := overlapRelativeSecondRow (h i j p) (a i p) (aR i j p) (J i p) (JR i j p)
          MatrixOverlapJet (W i j) (h i j p) D Q₂ ∧
          (eLpNorm (h i j p) 6 ν).toReal ≤ C ∧
          (∀ k, (eLpNorm (D k) 6 ν).toReal ≤ C) ∧
          ∀ l k, (eLpNorm (Q₂ l k) 6 ν).toReal ≤ C

open OriginalCoulombAtlasHasItsActualAffineOverlapJets
  (the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open private nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000 in
/-- Read the ordered pair of original stages at a common absolute index on each overlap. -/
theorem the_actual_delayed_native_chart_stages_supply_their_same_pair_jets :
    ExpectedActualDelayedNativeChartStagesSupplyTheirSamePairJets.{u} := by
  intro I c radius y ρ baseIndex A m basis X K P U O T W ψ hRadius hρ
    stage v N start g L E Z Q C₃ C₆ Csec A₀ M tail stored gauges a J h aR JR
    hA₀ hQ hC₃ hC₆ hW16 hGauge hSource _ hStart hLimit i j
  let q := max (start i) (start j)
  let chart (side : Bool) := cond side j i
  let sample (n : ℕ) := g (q + n)
  let localIndex (side : Bool) (n : ℕ) := sample n - N (chart side)
  let shift (side : Bool) (n : ℕ) := q - start (chart side) + n
  have hStartLe (side : Bool) : start (chart side) ≤ q := by
    cases side
    · exact le_max_left (start i) (start j)
    · exact le_max_right (start i) (start j)
  have hShiftIndex (side : Bool) (n : ℕ) : start (chart side) + shift side n = q + n := by
    have hLe := hStartLe side
    change start (chart side) + (q - start (chart side) + n) = q + n
    omega
  have hPhysicalIndex (side : Bool) (n : ℕ) :
      tail (chart side) (localIndex side n) = sample n := by
    have hAt := hStart (chart side) (shift side n)
    rw [hShiftIndex side n] at hAt
    exact Nat.sub_add_cancel hAt
  let pairStage (side : Bool) (n : ℕ) := stage (chart side) (localIndex side n)
  let pairGauge (side : Bool) (n : ℕ) := v (chart side) (localIndex side n)
  let pairLimit (side : Bool) : NativeCoulombLimit K m :=
    ⟨(L (chart side)).reps ∘ shift side, (L (chart side)).value, (L (chart side)).jet⟩
  have hPairLimit (side : Bool) : NativeCoulombLimitOf O P basis (pairStage side) (pairLimit side) := by
    have hStrict : StrictMono (shift side) := fun _ _ hab => Nat.add_lt_add_left hab _
    have hStages : (fun n => stored (chart side) (start (chart side) + n)) ∘ shift side =
        pairStage side := by
      funext n
      change stored (chart side) (start (chart side) + shift side n) = pairStage side n
      rw [hShiftIndex side n]
    rw [← hStages]
    exact nativeLimit_subsequence (hLimit (chart side)) hStrict
  obtain ⟨_, hOverlap, _, _, C, hC, hBounds⟩ :=
    the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets.{0}
      Bool (c ∘ chart) (radius ∘ chart) (y ∘ sample) (ρ ∘ sample) (baseIndex ∘ sample) A m basis X
      (fun side => hRadius (chart side)) (fun n => hρ (sample n))
      pairStage pairLimit pairGauge E Z Q C₃ C₆ Csec A₀ M hA₀ hQ hC₃ hC₆
      (fun n side => hW16 (chart side) (localIndex side n)) hPairLimit
      (fun n side => hGauge (chart side) (localIndex side n)) (by
        intro n side
        have hRow := hSource (chart side) (localIndex side n)
        rw [hPhysicalIndex side n] at hRow
        exact hRow)
  refine ⟨(hOverlap false true).1, (hOverlap false true).2, ?_, C, hC, ?_⟩
  · intro n x
    have hCoordinate : c j + radius j • T i j x = c i + radius i • x :=
      ((the_actual_affine_charts_identify_their_common_point
        (c i) (c j) (radius i) (radius j) (hRadius i) (hRadius j)).2.2.1 x).1
    change (y n + ρ n • c j) + (ρ n * radius j) • T i j x =
      (y n + ρ n • c i) + (ρ n * radius i) • x
    simpa only [smul_add, mul_smul, add_assoc] using
      congrArg (fun z : E4 => y n + ρ n • z) hCoordinate
  · intro n p ν D Q₂
    obtain ⟨hW26, hNormH, hNormD, hNormQ⟩ := hBounds n false true
    exact ⟨the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
      (W i j) (h i j p) (a i p) (aR i j p) (J i p) (JR i j p) hW26,
      hNormH, hNormD, hNormQ⟩

end KnotHolonomy.ProofExecution20261113.OriginalDelayedNativeChartStagesSupplyTheirActualSamePairJets


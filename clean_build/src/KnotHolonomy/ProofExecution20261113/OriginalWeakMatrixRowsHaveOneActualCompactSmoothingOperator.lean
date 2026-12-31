import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakMatrixRowsHaveOneActualCompactSmoothingOperator

open private mollRadius mollRadius_lt mollify mollify_smooth mollify_hasCompactSupport
  mollify_direction_eq mollLp mollLp_tendsto mollLp_ae from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

-- The margin is chosen before either the matrix row or its derivative is given.
-- This also covers K = ∅, without choosing a base point of K.
private theorem common_margin
    {W K : Set E4}
    (hW : IsOpen W)
    (hK : IsCompact K)
    (hKW : K ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, ∀ x ∈ K, Metric.closedBall x (mollRadius δ n) ⊆ W := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨δ, hδ, ?_⟩
  intro n x hx y hy
  have hdist : dist y x ≤ mollRadius δ n :=
    Metric.mem_closedBall.mp hy
  have hsmall : dist y x < δ :=
    hdist.trans_lt (mollRadius_lt hδ n)
  have hmem : y ∈ Metric.thickening δ K :=
    Metric.mem_thickening_iff.2 ⟨x, hx, hsmall⟩
  exact hthick hmem

-- First compare the actual pointwise integral to its L² representative
-- on the whole space. Compact support is needed by mollLp_ae here.
private theorem whole_space_error
    {δ : ℝ} (hδ : 0 < δ)
    {g : E4 → Matrix2}
    (hg : MemLp g 2 volume)
    {C : Set E4} (hC : IsCompact C)
    (hs : Function.support g ⊆ C) :
    Tendsto
      (fun n => eLpNorm (fun y => mollify hδ n g y - g y) 2 volume)
      atTop (𝓝 0) := by
  let v : Lp Matrix2 2 (volume : Measure E4) := hg.toLp g
  have hv : (fun x => v x) =ᵐ[volume] g :=
    hg.coeFn_toLp
  have happrox (n : ℕ) :
      (fun x => mollLp hδ n v x) =ᵐ[volume] mollify hδ n g :=
    mollLp_ae hδ n hg hC hs
  have hdiff (n : ℕ) :
      (⇑(mollLp hδ n v) - ⇑v) =ᵐ[volume]
        (fun y => mollify hδ n g y - g y) := by
    filter_upwards [happrox n, hv] with x hx hx'
    change mollLp hδ n v x - v x = mollify hδ n g x - g x
    rw [hx, hx']
  have heq (n : ℕ) :
      edist (mollLp hδ n v) v =
        eLpNorm (fun y => mollify hδ n g y - g y) 2 volume := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (hdiff n)
  have hLp :
      Tendsto
        (fun n => mollLp hδ n v)
        atTop (𝓝 v) :=
    mollLp_tendsto hδ v
  have hconv :
      Tendsto (fun n => edist (mollLp hδ n v) v) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hLp
  exact hconv.congr heq

-- Restriction only decreases the error of the zero extension. On K the
-- extension can then be removed in the second term of the difference.
private theorem restricted_error
    {W K : Set E4}
    (hK : MeasurableSet K)
    (hKW : K ⊆ W)
    {f : E4 → Matrix2}
    {a : ℕ → E4 → Matrix2}
    (hglobal :
      Tendsto
        (fun n => eLpNorm (fun y => a n y - W.indicator f y) 2 volume)
        atTop (𝓝 0)) :
    Tendsto
      (fun n => eLpNorm (fun y => a n y - f y) 2 (volume.restrict K))
      atTop (𝓝 0) := by
  let ν : Measure E4 := volume.restrict K
  have hinside : ∀ᵐ y ∂ν, y ∈ K :=
    ae_restrict_mem hK
  have hid : W.indicator f =ᵐ[ν] f := by
    filter_upwards [hinside] with y hy
    exact Set.indicator_of_mem (hKW hy) f
  have hsub (n : ℕ) :
      (fun y => a n y - f y) =ᵐ[ν]
        (fun y => a n y - W.indicator f y) := by
    filter_upwards [hid] with y hy
    exact congrArg (fun z => a n y - z) hy.symm
  have hle (n : ℕ) :
      eLpNorm (fun y => a n y - f y) 2 ν ≤
        eLpNorm (fun y => a n y - W.indicator f y) 2 volume := by
    calc
      eLpNorm (fun y => a n y - f y) 2 ν
          = eLpNorm (fun y => a n y - W.indicator f y) 2 ν :=
            eLpNorm_congr_ae (hsub n)
      _ ≤ eLpNorm (fun y => a n y - W.indicator f y) 2 volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
  have hnonneg (n : ℕ) :
      0 ≤ eLpNorm (fun y => a n y - f y) 2 ν :=
    zero_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hglobal hnonneg hle

-- All rows use the closed unit ball as support bound for the input.
-- The support of the smoothed output can extend beyond that ball.
private theorem smooth_row
    {δ : ℝ} (hδ : 0 < δ)
    {W K : Set E4}
    (hW : IsOpen W)
    (hWB : W ⊆ Ball)
    (hK : IsCompact K)
    (hKW : K ⊆ W)
    (f : E4 → Matrix2)
    (hf : MemLp f 2 (volume.restrict W)) :
    let a := fun n => mollify hδ n (W.indicator f)
    (∀ n, ContDiff ℝ ∞ (a n) ∧
      HasCompactSupport (a n) ∧ MemLp (a n) 2 (volume.restrict K)) ∧
    Tendsto
      (fun n => eLpNorm (fun y => a n y - f y) 2 (volume.restrict K))
      atTop (𝓝 0) := by
  let g := W.indicator f
  have hext :
      MemLp g 2 volume ↔ MemLp f 2 (volume.restrict W) :=
    memLp_indicator_iff_restrict hW.measurableSet
  have hg : MemLp g 2 volume := hext.mpr hf
  have hloc : LocallyIntegrable g volume :=
    hg.locallyIntegrable (by norm_num)
  let C := Metric.closedBall (0 : E4) 1
  have hC : IsCompact C :=
    isCompact_closedBall (0 : E4) 1
  have hsupportW : Function.support g ⊆ W :=
    Set.support_indicator_subset
  have hsupportB : Function.support g ⊆ Ball :=
    hsupportW.trans hWB
  have hs : Function.support g ⊆ C :=
    hsupportB.trans Metric.ball_subset_closedBall
  constructor
  · intro n
    have hreg : ContDiff ℝ ∞ (mollify hδ n g) :=
      mollify_smooth hδ n hloc
    have hc : HasCompactSupport (mollify hδ n g) :=
      mollify_hasCompactSupport hδ n hC hs
    have hmem : MemLp (mollify hδ n g) 2 volume :=
      hreg.continuous.memLp_of_hasCompactSupport hc
    exact ⟨hreg, hc, hmem.mono_measure Measure.restrict_le_self⟩
  · have hglobal :
        Tendsto
          (fun n => eLpNorm (fun y => mollify hδ n g y - g y) 2 volume)
          atTop (𝓝 0) :=
      whole_space_error hδ hg hC hs
    exact restricted_error
      (f := f)
      (a := fun n => mollify hδ n g)
      hK.measurableSet hKW hglobal

-- Transfer a row estimate using exact equality on K. No integrability
-- off K is required of the differentiated sequence for this step.
private theorem transfer_row
    {K : Set E4} (hK : MeasurableSet K)
    {a b : ℕ → E4 → Matrix2}
    {d : E4 → Matrix2}
    (heq : ∀ n, Set.EqOn (a n) (b n) K)
    (hb : ∀ n, MemLp (b n) 2 (volume.restrict K))
    (ht : Tendsto
      (fun n => eLpNorm (fun y => b n y - d y) 2 (volume.restrict K))
      atTop (𝓝 0)) :
    (∀ n, MemLp (a n) 2 (volume.restrict K)) ∧
    Tendsto
      (fun n => eLpNorm (fun y => a n y - d y) 2 (volume.restrict K))
      atTop (𝓝 0) := by
  let ν : Measure E4 := volume.restrict K
  have hae (n : ℕ) : b n =ᵐ[ν] a n := by
    filter_upwards [ae_restrict_mem hK] with y hy
    exact (heq n hy).symm
  have hd (n : ℕ) :
      (fun y => b n y - d y) =ᵐ[ν] (fun y => a n y - d y) := by
    filter_upwards [hae n] with y hy
    exact congrArg (fun z => z - d y) hy
  have hnorm (n : ℕ) :
      eLpNorm (fun y => b n y - d y) 2 ν =
        eLpNorm (fun y => a n y - d y) 2 ν :=
    eLpNorm_congr_ae (hd n)
  constructor
  · intro n
    exact (memLp_congr_ae (hae n)).mp (hb n)
  · apply ht.congr
    exact hnorm

theorem each_compact_physical_window_has_one_matrix_smoothing_sequence_commuting_with_the_actual_weak_directions :
  ∀ (W K : Set E4),
    let νW := (volume : Measure E4).restrict W
    let η := (volume : Measure E4).restrict K
    IsOpen W → W ⊆ Ball → IsCompact K → K ⊆ W →
    ∃ (S : ℕ → (E4 → Matrix2) → (E4 → Matrix2)),
      (∀ (f : E4 → Matrix2), MemLp f 2 νW →
        (∀ n, ContDiff ℝ ∞ (S n f) ∧ HasCompactSupport (S n f) ∧ MemLp (S n f) 2 η) ∧
        Tendsto (fun n => eLpNorm (fun y => S n f y - f y) 2 η) atTop (𝓝 0)) ∧
      (∀ (f d : E4 → Matrix2) (i : Fin 4), MemLp f 2 νW →
        overlapWeakDerivative W f d i →
        ∀ n, Set.EqOn (direction (S n f) i) (S n d) K) ∧
      ∀ (f : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
        MemLp f 2 νW → (∀ i, MemLp (D i) 2 νW ∧ overlapWeakDerivative W f (D i) i) →
        (∀ n, MemLp (S n f) 2 η) ∧
        Tendsto (fun n => eLpNorm (fun y => S n f y - f y) 2 η) atTop (𝓝 0) ∧
        ∀ j : Fin 4, (∀ n, MemLp (direction (S n f) j) 2 η) ∧
          Tendsto (fun n => eLpNorm (fun y => direction (S n f) j y - D j y) 2 η) atTop (𝓝 0) := by
  intro W K νW η hW hWB hK hKW
  obtain ⟨δ, hδ, hmargin⟩ := common_margin hW hK hKW
  let S : ℕ → (E4 → Matrix2) → E4 → Matrix2 :=
    fun n f => mollify hδ n (W.indicator f)
  have hrow (f : E4 → Matrix2) (hf : MemLp f 2 νW) :
      (∀ n, ContDiff ℝ ∞ (S n f) ∧
        HasCompactSupport (S n f) ∧ MemLp (S n f) 2 η) ∧
      Tendsto
        (fun n => eLpNorm (fun y => S n f y - f y) 2 η)
        atTop (𝓝 0) :=
    smooth_row hδ hW hWB hK hKW f hf
  -- Only the undifferentiated row needs an L² hypothesis here.
  have hcomm
      (f d : E4 → Matrix2)
      (i : Fin 4)
      (hf : MemLp f 2 νW)
      (hw : overlapWeakDerivative W f d i) :
      ∀ n, Set.EqOn (direction (S n f) i) (S n d) K := by
    have hf0 : MemLp (W.indicator f) 2 volume :=
      (memLp_indicator_iff_restrict hW.measurableSet).2 hf
    intro n x hx
    have hball : Metric.closedBall x (mollRadius δ n) ⊆ W :=
      hmargin n x hx
    exact mollify_direction_eq hδ n hW hf0 hw hball
  refine ⟨S, hrow, hcomm, ?_⟩
  intro f D hf hD
  obtain ⟨hreg, hconv⟩ := hrow f hf
  have hmem (n : ℕ) : MemLp (S n f) 2 η :=
    (hreg n).2.2
  refine ⟨hmem, hconv, ?_⟩
  intro j
  obtain ⟨hd, hw⟩ := hD j
  obtain ⟨hdreg, hdconv⟩ := hrow (D j) hd
  have hdmem (n : ℕ) : MemLp (S n (D j)) 2 η :=
    (hdreg n).2.2
  have heq (n : ℕ) :
      Set.EqOn (direction (S n f) j) (S n (D j)) K :=
    hcomm f (D j) j hf hw n
  exact transfer_row
    (a := fun n => direction (S n f) j)
    (b := fun n => S n (D j))
    (d := D j)
    hK.measurableSet heq hdmem hdconv


end KnotHolonomy.ProofExecution20261113.OriginalWeakMatrixRowsHaveOneActualCompactSmoothingOperator

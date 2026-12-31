import KnotHolonomy.ProofExecution20261113.OriginalCountablyManyPhysicalCoulombWindowsHaveTheirActualUniformSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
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
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
open OriginalGoodBallCoulombHasItsSameHolderFields (SameHolderTransfer)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open scoped InnerProductSpace
open OriginalCountablyManyPhysicalCoulombWindowsHaveTheirActualUniformSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalAllSmallerOverlapWindowsReadTheSameActualLimitAndSequence

universe u

theorem one_choice_for_all_physical_windows_also_gives_the_actual_representatives_on_every_smaller_overlap :
  ∀ {I : Type u} [Countable I] {m : ℕ} (e : OrthonormalBasis (Fin m) ℝ V)
    (K : I → Set E4) (a : I → ℕ → Fin 4 → E4 → V),
    (∀ i, IsCompact (K i)) →
    (∀ i, ∃ H : ℝ, 0 ≤ H ∧
      ∃ (w : ℕ → Fin m → Fin 4 → (↥(K i) →ᵇ ℝ)) (s : ℕ → ℕ)
        (l : Fin m → Fin 4 → (↥(K i) →ᵇ ℝ)) (W : ℕ → Fin 4 → (↥(K i) →ᵇ V)),
        SameHolderTransfer H (fun n c j x => colorRead e c (a i n j x)) w s l ∧
        ∀ n j x, W n j x = ∑ c : Fin m, w n c j x • e c) →
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (r : ℕ → ℕ) (W : ∀ i, ℕ → Fin 4 → (↥(K i) →ᵇ V))
        (p : ∀ i, Fin 4 → (↥(K i) →ᵇ V)),
        StrictMono r ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
          ∀ hx : x ∈ K i, W i n j ⟨x,hx⟩ = a i (s (r n)) j x) ∧
        (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) ∧
        (∀ i, ∃ D : ℝ, 0 ≤ D ∧
          (∀ n j (x y : ↥(K i)), ‖W i n j x‖ ≤ D ∧
            ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
          ∀ j (x y : ↥(K i)), ‖p i j x‖ ≤ D ∧
            ‖p i j x - p i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
        ∀ (i : I) (J : Set E4) (hJ : J ⊆ K i),
          let X : ↥J → ↥(K i) := fun x => ⟨x.1,hJ x.2⟩
          ∃ (u : ℕ → Fin 4 → (↥J →ᵇ V)) (v : Fin 4 → (↥J →ᵇ V)),
            (∀ n j x, u n j x = W i n j (X x)) ∧ (∀ j x, v j x = p i j (X x)) ∧
            (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict J,
              ∀ hx : x ∈ J, u n j ⟨x,hx⟩ = a i (s (r n)) j x) ∧
            (∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v j))) ∧
            ∀ (t : ℕ → ℕ), StrictMono t →
              ∀ j, Tendsto (fun n => u (t n) j) atTop (𝓝 (v j)) := by
  intro I _ m e K a hK hdata s hs
  obtain ⟨U, hU, hselect⟩ :=
    the_actual_coloured_physical_windows_have_one_uniform_subsequence_after_any_increasing_selection
      e K a hK hdata
  obtain ⟨r, p, hr, hp, hb⟩ := hselect s hs
  let W : ∀ i, ℕ → Fin 4 → (↥(K i) →ᵇ V) :=
    fun i n j => U i (s (r n)) j
  have hrep (i : I) (n : ℕ) (j : Fin 4) :
      ∀ᵐ x ∂(volume : Measure E4).restrict (K i),
        ∀ hx : x ∈ K i, W i n j ⟨x,hx⟩ = a i (s (r n)) j x :=
    hU i (s (r n)) j
  refine ⟨r, W, p, hr, hrep, hp, ?_, ?_⟩
  · intro i
    obtain ⟨D, hD, hseq, hlim⟩ := hb i
    exact ⟨D, hD, fun n => hseq (s (r n)), hlim⟩
  intro i J hJ X
  -- Precomposition works also for noncompact and empty subwindows.
  let f : ContinuousMap (↥J) (↥(K i)) := ⟨X, continuous_inclusion hJ⟩
  let u : ℕ → Fin 4 → (↥J →ᵇ V) :=
    fun n j => (W i n j).compContinuous f
  let v : Fin 4 → (↥J →ᵇ V) :=
    fun j => (p i j).compContinuous f
  have hu (n : ℕ) (j : Fin 4) (x : ↥J) :
      u n j x = W i n j (X x) := rfl
  have hv (j : Fin 4) (x : ↥J) : v j x = p i j (X x) := rfl
  have hae (n : ℕ) (j : Fin 4) :
      ∀ᵐ x ∂(volume : Measure E4).restrict J,
        ∀ hx : x ∈ J, u n j ⟨x,hx⟩ = a i (s (r n)) j x := by
    have hsmall : ∀ᵐ x ∂(volume : Measure E4).restrict J,
        ∀ hx : x ∈ K i, W i n j ⟨x,hx⟩ = a i (s (r n)) j x :=
      ae_restrict_of_ae_restrict_of_subset hJ (hrep i n j)
    filter_upwards [hsmall] with x hx
    intro hxJ
    rw [hu]
    exact hx (hJ hxJ)
  have hdist (n : ℕ) (j : Fin 4) :
      dist (u n j) (v j) ≤ dist (W i n j) (p i j) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    change ‖u n j x - v j x‖ ≤ _
    rw [hu, hv]
    exact BoundedContinuousFunction.norm_coe_le_norm (W i n j - p i j) (X x)
  have hconv (j : Fin 4) : Tendsto (fun n => u n j) atTop (𝓝 (v j)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hp i j) ε hε] with n hn
    exact (hdist n j).trans_lt hn
  refine ⟨u, v, hu, hv, hae, hconv, ?_⟩
  intro t ht j
  exact (hconv j).comp ht.tendsto_atTop

end KnotHolonomy.ProofExecution20261113.OriginalAllSmallerOverlapWindowsReadTheSameActualLimitAndSequence

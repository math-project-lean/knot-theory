import KnotHolonomy.ProofExecution20261113.OriginalAffineGaugeSequencesAdmitTheirActualContinuousMatrixTransportEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalCountablyManyAffineOverlapsReadTheirActualOrderedGaugeLimits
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
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalAffinePhysicalChartsHaveOneActualCoherentRelativeGauge
open OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
set_option maxHeartbeats 32000000
open OriginalAffineGaugeSequencesAdmitTheirActualContinuousMatrixTransportEverywhere
open OriginalCountablyManyAffineOverlapsReadTheirActualOrderedGaugeLimits
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablePhysicalChangesHaveOneActualUnitaryAndOrderedLimit

universe u

theorem the_same_weak_gauges_give_smooth_transport_and_one_ordered_subsequence_on_all_the_affine_overlaps :
  ∀ {I : Type u} [Countable I]
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V) (b₀ : I → Fin 4 → E4 → V)
    (A B a b : I → ℕ → Fin 4 → E4 → V)
    (U U' : I → ℕ → E4 → SU2) (G G' : I → ℕ → GaugeSecondJet),
    let J := fun i => closure (O i)
    let D := fun i => F i '' J i
    let ν := fun i => (volume : Measure E4).restrict (O i)
    let P := fun i (k j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
    let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
      τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
    let L₀ := fun i x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap
    let e := S4StereographicMetric.basis
    let gauge := fun (g : GaugeSecondJet) (z : E4 → SU2) (f w : Fin 4 → E4 → V) =>
      weakMatrixSecond g ∧ ((fun x => g.1 x) =ᵐ[μ] fun x => (z x : Matrix2)) ∧
        ∀ᵐ x ∂μ, ∀ j, g.2.1 j x =
          (z x : Matrix2) * matrixRead (f j x) - matrixRead (w j x) * (z x : Matrix2)
    (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧ O i ⊆ Ball ∧
      J i ⊆ (F i).source ∧ D i ⊆ Ball ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
      (∀ k, ContinuousOn (b₀ i k) (J i)) ∧ IsCompact (K i)) →
    (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) →
    (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) →
    (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A i n k x =
      τ i x (∑ j : Fin 4, P i k j x • B i n j (F i x)) + b₀ i k x) →
    (∀ i n, gauge (G i n) (U i n) (A i n) (a i n)) →
    (∀ i n, gauge (G' i n) (U' i n) (B i n) (b i n)) →
    ∀ (hKO : ∀ i, K i ⊆ O i)
      (u : ∀ i, ℕ → Fin 4 → (↥(J i) →ᵇ V)) (v : ∀ i, ℕ → Fin 4 → (↥(D i) →ᵇ V))
      (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V)) (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V)),
      let X := fun i (x : ↥(K i)) => (⟨x.1, subset_closure (hKO i x.property)⟩ : ↥(J i))
      let Z := fun i (x : ↥(K i)) =>
        (⟨F i x, Set.mem_image_of_mem (F i) (X i x).property⟩ : ↥(D i))
      (∀ i n k, ∀ᵐ x ∂(volume : Measure E4).restrict (J i),
        ∀ hx : x ∈ J i, u i n k ⟨x,hx⟩ = a i n k x) →
      (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (D i),
        ∀ hx : x ∈ D i, v i n j ⟨x,hx⟩ = b i n j x) →
      (∀ i k, Tendsto (fun n => u i n k) atTop (𝓝 (p i k))) →
      (∀ i j, Tendsto (fun n => v i n j) atTop (𝓝 (q i j))) →
      ∃ (T : I → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I → E4 → SU2 → SU2),
        let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
        let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
        (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
          (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
          ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
            ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) ∧
        (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
          ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) ∧
        ∀ s : ℕ → ℕ, StrictMono s →
          ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧
            ∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (R i ∘ s ∘ r) (L i) ∧
              (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
              (∀ n k x, (L i).firstRep n k x =
                (L i).rep n x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i (s (r n)) j (Z i x)) + b₀ i k x) -
                  matrixRead (u i (s (r n)) k (X i x)) * (L i).rep n x) ∧
              ∀ k x, (L i).firstValue k x =
                (L i).value x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
                  matrixRead (p i k (X i x)) * (L i).value x := by
  classical
  intro I _ F O K τ b₀ A B a b U U' G G'
    J D ν P y L₀ e gauge
    hGeom hinner hdiff hAB hG hG' hKO u v p q X Z hu hv hp hq

  -- Choose on the full sequence before any subsequence is prescribed.
  have supply (i : I) :
      ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : E4 → SU2 → SU2),
        let h := fun n => overlapGaugeValue (U i n) (fun x => Ψ x (U' i n (F i x)))
        let R := fun n => overlapRelativeRow (h n) (a i n) (y i n)
        ContDiffOn ℝ ∞ T (F i).source ∧
        (∀ x w, T x (matrixRead w) = matrixRead (τ i x w)) ∧
        (∀ x ∈ O i, (∀ w : SU2, T x (w : Matrix2) = (Ψ x w : Matrix2)) ∧
          ∀ M N : Matrix2, T x (M * N) = T x M * T x N) ∧
        (∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ n, MemLp (h n) ⊤ (ν i) ∧
          ∀ k, MemLp (R n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h n) (R n k) k := by
    obtain ⟨hF, hInv, ho, hBall, hJ, hD, hL, hr, _⟩ := hGeom i
    exact one_actual_smooth_matrix_transport_and_pointwise_unitary_action_give_all_the_weak_relative_rows
      (F i) (O i) (τ i) (b₀ i) (U i) (U' i) (G i) (G' i)
      (A i) (B i) (a i) (b i)
      hF hInv ho hBall hJ hD hL hr
      (hinner i) (hdiff i) (hAB i) (hG i) (hG' i)
      (u i) (v i) (p i) (q i) (hu i) (hv i) (hp i) (hq i)
  choose T Ψ hT using supply
  let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
  let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
  have hSU : ∀ i n x, h i n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun i => (hT i).2.2.2.1
  have hWeak : ∀ i n, MemLp (h i n) ⊤ (ν i) ∧
      ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k :=
    fun i => (hT i).2.2.2.2
  refine ⟨T, Ψ, ?_, hWeak, ?_⟩
  · intro i
    exact ⟨(hT i).1, (hT i).2.1, (hT i).2.2.1⟩
  · intro s hs
    have hWindows : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧ O i ⊆ Ball ∧
        J i ⊆ (F i).source ∧ ContinuousOn (L₀ i) (J i) ∧
        (∀ k, ContinuousOn (b₀ i k) (J i)) ∧ IsCompact (K i) := by
      intro i
      obtain ⟨hF, hInv, ho, hBall, hJ, _, hL, hr, hK⟩ := hGeom i
      exact ⟨hF, hInv, ho, hBall, hJ, hL.continuousOn.mono hJ, hr, hK⟩
    exact one_common_selection_gives_every_ordered_matrix_limit_for_countably_many_physical_overlap_equations
      F O K τ b₀ a b h hWindows hKO u v p q hu hv hp hq hSU hWeak s hs

end KnotHolonomy.ProofExecution20261113.OriginalCountablePhysicalChangesHaveOneActualUnitaryAndOrderedLimit

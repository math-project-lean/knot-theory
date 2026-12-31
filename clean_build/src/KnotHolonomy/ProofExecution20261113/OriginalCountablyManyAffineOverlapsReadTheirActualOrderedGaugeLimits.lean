import KnotHolonomy.ProofExecution20261113.OriginalCountablyManyOrderedRelativeLimitsKeepEvenTheirInitialRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits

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
open OriginalCountableCoulombOverlapsHaveTheirActualGlobalLimits
open OriginalCountablyManyOrderedRelativeLimitsKeepEvenTheirInitialRepresentatives
open OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
set_option maxHeartbeats 30000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablyManyAffineOverlapsReadTheirActualOrderedGaugeLimits

universe u

/-- Sample both fields with one index map. For a repeated index we need
the sampled fields themselves, including the field on the image window. -/
private theorem sampled_field_limits
    {J D : Set E4}
    (u : ℕ → Fin 4 → (J →ᵇ V)) (v : ℕ → Fin 4 → (D →ᵇ V))
    (p : Fin 4 → (J →ᵇ V)) (q : Fin 4 → (D →ᵇ V))
    (hp : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (p k)))
    (hq : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (q j)))
    (s : ℕ → ℕ) (hs : StrictMono s ∨ ∃ k, s = fun _ => k) :
    ∃ (p' : Fin 4 → (J →ᵇ V)) (q' : Fin 4 → (D →ᵇ V)),
      (∀ k, Tendsto (fun n => u (s n) k) atTop (𝓝 (p' k))) ∧
      (∀ j, Tendsto (fun n => v (s n) j) atTop (𝓝 (q' j))) ∧
      (StrictMono s → p' = p ∧ q' = q) := by
  rcases hs with hStrict | ⟨k, rfl⟩
  · exact ⟨p, q, fun i => (hp i).comp hStrict.tendsto_atTop,
      fun j => (hq j).comp hStrict.tendsto_atTop, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨u k, v k, fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, ?_⟩
    intro hStrict
    have impossible : k < k := hStrict (Nat.zero_lt_succ 0)
    exact (Nat.lt_irrefl k impossible).elim

theorem one_common_selection_gives_every_ordered_matrix_limit_for_countably_many_physical_overlap_equations :
  ∀ {I : Type u} [Countable I]
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V) (b₀ : I → Fin 4 → E4 → V)
    (a b : I → ℕ → Fin 4 → E4 → V) (h : I → ℕ → E4 → Matrix2),
    let J := fun i => closure (O i)
    let D := fun i => F i '' J i
    let ν := fun i => (volume : Measure E4).restrict (O i)
    let P := fun i (k j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
    let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
      τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
    let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
    (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧ O i ⊆ Ball ∧
      J i ⊆ (F i).source ∧
      ContinuousOn (fun x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap) (J i) ∧
      (∀ k, ContinuousOn (b₀ i k) (J i)) ∧ IsCompact (K i)) →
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
      (∀ i n x, h i n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
        ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) →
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
  intro I _ F O K τ b₀ a b h J D ν P y R hGeom hKO u v p q X Z hu hv hp hq hSU hWeak s hs
  let ordered (i : I) (m : ℕ) (f : ↥(K i) →ᵇ Matrix2)
      (g : Fin 4 → (↥(K i) →ᵇ Matrix2)) : Prop :=
    ∀ (k : Fin 4) (x : ↥(K i)), g k x =
      f x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i m j (Z i x)) + b₀ i k x) -
        matrixRead (u i m k (X i x)) * f x
  let limiting (i : I) (f : ↥(K i) →ᵇ Matrix2)
      (g : Fin 4 → (↥(K i) →ᵇ Matrix2)) : Prop :=
    (∀ x ∈ interior (K i), onAmbient f x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ (k : Fin 4) (x : ↥(K i)), g k x =
      f x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
        matrixRead (p i k (X i x)) * f x
  have supply (i : I) (t : ℕ → ℕ) (ht : StrictMono t ∨ ∃ k, t = fun _ => k) :
      ∃ (r : ℕ → ℕ) (L : OverlapWindowLimit (K i)),
        StrictMono r ∧ OverlapWindowLimitOf (h i ∘ t ∘ r) (R i ∘ t ∘ r) L ∧
        (∀ n, ordered i (t (r n)) (L.rep n) (L.firstRep n)) ∧
        (StrictMono t → limiting i L.value L.firstValue) := by
    obtain ⟨hF, hInv, ho, hBall, hSource, hτ, hb₀, hCompact⟩ := hGeom i
    obtain ⟨p', q', hp', hq', hSame⟩ :=
      sampled_field_limits (u i) (v i) (p i) (q i) (hp i) (hq i) t ht
    have hFields :=
      the_same_uniform_affine_field_limits_identify_every_ordered_relative_gauge_limit_on_a_smaller_window
        (F i) (O i) (τ i) (b₀ i) (b i ∘ t)
        hF hInv ho hBall hSource hτ hb₀
        (v i ∘ t) q' (fun n j => hv i (t n) j) hq'
        (a i ∘ t) (u i ∘ t) p' (fun n k => hu i (t n) k) hp'
    obtain ⟨r, L, hr, hL, hUnitary, hRows, hLimit⟩ :=
      hFields.2 (K i) (hKO i) (h i ∘ t) hCompact
        (fun n x => hSU i (t n) x) (fun n => hWeak i (t n))
    refine ⟨r, L, hr, hL, ?_, ?_⟩
    · intro n k x
      exact hRows n k x
    · intro hStrict
      obtain ⟨ep, eq⟩ := hSame hStrict
      rw [ep, eq] at hLimit
      exact ⟨hUnitary, hLimit⟩
  obtain ⟨r, L, hr, hAll⟩ :=
    one_common_refinement_keeps_the_literal_relative_rows_at_every_index_and_their_ordered_limits
      K h R ordered limiting supply s hs
  refine ⟨r, L, hr, ?_⟩
  intro i
  obtain ⟨hWindow, hRows, hUnitary, hLimit⟩ := hAll i
  exact ⟨hWindow, hUnitary, hRows, hLimit⟩

end KnotHolonomy.ProofExecution20261113.OriginalCountablyManyAffineOverlapsReadTheirActualOrderedGaugeLimits

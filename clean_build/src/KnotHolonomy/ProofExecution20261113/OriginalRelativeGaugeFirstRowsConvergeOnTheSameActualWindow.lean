import KnotHolonomy.ProofExecution20261113.OriginalBoundedRelativeGaugeRowsHaveOneActualUniformValueLimit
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
open OriginalBoundedRelativeGaugeRowsHaveOneActualUniformValueLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeFirstRowsConvergeOnTheSameActualWindow

variable {K : Set E4}

-- The same linear map is used both for continuity on K and the norm estimate
-- comparing two different stages. No bound on a representative off its support
-- enters the construction.
private theorem readContinuous : Continuous (matrixRead : V → Matrix2) := by
  obtain ⟨T, _, hT, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have eq : matrixRead = (fun v => T v) := funext fun v => (hT v).symm
  rw [eq]
  exact T.continuous

private def fieldMatrix [CompactSpace K] (u : K →ᵇ V) : K →ᵇ Matrix2 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => matrixRead (u x), readContinuous.comp u.continuous⟩

private theorem fieldMatrixLimit [CompactSpace K]
    (u : ℕ → (K →ᵇ V)) (p : K →ᵇ V)
    (hu : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun n => fieldMatrix (u n)) atTop (𝓝 (fieldMatrix p)) := by
  obtain ⟨T, _, hT, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hEval (f : K →ᵇ V) (x : K) : fieldMatrix f x = T (f x) :=
    (hT (f x)).symm
  have bound (n : ℕ) :
      dist (fieldMatrix (u n)) (fieldMatrix p) ≤ ‖T‖ * dist (u n) p := by
    apply (BoundedContinuousFunction.dist_le
      (mul_nonneg (norm_nonneg T) dist_nonneg)).2
    intro x
    rw [hEval, hEval, dist_eq_norm, ← map_sub]
    have hx : ‖u n x - p x‖ ≤ dist (u n) p := by
      rw [dist_eq_norm]
      exact (u n - p).norm_coe_le_norm x
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T))
  have hdist : Tendsto (fun n => dist (u n) p) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu
  have hbound : Tendsto (fun n => ‖T‖ * dist (u n) p) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := ‖T‖)).mul hdist
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) bound hbound)

-- Use the chart multiplication constant explicitly. The matrix norm here
-- is the entrywise one, and both factors move along the chosen subsequence.
private def orderedProduct [CompactSpace K] (f g : K →ᵇ Matrix2) : K →ᵇ Matrix2 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x * g x, f.continuous.mul g.continuous⟩

private theorem orderedProductLimit [CompactSpace K]
    (f g : ℕ → (K →ᵇ Matrix2)) (F G : K →ᵇ Matrix2)
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => orderedProduct (f n) (g n)) atTop
      (𝓝 (orderedProduct F G)) := by
  obtain ⟨_, C, hC, _, hMul⟩ :=
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  let a (n : ℕ) := C * dist (f n) F * ‖g n‖
  let b (n : ℕ) := C * ‖F‖ * dist (g n) G
  have ha (n : ℕ) (x : K) : ‖(f n x - F x) * g n x‖ ≤ a n := by
    have hfx : ‖f n x - F x‖ ≤ dist (f n) F := by
      rw [dist_eq_norm]
      exact (f n - F).norm_coe_le_norm x
    calc
      _ ≤ C * ‖f n x - F x‖ * ‖g n x‖ := hMul _ _
      _ ≤ a n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfx hC.le)
          ((g n).norm_coe_le_norm x) (norm_nonneg _) (mul_nonneg hC.le dist_nonneg)
  have hb (n : ℕ) (x : K) : ‖F x * (g n x - G x)‖ ≤ b n := by
    have hgx : ‖g n x - G x‖ ≤ dist (g n) G := by
      rw [dist_eq_norm]
      exact (g n - G).norm_coe_le_norm x
    calc
      _ ≤ C * ‖F x‖ * ‖g n x - G x‖ := hMul _ _
      _ ≤ b n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) hC.le)
          hgx (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg F))
  have bound (n : ℕ) :
      dist (orderedProduct (f n) (g n)) (orderedProduct F G) ≤ a n + b n := by
    have hpos : 0 ≤ a n + b n := by
      unfold a b
      positivity
    apply (BoundedContinuousFunction.dist_le hpos).2
    intro x
    rw [dist_eq_norm]
    change ‖f n x * g n x - F x * G x‖ ≤ a n + b n
    have splitProduct :
        f n x * g n x - F x * G x =
          (f n x - F x) * g n x + F x * (g n x - G x) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [splitProduct]
    exact (norm_add_le _ _).trans (add_le_add (ha n x) (hb n x))
  have hdf : Tendsto (fun n => dist (f n) F) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hf
  have hdg : Tendsto (fun n => dist (g n) G) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hg
  have hla : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := C)).mul hdf).mul hg.norm
  have hlb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using
      (tendsto_const_nhds (x := C * ‖F‖)).mul hdg
  have hsum : Tendsto (fun n => a n + b n) atTop (𝓝 0) := by
    simpa only [add_zero] using hla.add hlb
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) bound hsum)

private def orderedRow [CompactSpace K]
    (H : K →ᵇ Matrix2) (u v : K →ᵇ V) : K →ᵇ Matrix2 :=
  orderedProduct H (fieldMatrix v) - orderedProduct (fieldMatrix u) H

private theorem orderedRowLimit [CompactSpace K]
    (H : ℕ → (K →ᵇ Matrix2)) (u v : ℕ → (K →ᵇ V))
    (L : K →ᵇ Matrix2) (p q : K →ᵇ V)
    (hH : Tendsto H atTop (𝓝 L))
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 q)) :
    Tendsto (fun n => orderedRow (H n) (u n) (v n)) atTop
      (𝓝 (orderedRow L p q)) := by
  have hReadU := fieldMatrixLimit u p hu
  have hReadV := fieldMatrixLimit v q hv
  have hLeft : Tendsto (fun n => orderedProduct (H n) (fieldMatrix (v n)))
      atTop (𝓝 (orderedProduct L (fieldMatrix q))) :=
    orderedProductLimit H (fun n => fieldMatrix (v n))
      L (fieldMatrix q) hH hReadV
  have hRight : Tendsto (fun n => orderedProduct (fieldMatrix (u n)) (H n))
      atTop (𝓝 (orderedProduct (fieldMatrix p) L)) :=
    orderedProductLimit (fun n => fieldMatrix (u n)) H
      (fieldMatrix p) L hReadU hH
  exact hLeft.sub hRight

private theorem orderedRowRep [CompactSpace K]
    (h : E4 → Matrix2) (a b : Fin 4 → E4 → V) (i : Fin 4)
    (H : K →ᵇ Matrix2) (u v : K →ᵇ V)
    (hH : MatrixRep K h H)
    (hFields : ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ hx : x ∈ K, u ⟨x,hx⟩ = a i x ∧ v ⟨x,hx⟩ = b i x) :
    MatrixRep K (overlapRelativeRow h a b i) (orderedRow H u v) := by
  unfold MatrixRep at hH ⊢
  filter_upwards [hH, hFields] with x hGauge hData
  intro hx
  obtain ⟨hu, hv⟩ := hData hx
  change H ⟨x,hx⟩ * matrixRead (v ⟨x,hx⟩) -
      matrixRead (u ⟨x,hx⟩) * H ⟨x,hx⟩ =
    h x * matrixRead (b i x) - matrixRead (a i x) * h x
  rw [hGauge hx, hu, hv]

theorem the_same_relative_equation_and_field_limits_give_the_actual_ordered_first_window_limit_and_its_unitary_value :
  ∀ (O K : Set E4) (h : ℕ → E4 → Matrix2)
    (a b : ℕ → Fin 4 → E4 → V) (M : ℝ),
    let ν := (volume : Measure E4).restrict O
    let P := fun n => overlapRelativeRow (h n) (a n) (b n)
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O → 0 ≤ M →
    (∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, MemLp (h n) ⊤ ν ∧
      ∀ i, MemLp (P n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (P n i) i) →
    (∀ n, ∀ᵐ x ∂ν, ∀ i, ‖a n i x‖ ≤ M ∧ ‖b n i x‖ ≤ M) →
    ∀ (u v : ℕ → Fin 4 → (K →ᵇ V)) (p q : Fin 4 → (K →ᵇ V)),
      (∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict K,
        ∀ hx : x ∈ K, u n i ⟨x,hx⟩ = a n i x ∧ v n i ⟨x,hx⟩ = b n i x) →
      (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i)) ∧
        Tendsto (fun n => v n i) atTop (𝓝 (q i))) →
      ∃ (s : ℕ → ℕ) (L : OverlapWindowLimit K),
        StrictMono s ∧ OverlapWindowLimitOf (h ∘ s) (P ∘ s) L ∧
        (∀ x ∈ interior K, onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ n i x, L.firstRep n i x =
          L.rep n x * matrixRead (v (s n) i x) - matrixRead (u (s n) i x) * L.rep n x) ∧
        ∀ i x, L.firstValue i x =
          L.value x * matrixRead (q i x) - matrixRead (p i x) * L.value x := by
  intro O K h a b M ν P hO hOB hK hKO hM hUnit hRows hBound
  intro u v p q hData hFieldLimit
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨_, H, s, l, hs, hRep, hLimit, hHolder⟩ :=
    the_actual_relative_equation_already_gives_uniform_compactness_of_the_same_gauge_values
      O K h a b M hO hOB hK hKO hM hUnit hRows hBound
  -- Only the value extraction chooses a subsequence. The two field limits
  -- are pulled back to that index before forming either ordered product.
  let L : OverlapWindowLimit K := {
    rep := fun n => H (s n)
    firstRep := fun n i => orderedRow (H (s n)) (u (s n) i) (v (s n) i)
    value := l
    firstValue := fun i => orderedRow l (p i) (q i) }
  have hValueRep (n : ℕ) : MatrixRep K ((h ∘ s) n) (L.rep n) :=
    hRep (s n)
  have hFirstRep (n : ℕ) (i : Fin 4) :
      MatrixRep K ((P ∘ s) n i) (L.firstRep n i) :=
    orderedRowRep (h (s n)) (a (s n)) (b (s n)) i
      (H (s n)) (u (s n) i) (v (s n) i) (hRep (s n)) (hData (s n) i)
  have hValueLimit : Tendsto L.rep atTop (𝓝 L.value) := hLimit
  have hFirstLimit (i : Fin 4) :
      Tendsto (fun n => L.firstRep n i) atTop (𝓝 (L.firstValue i)) := by
    have hu : Tendsto (fun n => u (s n) i) atTop (𝓝 (p i)) :=
      (hFieldLimit i).1.comp hs.tendsto_atTop
    have hv : Tendsto (fun n => v (s n) i) atTop (𝓝 (q i)) :=
      (hFieldLimit i).2.comp hs.tendsto_atTop
    exact orderedRowLimit L.rep (fun n => u (s n) i) (fun n => v (s n) i)
      L.value (p i) (q i) hValueLimit hu hv
  -- Apply the window theorem to the original ambient functions with their
  -- actual representatives. In particular the first L6 limit is the ambient
  -- extension of the same ordered product appearing in the pointwise law.
  let κ := (volume : Measure E4).restrict K
  have hValueLp :
      (∀ n, MemLp ((h ∘ s) n) 6 κ) ∧
      MemLp (onAmbient L.value) 6 κ ∧
      Tendsto (fun n =>
        eLpNorm (fun x => (h ∘ s) n x - onAmbient L.value x) 6 κ)
        atTop (𝓝 0) :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6
      K hK (h ∘ s) L.rep L.value hValueRep hValueLimit
  have hFirstLp (i : Fin 4) :
      (∀ n, MemLp ((P ∘ s) n i) 6 κ) ∧
      MemLp (onAmbient (L.firstValue i)) 6 κ ∧
      Tendsto (fun n =>
        eLpNorm (fun x => (P ∘ s) n i x - onAmbient (L.firstValue i) x) 6 κ)
        atTop (𝓝 0) :=
    the_same_actual_uniform_overlap_values_converge_in_their_local_l6
      K hK (fun n => (P ∘ s) n i)
      (fun n => L.firstRep n i) (L.firstValue i)
      (fun n => hFirstRep n i) (hFirstLimit i)
  have hWindow : OverlapWindowLimitOf (h ∘ s) (P ∘ s) L := by
    refine ⟨hValueRep, hFirstRep, hValueLimit, hFirstLimit, ?_,
      hValueLp.1, ?_, hValueLp.2.1, ?_, hValueLp.2.2, ?_⟩
    · intro β ε hβ hβ' hε
      exact hHolder β ε hβ hβ' hε
    · intro n i
      exact (hFirstLp i).1 n
    · intro i
      exact (hFirstLp i).2.1
    · intro i
      exact (hFirstLp i).2.2
  -- Use interior K here: equality of representatives almost everywhere
  -- need not control a point in an isolated component of the boundary.
  have hStage (n : ℕ) (x : E4) (_ : x ∈ interior K) :
      (h ∘ s) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    hUnit (s n) x
  have hUnitLimit : ∀ x ∈ interior K,
      onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    the_same_actual_overlap_window_limit_keeps_its_same_special_unitary_values
      K (interior K) hK isOpen_interior interior_subset
      (h ∘ s) (P ∘ s) L hWindow hStage
  have hStageEquation (n : ℕ) (i : Fin 4) (x : K) :
      L.firstRep n i x =
        L.rep n x * matrixRead (v (s n) i x) -
          matrixRead (u (s n) i x) * L.rep n x := by
    rfl
  have hLimitEquation (i : Fin 4) (x : K) :
      L.firstValue i x =
        L.value x * matrixRead (q i x) - matrixRead (p i x) * L.value x := by
    rfl
  exact ⟨s, L, hs, hWindow, hUnitLimit, hStageEquation, hLimitEquation⟩

end KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeFirstRowsConvergeOnTheSameActualWindow

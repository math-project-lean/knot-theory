import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactDilationHasItsActualPhysicalGaugeLimit

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (V FirstJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Sphere σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows matrixRead actualAd curvatureRow)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualWeakLimitIsItsPhysicalGaugeCovector : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Y : Submodule ℝ (Jet Matrix2)), (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∀ (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ), actualTraceGraph X tr →
    ∀ (G : Y) (U : E4 → SU2) (A : Fin 4 → E4 → V) (b : Fin 4 → X),
      ((fun x : E4 => G.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
      (∀ i, ContDiff ℝ ∞ (A i)) →
      (∀ i, (fun x : E4 => G.val.2.1 i x) =ᵐ[μ] fun x =>
        (U x : Matrix2) * matrixRead (A i x) - matrixRead ((b i).val.1 x) * (U x : Matrix2)) →
      ∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x)
        (fun k i => fderiv ℝ (A i) x (S4StereographicMetric.basis k))
        (fun i => G.val.2.1 i x) (fun k i => G.val.2.2 i k x)
        (fun i => (b i).val.1 x) (fun k i => (b i).val.2 k x)

def ExpectedActualCompactDilationHasItsPhysicalGaugeLimit : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (Y : Submodule ℝ (Jet Matrix2)), (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∀ (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ), actualTraceGraph X tr →
    ∀ (A : Fin 4 → E4 → V) (t : ℕ → Icc (0 : ℝ) 1) (r : Icc (0 : ℝ) 1)
      (G : ℕ → Y) (U : ℕ → E4 → SU2) (a : ℕ → Fin 4 → X)
      (a₄ : ℕ → Fin 4 → Lp V 4 μ) (a₁₂ : ℕ → Fin 4 → Lp V 12 μ) (N : ℝ),
      (∀ i, ContDiff ℝ ∞ (A i)) → Tendsto (fun n => (t n : ℝ)) atTop (𝓝 (r : ℝ)) →
      0 ≤ N → (∀ n, ‖a n‖ ≤ N ∧ ‖a₄ n‖ ≤ N ∧ ‖a₁₂ n‖ ≤ N) →
      (∀ n, (fun x : E4 => (G n).val.1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) →
      (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) →
      (∀ n i, (fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) →
      (∀ n, ∀ᵐ x ∂μ, actualGaugeRows (U n x)
        (fun i => dilatedConnection (t n) A i x)
        (fun k i => direction (dilatedConnection (t n) A i) k x)
        (fun i => (G n).val.2.1 i x) (fun k i => (G n).val.2.2 i k x)
        (fun i => (a n i).val.1 x) (fun k i => (a n i).val.2 k x)) →
      ∃ (s : ℕ → ℕ) (Glim : Y) (Ulim : E4 → SU2)
        (F : C(Closed, Matrix2)) (fn : ℕ → C(Closed, Matrix2))
        (b : Fin 4 → X) (b₄ : Fin 4 → Lp V 4 μ),
        StrictMono s ∧ Tendsto (fun n => (t (s n) : ℝ)) atTop (𝓝 (r : ℝ)) ∧ Measurable Ulim ∧
        ((fun x : E4 => Glim.val.1 x) =ᵐ[μ] fun x => (Ulim x : Matrix2)) ∧
        (∀ x : Closed, (Ulim x : Matrix2) = F x) ∧
        (∀ n, readClosed (fn n) =ᵐ[μ] fun x => (G n).val.1 x) ∧
        Tendsto (fun n => fn (s n)) atTop (𝓝 F) ∧
        Tendsto (fun n => (G (s n)).val.1) atTop (𝓝 Glim.val.1) ∧
        Tendsto (fun n => (G (s n)).val.2.1) atTop (𝓝 Glim.val.2.1) ∧
        (∀ i, Tendsto (fun n => (a (s n) i).val.1) atTop (𝓝 (b i).val.1)) ∧
        (∀ i, (fun x : E4 => b₄ i x) =ᵐ[μ] fun x => (b i).val.1 x) ∧
        Tendsto (fun n => a₄ (s n)) atTop (𝓝 b₄) ∧
        (∀ᵐ x ∂μ, actualGaugeRows (Ulim x)
          (fun i => dilatedConnection r A i x)
          (fun k i => direction (dilatedConnection r A i) k x)
          (fun i => Glim.val.2.1 i x) (fun k i => Glim.val.2.2 i k x)
          (fun i => (b i).val.1 x) (fun k i => (b i).val.2 k x)) ∧
        ∀ i j, (fun x => curvatureRow (fun k => (b k).val.1 x)
            (fun k k' => (b k').val.2 k x) i j) =ᵐ[μ]
          fun x => actualAd (Ulim x) (curvatureRow (fun k => dilatedConnection r A k x)
            (fun k k' => direction (dilatedConnection r A k') k x) i j)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weak)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows
  (the_same_actual_weak_gauge_has_its_actual_transformed_rows)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (mapL3 the_same_actual_first_weak_row_has_unique_derivative)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (transformedValue the_original_adjoint_rows_read_the_same_unitary_matrix
    the_same_actual_gauge_jet_has_its_conjugate_curvature)
open OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
  (the_same_smooth_dilation_gauge_family_has_its_joint_strong_limits)
open OriginalSmoothDilationGaugesHaveTheirActualStrongFirstJets
  (the_same_actual_dilation_has_strong_first_matrix_rows)
open OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
  (HilbertCoordinates the_same_actual_physical_first_and_second_graphs_keep_one_weak_limit)
open OriginalCriticalUnitBallJetsHaveTheirActualWeakLimits (L2)

open private matrix_inverse_right from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem the_same_limit_values_are_the_actual_gauge_transformed_weak_covector :
    ExpectedActualWeakLimitIsItsPhysicalGaugeCovector := by
  intro Y hY X tr hX G U A b hU hA hP
  obtain ⟨a, ha⟩ := the_same_actual_weak_gauge_has_its_actual_transformed_rows Y hY X tr hX G U A hU hA
  have hEq : a = b := by
    funext i
    have hv : (a i).val.1 = (b i).val.1 := by
      apply Lp.ext
      filter_upwards [ha, hP i] with x hx hp
      have hRead := hx.2.1 i
      change matrixRead ((a i).val.1 x) = transformedValue (U x) (A i x) (G.val.2.1 i x) at hRead
      rw [transformedValue] at hRead
      change G.val.2.1 i x =
        (U x : Matrix2) * matrixRead (A i x) - matrixRead ((b i).val.1 x) * (U x : Matrix2) at hp
      rw [hp, sub_mul, sub_sub_cancel, mul_assoc, matrix_inverse_right, mul_one] at hRead
      exact the_original_adjoint_rows_read_the_same_unitary_matrix.1 hRead
    have hAW : (a i).val ∈ (X : Set FirstJet) := (a i).property
    have hBW : (b i).val ∈ (X : Set FirstJet) := (b i).property
    rw [hX.1] at hAW hBW
    apply Subtype.ext
    refine Prod.ext hv ?_
    funext k
    have hwa : weak (a i).val.1 ((a i).val.2 k) k :=
      fun ψ hψ hC hS => hAW ψ hψ hC hS k
    have hwb : weak (b i).val.1 ((b i).val.2 k) k :=
      fun ψ hψ hC hS => hBW ψ hψ hC hS k
    rw [← hv] at hwb
    exact the_same_actual_first_weak_row_has_unique_derivative _ _ _ _ _ hwa hwb
  simpa only [hEq] using ha

private theorem joint_physical_weak_rows
    (A : Fin 4 → E4 → V) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (t : ℕ → Icc (0 : ℝ) 1) (r : ℝ) (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r))
    (G : ℕ → Jet Matrix2) (U : ℕ → E4 → SU2)
    (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
    (a₁₂ : ℕ → Fin 4 → Lp V 12 μ) (N : ℝ)
    (hN : 0 ≤ N) (hBounds : ∀ n, ‖a n‖ ≤ N ∧ ‖a₄ n‖ ≤ N ∧ ‖a₁₂ n‖ ≤ N)
    (hG : ∀ n, weakJet (G n)) (ha : ∀ n i k, weak ((a n i).1) ((a n i).2 k) k)
    (hU : ∀ n, (fun x : E4 => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2))
    (h₄ : ∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x)
    (h₁₂ : ∀ n i, (fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).1 x)
    (hRows : ∀ n, ∀ᵐ x ∂μ, actualGaugeRows (U n x)
      (fun i => dilatedConnection (t n) A i x)
      (fun k i => direction (dilatedConnection (t n) A i) k x)
      (fun i => (G n).2.1 i x) (fun k i => (G n).2.2 i k x)
      (fun i => (a n i).1 x) (fun k i => (a n i).2 k x)) :
    ∃ (s : ℕ → ℕ) (Ulim : E4 → SU2) (F : C(Closed, Matrix2)) (f : ℕ → C(Closed, Matrix2))
      (v₃ : Fin 4 → Lp V 3 μ) (v₄ : Fin 4 → Lp V 4 μ)
      (u₃ : Lp Matrix2 3 μ) (P₃ : Fin 4 → Lp Matrix2 3 μ)
      (P₄ : ℕ → Fin 4 → Lp Matrix2 4 μ) (Q₄ : Fin 4 → Lp Matrix2 4 μ),
      StrictMono s ∧ Tendsto (fun n => (t (s n) : ℝ)) atTop (𝓝 r) ∧ Measurable Ulim ∧
      (∀ x : Closed, (Ulim x : Matrix2) = F x) ∧
      (∀ n, readClosed (f n) =ᵐ[μ] fun x => (U n x : Matrix2)) ∧
      Tendsto (fun n => f (s n)) atTop (𝓝 F) ∧
      (∀ i, (fun x : E4 => v₃ i x) =ᵐ[μ] fun x => v₄ i x) ∧
      Tendsto (fun n i => (a (s n) i).1) atTop (𝓝 v₃) ∧
      Tendsto (fun n => a₄ (s n)) atTop (𝓝 v₄) ∧
      ((fun x : E4 => u₃ x) =ᵐ[μ] fun x => (Ulim x : Matrix2)) ∧
      Tendsto (fun n => (G (s n)).1) atTop (𝓝 u₃) ∧
      (∀ i, (fun x : E4 => P₃ i x) =ᵐ[μ] fun x =>
        (Ulim x : Matrix2) * matrixRead (dilatedConnection r A i x) -
          matrixRead (v₃ i x) * (Ulim x : Matrix2)) ∧
      (∀ n i, (fun x : E4 => P₄ n i x) =ᵐ[μ] fun x => (G (s n)).2.1 i x) ∧
      (∀ i, (fun x : E4 => P₃ i x) =ᵐ[μ] fun x => Q₄ i x) ∧
      Tendsto (fun n => (G (s n)).2.1) atTop (𝓝 P₃) ∧ Tendsto P₄ atTop (𝓝 Q₄) ∧
      ∃ (e : V ≃L[ℝ] HilbertCoordinates V) (fmat : Matrix2 ≃L[ℝ] HilbertCoordinates Matrix2)
        (J : Lp (HilbertCoordinates V) 3 μ →L[ℝ] L2 (HilbertCoordinates V))
        (K : Lp (HilbertCoordinates Matrix2) 3 μ →L[ℝ] L2 (HilbertCoordinates Matrix2))
        (l : Filter ℕ) (B : Fin 4 → Fin 4 → Lp V 3 μ)
        (Q : Fin 4 → Fin 4 → Lp Matrix2 3 μ) (M : ℝ),
        l.NeBot ∧ l ≤ atTop ∧
        (∀ i k, weak (v₃ i) (B i k) k) ∧ weakJet (u₃, P₃, Q) ∧
        (∀ i k, ‖B i k‖ ≤ M ∧ ‖Q i k‖ ≤ M) ∧
        (∀ i k (ψ : L2 (HilbertCoordinates V)),
          Tendsto (fun n => inner ℝ ψ (J (mapL3 (e : V →L[ℝ] HilbertCoordinates V) ((a (s n) i).2 k)))) l
            (𝓝 (inner ℝ ψ (J (mapL3 (e : V →L[ℝ] HilbertCoordinates V) (B i k)))))) ∧
        ∀ i k (ψ : L2 (HilbertCoordinates Matrix2)),
          Tendsto (fun n => inner ℝ ψ (K (mapL3 (fmat : Matrix2 →L[ℝ] HilbertCoordinates Matrix2)
            ((G (s n)).2.2 i k)))) l
            (𝓝 (inner ℝ ψ (K (mapL3 (fmat : Matrix2 →L[ℝ] HilbertCoordinates Matrix2) (Q i k))))) := by
  obtain ⟨C₀, M₀, _, _, hCompact⟩ :=
    the_same_smooth_dilation_gauge_family_has_its_joint_strong_limits A hA
  obtain ⟨_, f, F, Ulim, v₃, v₄, s, hs, _, hPG, hf, _, hF, hUlim, hUlimF, hUlimAE,
    hvRead, hv₃, hv₄⟩ := hCompact t G U a a₄ a₁₂ N hN hBounds hG ha hU h₄ h₁₂ hRows
  have hfs : ∀ n, readClosed (f n) =ᵐ[μ] fun x => (U n x : Matrix2) :=
    fun n => (hf n).trans (hU n)
  have hts : Tendsto (fun n => (t (s n) : ℝ)) atTop (𝓝 r) := ht.comp hs.tendsto_atTop
  obtain ⟨u₃, P₃, P₄, Q₄, hu, huConv, hP₃, hP₄, hQ₄, hP₃Conv, hP₄Conv⟩ :=
    the_same_actual_dilation_has_strong_first_matrix_rows (fun n => t (s n)) r A
      (fun n => G (s n)) (fun n => U (s n)) Ulim (fun n => f (s n)) F
      (fun n => a (s n)) (fun n => a₄ (s n)) v₃ v₄
      hts hA hF (fun n => hfs (s n)) hUlimAE (fun n => hU (s n)) hv₃ hv₄
      (fun n i => h₄ (s n) i) hvRead (fun n => hRows (s n))
  let N' : ℝ := max N (C₀ * (1 + (M₀ + N) * (1 + M₀ + N) + N))
  have hN' : 0 ≤ N' := hN.trans (le_max_left _ _)
  have hCov : ∀ n i k, ‖(a (s n) i).2 k‖ ≤ N' := by
    intro n i k
    exact (norm_le_pi_norm (a (s n) i).2 k).trans ((norm_snd_le _).trans
      ((norm_le_pi_norm (a (s n)) i).trans ((hBounds (s n)).1.trans (le_max_left _ _))))
  have hMat : ∀ n i k, ‖(G (s n)).2.2 i k‖ ≤ N' := by
    intro n i k
    exact (norm_le_pi_norm ((G (s n)).2.2 i) k).trans
      ((norm_le_pi_norm ((G (s n)).2.2) i).trans
        ((norm_snd_le ((G (s n)).2)).trans
          ((norm_snd_le (G (s n))).trans ((hPG (s n)).2.trans (le_max_right _ _)))))
  obtain ⟨e, fm, J, K, C, _, _, _, hLimit⟩ :=
    the_same_actual_physical_first_and_second_graphs_keep_one_weak_limit V Matrix2
  obtain ⟨l, B, Q, hl, hsub, hB, hQ, hBnorm, hQnorm, hBconv, hQconv⟩ :=
    hLimit (fun n i => (a (s n) i).1) v₃ (fun n i k => (a (s n) i).2 k)
      (fun n => G (s n)) u₃ P₃ N' (fun n => ha (s n)) (fun n => hG (s n))
      (fun i => tendsto_pi_nhds.1 hv₃ i) huConv (fun i => tendsto_pi_nhds.1 hP₃Conv i)
      hN' hCov hMat
  exact ⟨s, Ulim, F, f, v₃, v₄, u₃, P₃, P₄, Q₄, hs, hts, hUlim, hUlimF, hfs, hF,
    hvRead, hv₃, hv₄, hu, huConv, hP₃, hP₄, hQ₄, hP₃Conv, hP₄Conv,
    e, fm, J, K, l, B, Q, C * N', hl, hsub, hB, hQ,
    fun i k => ⟨hBnorm i k, hQnorm i k⟩, hBconv, hQconv⟩

theorem the_same_compact_dilation_has_its_actual_physical_gauge_limit :
    ExpectedActualCompactDilationHasItsPhysicalGaugeLimit := by
  intro Y hY X tr hX A t r G U a a₄ a₁₂ N hA ht hN hBounds hU h₄ h₁₂ hRows
  have hWeakG (n : ℕ) : weakJet (G n).val := by
    have h : (G n).val ∈ (Y : Set (Jet Matrix2)) := (G n).property
    rwa [hY] at h
  have hWeakA (n : ℕ) (i k : Fin 4) : weak (a n i).val.1 ((a n i).val.2 k) k := by
    have h : (a n i).val ∈ (X : Set FirstJet) := (a n i).property
    rw [hX.1] at h
    exact fun ψ hψ hC hS => h ψ hψ hC hS k
  have hRawBounds (n : ℕ) : ‖fun i => (a n i).val‖ ≤ N ∧
      ‖a₄ n‖ ≤ N ∧ ‖a₁₂ n‖ ≤ N :=
    ⟨(pi_norm_le_iff_of_nonneg hN).2 fun i =>
      (norm_le_pi_norm (a n) i).trans (hBounds n).1, (hBounds n).2⟩
  obtain ⟨s, Ulim, F, fn, v₃, v₄, u₃, P₃, _, _, hs, hts, hUlim, hF, hfn,
    hfnlim, hvRead, hv₃, hv₄, huRead, hu, hP₃, _, _, hP, _, _, _, _, _, _, B, Q, _,
    _, _, hB, hQ, _, _, _⟩ :=
    joint_physical_weak_rows A hA t (r : ℝ) ht (fun n => (G n).val) U
      (fun n i => (a n i).val) a₄ a₁₂ N hN hRawBounds hWeakG hWeakA hU h₄ h₁₂ hRows
  let Glim : Y := ⟨(u₃, P₃, Q), by
    change (u₃, P₃, Q) ∈ (Y : Set (Jet Matrix2))
    rw [hY]
    exact hQ⟩
  let b (i : Fin 4) : X := ⟨(v₃ i, B i), by
    change (v₃ i, B i) ∈ (X : Set FirstJet)
    rw [hX.1]
    intro ψ hψ hC hS k
    exact hB i k ψ hψ hC hS⟩
  have hAr (i : Fin 4) : ContDiff ℝ ∞ (dilatedConnection r A i) := by
    change ContDiff ℝ ∞ (fun x : E4 => (r : ℝ) • A i ((r : ℝ) • x))
    exact ((hA i).comp (contDiff_id.const_smul _)).const_smul _
  have hActual := the_same_limit_values_are_the_actual_gauge_transformed_weak_covector
    Y hY X tr hX Glim Ulim (dilatedConnection r A) b huRead hAr hP₃
  refine ⟨s, Glim, Ulim, F, fn, b, v₄, hs, hts, hUlim, huRead, hF,
    fun n => (hfn n).trans (hU n).symm, hfnlim, hu, hP, tendsto_pi_nhds.1 hv₃,
    fun i => (hvRead i).symm, hv₄, hActual, ?_⟩
  intro i j
  filter_upwards [hActual] with x hx
  exact the_same_actual_gauge_jet_has_its_conjugate_curvature
    (Ulim x) (fun k => dilatedConnection r A k x)
    (fun k k' => direction (dilatedConnection r A k') k x)
    (fun k => Glim.val.2.1 k x) (fun k k' => Glim.val.2.2 k' k x)
    (fun k => (b k).val.1 x) (fun k k' => (b k').val.2 k x) hx i j

end KnotHolonomy.ProofExecution20261113.OriginalCompactDilationHasItsActualPhysicalGaugeLimit

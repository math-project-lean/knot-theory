import KnotHolonomy.ProofExecution20261113.OriginalSmallEnergyH1ConnectionHasItsActualCoulombGauge
import KnotHolonomy.ProofExecution20261113.SameFundamentalCyclicCocycleLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff Matrix Matrix.Norms.Elementwise Convolution Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

universe u v

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)

def overlapWeakDerivative (O : Set E4) (f D : E4 → Matrix2) (i : Fin 4) : Prop :=
  ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x => ‖φ x • D x‖) (volume.restrict O) ∧
    Integrable (fun x => ‖direction φ i x • f x‖) (volume.restrict O) ∧
    (∫ x, φ x • D x ∂(volume.restrict O)) = -(∫ x, direction φ i x • f x ∂(volume.restrict O))

def overlapGaugeValue (U W : E4 → SU2) (x : E4) : Matrix2 :=
  ((U x * (W x)⁻¹ : SU2) : Matrix2)

def overlapGaugeProductRow (U W : E4 → SU2) (P Q : Fin 4 → E4 → Matrix2)
    (i : Fin 4) (x : E4) : Matrix2 :=
  P i x * (↑((W x)⁻¹ : SU2) : Matrix2) + (U x : Matrix2) * star (Q i x)

def overlapRelativeRow (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (i : Fin 4) (x : E4) : Matrix2 :=
  h x * matrixRead (b i x) - matrixRead (a i x) * h x

def overlapRelativeSecondRow (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V) (j i : Fin 4) (x : E4) : Matrix2 :=
  overlapRelativeRow h a b j x * matrixRead (b i x) + h x * matrixRead (K j i x) -
    matrixRead (J j i x) * h x - matrixRead (a i x) * overlapRelativeRow h a b j x

def overlapRelativeW26 (O : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V) : Prop :=
  let ν : Measure E4 := volume.restrict O
  MemLp h 6 ν ∧
  (∀ i, MemLp (overlapRelativeRow h a b i) 6 ν ∧
    overlapWeakDerivative O h (overlapRelativeRow h a b i) i) ∧
  ∀ j i, MemLp (overlapRelativeSecondRow h a b J K j i) 6 ν ∧
    overlapWeakDerivative O (overlapRelativeRow h a b i) (overlapRelativeSecondRow h a b J K j i) j

def overlapDeckValue {I : Type u} {Γ : Type v} [Group Γ] [MulAction Γ E4] [MulAction Γ I]
    (U : I → E4 → SU2) (T : Γ → E4 → SU2) (g : Γ) (i : I) (x : E4) : Matrix2 :=
  ((U (g • i) (g • x) * T g x * (U i x)⁻¹ : SU2) : Matrix2)

def literalOverlapLaws {I : Type u} {Γ : Type v} [Group Γ] [MulAction Γ E4] [MulAction Γ I]
    (O : I → Set E4) (h : I → I → E4 → Matrix2) (k : Γ → I → E4 → Matrix2) : Prop :=
  (∀ i j x, x ∈ O i → x ∈ O j → h i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
  (∀ g i x, x ∈ O i → k g i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
  (∀ i x, x ∈ O i → h i i x = 1) ∧
  (∀ i j l x, x ∈ O i → x ∈ O j → x ∈ O l → h i j x * h j l x = h i l x) ∧
  (∀ i x, x ∈ O i → k (1 : Γ) i x = 1) ∧
  (∀ g d i x, x ∈ O i → k (g * d) i x = k g (d • i) (d • x) * k d i x) ∧
  (∀ g i j x, x ∈ O i → x ∈ O j → k g i x * h i j x = h (g • i) (g • j) (g • x) * k g j x)

def ExpectedActualWeakGaugesRestrictToTheirOriginalOverlap : Prop :=
  ∀ (O : Set E4) (G : GaugeSecondJet) (U : E4 → SU2),
    IsOpen O → O ⊆ Ball → weakMatrixSecond G →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    let ν : Measure E4 := volume.restrict O
    MemLp (fun x => (U x : Matrix2)) ⊤ ν ∧
    ∀ i, MemLp (fun x => G.2.1 i x) 2 ν ∧
      overlapWeakDerivative O (fun x => (U x : Matrix2)) (fun x => G.2.1 i x) i

def ExpectedActualWeakMatrixStarKeepsItsTransposedDerivative : Prop :=
  ∀ (O : Set E4) (f P : E4 → Matrix2) (i : Fin 4),
    overlapWeakDerivative O f P i →
    overlapWeakDerivative O (fun x => star (f x)) (fun x => star (P x)) i

def ExpectedActualBoundedWeakMatrixProductKeepsItsOrderedDerivative : Prop :=
  ∀ (O : Set E4) (p : ℝ≥0∞) (f g P Q : E4 → Matrix2) (i : Fin 4),
    IsOpen O → O ⊆ Ball → (p = 2 ∨ p = 6) →
    let ν : Measure E4 := volume.restrict O
    MemLp f ⊤ ν → MemLp g ⊤ ν → MemLp P p ν → MemLp Q p ν →
    overlapWeakDerivative O f P i → overlapWeakDerivative O g Q i →
    MemLp (fun x => f x * g x) ⊤ ν ∧
    MemLp (fun x => P x * g x + f x * Q x) p ν ∧
    overlapWeakDerivative O (fun x => f x * g x) (fun x => P x * g x + f x * Q x) i

def ExpectedActualRelativeGaugeHasItsOriginalWeakProductRow : Prop :=
  ∀ (O : Set E4) (G H : GaugeSecondJet) (U W : E4 → SU2),
    IsOpen O → O ⊆ Ball → weakMatrixSecond G → weakMatrixSecond H →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ((fun x => H.1 x) =ᵐ[μ] fun x => (W x : Matrix2)) →
    let P := fun i (x : E4) => G.2.1 i x
    let Q := fun i (x : E4) => H.2.1 i x
    MemLp (overlapGaugeValue U W) ⊤ (volume.restrict O) ∧
    ∀ i, MemLp (overlapGaugeProductRow U W P Q i) 2 (volume.restrict O) ∧
      overlapWeakDerivative O (overlapGaugeValue U W) (overlapGaugeProductRow U W P Q i) i

def ExpectedActualGaugeStarRowRecoversItsInverseDerivative : Prop :=
  ∀ (U : SU2) (A a : V) (P : Matrix2),
    P = (U : Matrix2) * matrixRead A - matrixRead a * (U : Matrix2) →
    star P = -((↑(U⁻¹ : SU2) : Matrix2) * P * (↑(U⁻¹ : SU2) : Matrix2))

def ExpectedActualTwoGaugeRowsCancelTheSameOriginalConnection : Prop :=
  ∀ (O : Set E4) (U W : E4 → SU2) (A a b : Fin 4 → E4 → V) (P Q : Fin 4 → E4 → Matrix2),
    (∀ᵐ x ∂(volume.restrict O), ∀ i,
      P i x = (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)) →
    (∀ᵐ x ∂(volume.restrict O), ∀ i,
      Q i x = (W x : Matrix2) * matrixRead (A i x) - matrixRead (b i x) * (W x : Matrix2)) →
    ∀ᵐ x ∂(volume.restrict O), ∀ i,
      overlapGaugeProductRow U W P Q i x = overlapRelativeRow (overlapGaugeValue U W) a b i x

def ExpectedActualRelativeRowsAreItsBoundedWeakFirstJet : Prop :=
  ∀ (O : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V) (D : Fin 4 → E4 → Matrix2),
    IsOpen O → O ⊆ Ball →
    let ν : Measure E4 := volume.restrict O
    MemLp h ⊤ ν → (∀ i, MemLp (a i) ⊤ ν ∧ MemLp (b i) ⊤ ν) →
    (∀ i, overlapWeakDerivative O h (D i) i ∧ D i =ᵐ[ν] overlapRelativeRow h a b i) →
    MemLp h 6 ν ∧
    ∀ i, MemLp (overlapRelativeRow h a b i) ⊤ ν ∧
      MemLp (overlapRelativeRow h a b i) 6 ν ∧
      overlapWeakDerivative O h (overlapRelativeRow h a b i) i

def ExpectedActualRelativeFirstRowDifferentiatesToItsOrderedSecondRow : Prop :=
  ∀ (O : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V),
    IsOpen O → O ⊆ Ball →
    let ν : Measure E4 := volume.restrict O
    MemLp h ⊤ ν →
    (∀ i, MemLp (a i) ⊤ ν ∧ MemLp (b i) ⊤ ν) →
    (∀ i, MemLp (overlapRelativeRow h a b i) 6 ν ∧
      overlapWeakDerivative O h (overlapRelativeRow h a b i) i) →
    (∀ j i, MemLp (J j i) 6 ν ∧ MemLp (K j i) 6 ν ∧
      overlapWeakDerivative O (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j ∧
      overlapWeakDerivative O (fun x => matrixRead (b i x)) (fun x => matrixRead (K j i x)) j) →
    overlapRelativeW26 O h a b J K

def ExpectedActualTwoCoulombGaugesReturnTheirSameRelativeW26 : Prop :=
  ∀ (O : Set E4) (G H : GaugeSecondJet) (U W : E4 → SU2)
    (A a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V),
    IsOpen O → O ⊆ Ball → weakMatrixSecond G → weakMatrixSecond H →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ((fun x => H.1 x) =ᵐ[μ] fun x => (W x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ i, G.2.1 i x =
      (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ i, H.2.1 i x =
      (W x : Matrix2) * matrixRead (A i x) - matrixRead (b i x) * (W x : Matrix2)) →
    let ν : Measure E4 := volume.restrict O
    (∀ i, MemLp (a i) ⊤ ν ∧ MemLp (b i) ⊤ ν) →
    (∀ j i, MemLp (J j i) 6 ν ∧ MemLp (K j i) 6 ν ∧
      overlapWeakDerivative O (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j ∧
      overlapWeakDerivative O (fun x => matrixRead (b i x)) (fun x => matrixRead (K j i x)) j) →
    overlapRelativeW26 O (overlapGaugeValue U W) a b J K

def ExpectedActualRelativeW26ReturnsTheIdenticalSmallerOverlapRows : Prop :=
  ∀ (O O' : Set E4) (h : E4 → Matrix2) (a b : Fin 4 → E4 → V)
    (J K : Fin 4 → Fin 4 → E4 → V),
    IsOpen O → IsOpen O' → O' ⊆ O → O ⊆ Ball →
    overlapRelativeW26 O h a b J K → overlapRelativeW26 O' h a b J K

def ExpectedActualRelativeTransitionsRespectTheLiteralDeckAction : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Group Γ] [MulAction Γ E4] [MulAction Γ I]
    (O : I → Set E4) (U : I → E4 → SU2) (T : Γ → E4 → SU2),
    (∀ x, T 1 x = 1) →
    (∀ g d x, T (g * d) x = T g (d • x) * T d x) →
    literalOverlapLaws O (fun i j => overlapGaugeValue (U i) (U j)) (overlapDeckValue U T)

def ExpectedActualRelativeGaugeLimitsKeepTheOriginalCocycleAndDeckLaws : Prop :=
  ∀ (I : Type u) (Γ : Type v) [Group Γ] [MulAction Γ E4] [MulAction Γ I]
    (O : I → Set E4) (U : ℕ → I → E4 → SU2) (T : Γ → E4 → SU2)
    (h : I → I → E4 → Matrix2) (k : Γ → I → E4 → Matrix2),
    (∀ (g : Γ) (i : I) (x : E4), x ∈ O i → g • x ∈ O (g • i)) →
    (∀ x, T 1 x = 1) →
    (∀ g d x, T (g * d) x = T g (d • x) * T d x) →
    (∀ i j x, x ∈ O i → x ∈ O j →
      Tendsto (fun n => overlapGaugeValue (U n i) (U n j) x) atTop (𝓝 (h i j x))) →
    (∀ g i x, x ∈ O i → Tendsto (fun n => overlapDeckValue (U n) T g i x) atTop (𝓝 (k g i x))) →
    literalOverlapLaws O h k

/-! Elementary measure, matrix, and SU(2) helpers on overlaps inside the unit ball. -/

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false

private lemma isFiniteMeasure_restrict_of_subset_ball {O : Set E4} (hOB : O ⊆ Ball) :
    IsFiniteMeasure (volume.restrict O) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hOB).trans_lt measure_ball_lt_top

private lemma restrict_le_ball {O : Set E4} (hOB : O ⊆ Ball) :
    (volume : Measure E4).restrict O ≤ μ :=
  Measure.restrict_mono hOB le_rfl

private lemma su2_inv_mul_self (U : SU2) : (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
  change ((U⁻¹ * U : SU2) : Matrix2) = 1
  simp

private lemma su2_mul_inv_self (U : SU2) : (U : Matrix2) * (↑(U⁻¹ : SU2) : Matrix2) = 1 := by
  change ((U * U⁻¹ : SU2) : Matrix2) = 1
  simp

private lemma su2_inv_mul_cancel_left (U : SU2) (M : Matrix2) :
    (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * M) = M := by
  rw [← mul_assoc, su2_inv_mul_self, one_mul]

private lemma su2_mul_inv_cancel_left (U : SU2) (M : Matrix2) :
    (U : Matrix2) * ((↑(U⁻¹ : SU2) : Matrix2) * M) = M := by
  rw [← mul_assoc, su2_mul_inv_self, one_mul]

private lemma su2_inv_eq_star (U : SU2) : (↑(U⁻¹ : SU2) : Matrix2) = star (U : Matrix2) := by
  calc
    (↑(U⁻¹ : SU2) : Matrix2) = (↑(U⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
    _ = (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * star (U : Matrix2)) := by
      rw [Unitary.mul_star_self_of_mem U.property.1]
    _ = star (U : Matrix2) := su2_inv_mul_cancel_left U _

private lemma norm_star_matrix2 (M : Matrix2) : ‖star M‖ = ‖M‖ := by
  have entry_le (A : Matrix2) (a b : Fin 2) : ‖A a b‖ ≤ ‖A‖ :=
    (norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)
  apply le_antisymm
  · refine (Matrix.norm_le_iff (norm_nonneg M)).2 fun a b => ?_
    change ‖star (M b a)‖ ≤ ‖M‖
    rw [norm_star]
    exact entry_le M b a
  · refine (Matrix.norm_le_iff (norm_nonneg (star M))).2 fun a b => ?_
    have h := entry_le (star M) b a
    change ‖star (M a b)‖ ≤ ‖star M‖ at h
    rwa [norm_star] at h

private def mulBoundConst : ℝ :=
  OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.2.choose

private lemma mulBoundConst_pos : 0 < mulBoundConst :=
  OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.2.choose_spec.1

private lemma norm_matrix_mul_le (X Y : Matrix2) : ‖X * Y‖ ≤ mulBoundConst * ‖X‖ * ‖Y‖ :=
  OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.2.choose_spec.2.2 X Y

private lemma su2_norm_le_one (U : SU2) : ‖(U : Matrix2)‖ ≤ 1 :=
  (OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.1 U).1

private lemma star_matrixRead (A : V) : star (matrixRead A) = -(matrixRead A) := by
  obtain ⟨read, _, hRead, _, _, hRange⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hMem : read A ∈ Set.range read := ⟨A, rfl⟩
  rw [hRange] at hMem
  simpa only [hRead] using hMem.1

private lemma ae_bound_of_memLp_top {W : Type*} [NormedAddCommGroup W]
    {ν : Measure E4} {f : E4 → W} (hf : MemLp f ⊤ ν) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂ν, ‖f x‖ ≤ M := by
  refine ⟨(eLpNorm f ⊤ ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  have htop : eLpNormEssSup f ν ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  have h := ENNReal.toReal_mono htop hx
  simpa only [toReal_enorm, ← eLpNorm_exponent_top hf.aestronglyMeasurable] using h

private lemma compact_continuous_bound {W : Type*} [NormedAddCommGroup W]
    {ψ : E4 → W} (hψ : Continuous ψ) (hcs : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E4, ‖ψ x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma direction_continuous {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ψ : E4 → W} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) : Continuous (direction ψ i) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma direction_tsupport_subset {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ψ : E4 → W} (i : Fin 4) : tsupport (direction ψ i) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)

private lemma direction_hasCompactSupport {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ψ : E4 → W} (hcs : HasCompactSupport ψ) (i : Fin 4) : HasCompactSupport (direction ψ i) :=
  hcs.fderiv_apply ℝ (S4StereographicMetric.basis i)

private lemma setIntegral_smul_eq_whole {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set E4} {ψ : E4 → ℝ} (hsupp : tsupport ψ ⊆ S) (f : E4 → W) :
    (∫ x, ψ x • f x ∂(volume.restrict S)) = ∫ x, ψ x • f x ∂volume := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), zero_smul]

private lemma setIntegral_smul_eq_of_subset {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S T : Set E4} {ψ : E4 → ℝ} (hST : S ⊆ T) (hsupp : tsupport ψ ⊆ S) (f : E4 → W) :
    (∫ x, ψ x • f x ∂(volume.restrict S)) = ∫ x, ψ x • f x ∂(volume.restrict T) :=
  (setIntegral_smul_eq_whole hsupp f).trans (setIntegral_smul_eq_whole (hsupp.trans hST) f).symm

private lemma memLp_matrix_mul_top {ν : Measure E4} {f g : E4 → Matrix2}
    (hf : MemLp f ⊤ ν) (hg : MemLp g ⊤ ν) : MemLp (fun x => f x * g x) ⊤ ν := by
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨Mf, hMf, hfB⟩ := ae_bound_of_memLp_top hf
  obtain ⟨Mg, hMg, hgB⟩ := ae_bound_of_memLp_top hg
  have hMeas : AEStronglyMeasurable (fun x => f x * g x) ν := by
    have hEq : (fun x => f x * g x) = fun x => mulR (f x) (g x) := funext fun x => (hMul _ _).symm
    rw [hEq]
    exact mulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine memLp_top_of_bound hMeas (mulBoundConst * Mf * Mg) ?_
  filter_upwards [hfB, hgB] with x hfx hgx
  calc
    ‖f x * g x‖ ≤ mulBoundConst * ‖f x‖ * ‖g x‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * Mf * Mg := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hfx mulBoundConst_pos.le) hgx (norm_nonneg _)
        (mul_nonneg mulBoundConst_pos.le hMf)

private lemma memLp_matrix_mul_left_top {ν : Measure E4} {p : ℝ≥0∞} {f Q : E4 → Matrix2}
    (hf : MemLp f ⊤ ν) (hQ : MemLp Q p ν) : MemLp (fun x => f x * Q x) p ν := by
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨Mf, _, hfB⟩ := ae_bound_of_memLp_top hf
  have hMeas : AEStronglyMeasurable (fun x => f x * Q x) ν := by
    have hEq : (fun x => f x * Q x) = fun x => mulR (f x) (Q x) := funext fun x => (hMul _ _).symm
    rw [hEq]
    exact mulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hQ.aestronglyMeasurable)
  refine hQ.of_le_mul (c := mulBoundConst * Mf) hMeas ?_
  filter_upwards [hfB] with x hfx
  exact (norm_matrix_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx mulBoundConst_pos.le) (norm_nonneg _))

private lemma memLp_matrix_mul_right_top {ν : Measure E4} {p : ℝ≥0∞} {P g : E4 → Matrix2}
    (hP : MemLp P p ν) (hg : MemLp g ⊤ ν) : MemLp (fun x => P x * g x) p ν := by
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨Mg, _, hgB⟩ := ae_bound_of_memLp_top hg
  have hMeas : AEStronglyMeasurable (fun x => P x * g x) ν := by
    have hEq : (fun x => P x * g x) = fun x => mulR (P x) (g x) := funext fun x => (hMul _ _).symm
    rw [hEq]
    exact mulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hP.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine hP.of_le_mul (c := mulBoundConst * Mg) hMeas ?_
  filter_upwards [hgB] with x hgx
  calc
    ‖P x * g x‖ ≤ mulBoundConst * ‖P x‖ * ‖g x‖ := norm_matrix_mul_le _ _
    _ ≤ mulBoundConst * ‖P x‖ * Mg :=
      mul_le_mul_of_nonneg_left hgx (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
    _ = (mulBoundConst * Mg) * ‖P x‖ := by ring

private lemma memLp_matrixRead {ν : Measure E4} {p : ℝ≥0∞} {a : E4 → V} (ha : MemLp a p ν) :
    MemLp (fun x => matrixRead (a x)) p ν := by
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hEq : (fun x => matrixRead (a x)) = fun x => read (a x) := funext fun x => (hRead _).symm
  rw [hEq]
  exact ha.of_le_mul (c := ‖read‖)
    (read.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (Eventually.of_forall fun x => read.le_opNorm (a x))

private lemma memLp_star {ν : Measure E4} {p : ℝ≥0∞} {f : E4 → Matrix2} (hf : MemLp f p ν) :
    MemLp (fun x => star (f x)) p ν := by
  obtain ⟨_, starR, _, _, hStar, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hMeas : AEStronglyMeasurable (fun x => star (f x)) ν := by
    have hEq : (fun x => star (f x)) = fun x => starR (f x) := funext fun x => (hStar _).symm
    rw [hEq]
    exact starR.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact hf.of_le_mul (c := 1) hMeas (Eventually.of_forall fun x => by
    rw [one_mul, norm_star_matrix2])

private lemma integrable_smul_of_memLp_one {ν : Measure E4} {ψ : E4 → ℝ} {f : E4 → Matrix2}
    (hψ : Continuous ψ) (hcs : HasCompactSupport ψ) (hf : Integrable f ν) :
    Integrable (fun x => ψ x • f x) ν := by
  obtain ⟨M, _, hM⟩ := compact_continuous_bound hψ hcs
  exact hf.bdd_smul M hψ.aestronglyMeasurable (Eventually.of_forall hM)

private lemma overlapWeakDerivative_congr_right {O : Set E4} {f D D' : E4 → Matrix2} {i : Fin 4}
    (h : overlapWeakDerivative O f D i) (hEq : D =ᵐ[volume.restrict O] D') :
    overlapWeakDerivative O f D' i := by
  intro φ hφ hcs hsupp
  obtain ⟨hI1, hI2, hInt⟩ := h φ hφ hcs hsupp
  refine ⟨hI1.congr (hEq.mono fun x hx => congrArg (fun M : Matrix2 => ‖φ x • M‖) hx), hI2, ?_⟩
  exact (integral_congr_ae (hEq.mono fun x hx => congrArg (fun M : Matrix2 => φ x • M) hx)).symm.trans hInt

private lemma overlapWeakDerivative_sub {O : Set E4} {f₁ f₂ D₁ D₂ : E4 → Matrix2} {i : Fin 4}
    (hOB : O ⊆ Ball)
    (hf₁ : MemLp f₁ ⊤ (volume.restrict O)) (hf₂ : MemLp f₂ ⊤ (volume.restrict O))
    (hD₁ : MemLp D₁ 2 (volume.restrict O)) (hD₂ : MemLp D₂ 2 (volume.restrict O))
    (h₁ : overlapWeakDerivative O f₁ D₁ i) (h₂ : overlapWeakDerivative O f₂ D₂ i) :
    overlapWeakDerivative O (fun x => f₁ x - f₂ x) (fun x => D₁ x - D₂ x) i := by
  let _ : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict_of_subset_ball hOB
  intro φ hφ hcs hsupp
  have hIntD₁ : Integrable (fun x => φ x • D₁ x) (volume.restrict O) :=
    integrable_smul_of_memLp_one hφ.continuous hcs (hD₁.integrable (by norm_num))
  have hIntD₂ : Integrable (fun x => φ x • D₂ x) (volume.restrict O) :=
    integrable_smul_of_memLp_one hφ.continuous hcs (hD₂.integrable (by norm_num))
  have hIntF₁ : Integrable (fun x => direction φ i x • f₁ x) (volume.restrict O) :=
    integrable_smul_of_memLp_one (direction_continuous hφ i) (direction_hasCompactSupport hcs i)
      ((hf₁.mono_exponent le_top).integrable le_rfl)
  have hIntF₂ : Integrable (fun x => direction φ i x • f₂ x) (volume.restrict O) :=
    integrable_smul_of_memLp_one (direction_continuous hφ i) (direction_hasCompactSupport hcs i)
      ((hf₂.mono_exponent le_top).integrable le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [smul_sub, Pi.sub_apply] using (hIntD₁.sub hIntD₂).norm
  · simpa only [smul_sub, Pi.sub_apply] using (hIntF₁.sub hIntF₂).norm
  · simp_rw [smul_sub]
    rw [integral_sub hIntD₁ hIntD₂, integral_sub hIntF₁ hIntF₂,
      (h₁ φ hφ hcs hsupp).2.2, (h₂ φ hφ hcs hsupp).2.2]
    abel

/-! Theorem 1: Restricting B1917 weak second-jet gauges to an open overlap. -/

theorem the_actual_weak_gauges_restrict_to_their_original_overlap :
    ExpectedActualWeakGaugesRestrictToTheirOriginalOverlap := by
  intro O G U _hO hOB hWeak hEq
  let ν : Measure E4 := volume.restrict O
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  have hLe : ν ≤ μ := restrict_le_ball hOB
  have hAe : (fun x => G.1 x) =ᵐ[ν] fun x => (U x : Matrix2) := ae_mono hLe hEq
  have hUMeas : AEStronglyMeasurable (fun x => (U x : Matrix2)) ν :=
    ((Lp.aestronglyMeasurable G.1).mono_measure hLe).congr hAe
  have hUTop : MemLp (fun x => (U x : Matrix2)) ⊤ ν :=
    memLp_top_of_bound hUMeas 1 (Eventually.of_forall fun x => su2_norm_le_one (U x))
  refine ⟨hUTop, fun i => ?_⟩
  have hG2 : MemLp (fun x => G.2.1 i x) 2 ν := (Lp.memLp (G.2.1 i)).mono_measure hLe
  refine ⟨hG2, ?_⟩
  intro φ hφ hcs hsupp
  refine ⟨(integrable_smul_of_memLp_one hφ.continuous hcs (hG2.integrable (by norm_num))).norm,
    (integrable_smul_of_memLp_one (direction_continuous hφ i) (direction_hasCompactSupport hcs i)
      ((hUTop.mono_exponent le_top).integrable le_rfl)).norm, ?_⟩
  have hDirSupp : tsupport (direction φ i) ⊆ O := (direction_tsupport_subset i).trans hsupp
  calc
    (∫ x, φ x • G.2.1 i x ∂ν) = ∫ x, φ x • G.2.1 i x ∂μ :=
      setIntegral_smul_eq_of_subset hOB hsupp (fun x => G.2.1 i x)
    _ = -(∫ x, direction φ i x • G.1 x ∂μ) := hWeak.1 i φ hφ hcs (hsupp.trans hOB)
    _ = -(∫ x, direction φ i x • (U x : Matrix2) ∂μ) := by
      congr 1
      exact integral_congr_ae (hEq.mono fun x hx => congrArg (fun M : Matrix2 => direction φ i x • M) hx)
    _ = -(∫ x, direction φ i x • (U x : Matrix2) ∂ν) := by
      rw [setIntegral_smul_eq_of_subset hOB hDirSupp (fun x => (U x : Matrix2))]

/-! Theorem 2: Conjugate transpose preserves weak derivatives without extra integrability assumptions. -/

private lemma integral_star_comm {ν : Measure E4} (g : E4 → Matrix2) :
    (∫ x, star (g x) ∂ν) = star (∫ x, g x ∂ν) := by
  obtain ⟨_, starR, _, _, hStar, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hEq : (fun x => star (g x)) = fun x => starR (g x) := funext fun x => (hStar _).symm
  rw [hEq, ← hStar]
  by_cases hg : Integrable g ν
  · exact starR.integral_comp_comm hg
  · have hsg : ¬ Integrable (fun x => starR (g x)) ν := by
      intro h
      apply hg
      have hBack : g = fun x => starR (starR (g x)) := funext fun x => by
        rw [hStar, hStar, star_star]
      rw [hBack]
      exact starR.integrable_comp h
    rw [integral_undef hsg, integral_undef hg, map_zero]

theorem the_actual_weak_matrix_star_keeps_its_transposed_derivative :
    ExpectedActualWeakMatrixStarKeepsItsTransposedDerivative := by
  intro O f P i hWeak φ hφ hcs hsupp
  obtain ⟨hI1, hI2, hInt⟩ := hWeak φ hφ hcs hsupp
  have hN1 : (fun x => ‖φ x • star (P x)‖) = fun x => ‖φ x • P x‖ := by
    funext x
    rw [norm_smul, norm_smul, norm_star_matrix2]
  have hN2 : (fun x => ‖direction φ i x • star (f x)‖) = fun x => ‖direction φ i x • f x‖ := by
    funext x
    rw [norm_smul, norm_smul, norm_star_matrix2]
  refine ⟨hN1.symm ▸ hI1, hN2.symm ▸ hI2, ?_⟩
  have hS1 : (fun x => φ x • star (P x)) = fun x => star (φ x • P x) := by
    funext x
    simp [star_smul, star_trivial]
  have hS2 : (fun x => direction φ i x • star (f x)) = fun x => star (direction φ i x • f x) := by
    funext x
    simp [star_smul, star_trivial]
  rw [hS1, hS2, integral_star_comm, integral_star_comm, hInt, star_neg]

/-! Theorem 3: Bounded weak matrix product via one-sided L² mollification on the overlap. -/

section WeakProduct

private def entryReCLM (α β : Fin 2) : Matrix2 →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) β).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) α))

private def entryImCLM (α β : Fin 2) : Matrix2 →L[ℝ] ℝ :=
  Complex.imCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) β).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) α))

private def entryCLM (α β : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) β).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) α)

private lemma entryCLM_apply (α β : Fin 2) (M : Matrix2) : entryCLM α β M = M α β := rfl

private lemma matrix_test_ibp {O : Set E4} {g Q : E4 → Matrix2} {i : Fin 4}
    (hOB : O ⊆ Ball) (hg : MemLp g ⊤ (volume.restrict O)) (hQ : MemLp Q 2 (volume.restrict O))
    (hWeak : overlapWeakDerivative O g Q i)
    {Ψ : E4 → Matrix2} (hΨ : ContDiff ℝ ∞ Ψ) (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ O) :
    (∫ x, Ψ x * Q x ∂(volume.restrict O)) = -(∫ x, direction Ψ i x * g x ∂(volume.restrict O)) := by
  let ν : Measure E4 := volume.restrict O
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  have hΨTop : MemLp Ψ ⊤ ν := by
    obtain ⟨M, _, hM⟩ := compact_continuous_bound hΨ.continuous hcs
    exact memLp_top_of_bound hΨ.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hDΨTop : MemLp (direction Ψ i) ⊤ ν := by
    obtain ⟨M, _, hM⟩ :=
      compact_continuous_bound (direction_continuous hΨ i) (direction_hasCompactSupport hcs i)
    exact memLp_top_of_bound (direction_continuous hΨ i).aestronglyMeasurable M (Eventually.of_forall hM)
  have hIntL : Integrable (fun x => Ψ x * Q x) ν :=
    (memLp_matrix_mul_left_top hΨTop hQ).integrable (by norm_num)
  have hIntR : Integrable (fun x => direction Ψ i x * g x) ν :=
    ((memLp_matrix_mul_top hDΨTop hg).mono_exponent le_top).integrable le_rfl
  have hScalar (u : E4 → ℝ) (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u)
      (husupp : tsupport u ⊆ O) (β γ : Fin 2) :
      (∫ x, Complex.ofReal (u x) * Q x β γ ∂ν) =
        -(∫ x, Complex.ofReal (direction u i x) * g x β γ ∂ν) := by
    have hInt1 : Integrable (fun x => u x • Q x) ν :=
      integrable_smul_of_memLp_one hu.continuous hucs (hQ.integrable (by norm_num))
    have hInt2 : Integrable (fun x => direction u i x • g x) ν :=
      integrable_smul_of_memLp_one (direction_continuous hu i) (direction_hasCompactSupport hucs i)
        ((hg.mono_exponent le_top).integrable le_rfl)
    have hEq : (entryCLM β γ) (∫ x, u x • Q x ∂ν) =
        -(entryCLM β γ) (∫ x, direction u i x • g x ∂ν) := by
      rw [← map_neg]
      exact congrArg (entryCLM β γ) (hWeak u hu hucs husupp).2.2
    rw [← (entryCLM β γ).integral_comp_comm hInt1,
      ← (entryCLM β γ).integral_comp_comm hInt2] at hEq
    simpa only [entryCLM_apply, Matrix.smul_apply, Complex.real_smul] using hEq
  have hEntry (α β γ : Fin 2) :
      (∫ x, Ψ x α β * Q x β γ ∂ν) = -(∫ x, direction Ψ i x α β * g x β γ ∂ν) := by
    let u (x : E4) : ℝ := entryReCLM α β (Ψ x)
    let v (x : E4) : ℝ := entryImCLM α β (Ψ x)
    have hu : ContDiff ℝ ∞ u := (entryReCLM α β).contDiff.comp hΨ
    have hv : ContDiff ℝ ∞ v := (entryImCLM α β).contDiff.comp hΨ
    have hucs : HasCompactSupport u := hcs.comp_left (map_zero _)
    have hvcs : HasCompactSupport v := hcs.comp_left (map_zero _)
    have husupp : tsupport u ⊆ O := (tsupport_comp_subset (map_zero (entryReCLM α β)) Ψ).trans hsupp
    have hvsupp : tsupport v ⊆ O := (tsupport_comp_subset (map_zero (entryImCLM α β)) Ψ).trans hsupp
    have hdu (x : E4) : direction u i x = entryReCLM α β (direction Ψ i x) := by
      change fderiv ℝ (entryReCLM α β ∘ Ψ) x (S4StereographicMetric.basis i) = _
      rw [((entryReCLM α β).hasFDerivAt.comp x ((hΨ.differentiable (by simp) x).hasFDerivAt)).fderiv]
      rfl
    have hdv (x : E4) : direction v i x = entryImCLM α β (direction Ψ i x) := by
      change fderiv ℝ (entryImCLM α β ∘ Ψ) x (S4StereographicMetric.basis i) = _
      rw [((entryImCLM α β).hasFDerivAt.comp x ((hΨ.differentiable (by simp) x).hasFDerivAt)).fderiv]
      rfl
    have hQβγ : Integrable (fun x => Q x β γ) ν := (entryCLM β γ).integrable_comp (hQ.integrable (by norm_num))
    have hgβγ : Integrable (fun x => g x β γ) ν :=
      (entryCLM β γ).integrable_comp ((hg.mono_exponent le_top).integrable le_rfl)
    have hIu : Integrable (fun x => Complex.ofReal (u x) * Q x β γ) ν := by
      obtain ⟨M, _, hM⟩ := compact_continuous_bound hu.continuous hucs
      have h : Integrable (fun x => u x • Q x β γ) ν :=
        hQβγ.bdd_smul M hu.continuous.aestronglyMeasurable (Eventually.of_forall hM)
      simpa only [Complex.real_smul] using h
    have hIv : Integrable (fun x => Complex.ofReal (v x) * Q x β γ) ν := by
      obtain ⟨M, _, hM⟩ := compact_continuous_bound hv.continuous hvcs
      have h : Integrable (fun x => v x • Q x β γ) ν :=
        hQβγ.bdd_smul M hv.continuous.aestronglyMeasurable (Eventually.of_forall hM)
      simpa only [Complex.real_smul] using h
    have hIdu : Integrable (fun x => Complex.ofReal (direction u i x) * g x β γ) ν := by
      obtain ⟨M, _, hM⟩ :=
        compact_continuous_bound (direction_continuous hu i) (direction_hasCompactSupport hucs i)
      have h : Integrable (fun x => direction u i x • g x β γ) ν :=
        hgβγ.bdd_smul M (direction_continuous hu i).aestronglyMeasurable (Eventually.of_forall hM)
      simpa only [Complex.real_smul] using h
    have hIdv : Integrable (fun x => Complex.ofReal (direction v i x) * g x β γ) ν := by
      obtain ⟨M, _, hM⟩ :=
        compact_continuous_bound (direction_continuous hv i) (direction_hasCompactSupport hvcs i)
      have h : Integrable (fun x => direction v i x • g x β γ) ν :=
        hgβγ.bdd_smul M (direction_continuous hv i).aestronglyMeasurable (Eventually.of_forall hM)
      simpa only [Complex.real_smul] using h
    have hSplitL : (fun x => Ψ x α β * Q x β γ) =
        fun x => Complex.ofReal (u x) * Q x β γ + Complex.I * (Complex.ofReal (v x) * Q x β γ) := by
      funext x
      have hReIm : Ψ x α β = Complex.ofReal (u x) + Complex.ofReal (v x) * Complex.I :=
        (Complex.re_add_im (Ψ x α β)).symm
      rw [hReIm]
      ring
    have hSplitR : (fun x => direction Ψ i x α β * g x β γ) =
        fun x => Complex.ofReal (direction u i x) * g x β γ +
          Complex.I * (Complex.ofReal (direction v i x) * g x β γ) := by
      funext x
      have hReIm : direction Ψ i x α β =
          Complex.ofReal (direction u i x) + Complex.ofReal (direction v i x) * Complex.I := by
        rw [hdu, hdv]
        exact (Complex.re_add_im (direction Ψ i x α β)).symm
      rw [hReIm]
      ring
    rw [hSplitL, hSplitR, integral_add hIu (hIv.const_mul Complex.I),
      integral_add hIdu (hIdv.const_mul Complex.I),
      integral_const_mul, integral_const_mul,
      hScalar u hu hucs husupp β γ, hScalar v hv hvcs hvsupp β γ]
    ring
  ext α γ
  change entryCLM α γ (∫ x, Ψ x * Q x ∂ν) = entryCLM α γ (-(∫ x, direction Ψ i x * g x ∂ν))
  rw [map_neg, ← (entryCLM α γ).integral_comp_comm hIntL,
    ← (entryCLM α γ).integral_comp_comm hIntR]
  have hSumL : (fun x => entryCLM α γ (Ψ x * Q x)) = fun x => ∑ β : Fin 2, Ψ x α β * Q x β γ :=
    funext fun x => (entryCLM_apply α γ (Ψ x * Q x)).trans Matrix.mul_apply
  have hSumR : (fun x => entryCLM α γ (direction Ψ i x * g x)) =
      fun x => ∑ β : Fin 2, direction Ψ i x α β * g x β γ :=
    funext fun x => (entryCLM_apply α γ (direction Ψ i x * g x)).trans Matrix.mul_apply
  rw [hSumL, hSumR]
  have hIntTermL (β : Fin 2) : Integrable (fun x => Ψ x α β * Q x β γ) ν := by
    have hQβγ : Integrable (fun x => Q x β γ) ν :=
      (entryCLM β γ).integrable_comp (hQ.integrable (by norm_num))
    obtain ⟨M, _, hM⟩ := compact_continuous_bound
      ((entryCLM α β).continuous.comp hΨ.continuous) (hcs.comp_left (map_zero _))
    exact (hQβγ.norm.const_mul M).mono'
      (((entryCLM α β).continuous.comp hΨ.continuous).aestronglyMeasurable.mul hQβγ.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hIntTermR (β : Fin 2) : Integrable (fun x => direction Ψ i x α β * g x β γ) ν := by
    have hgβγ : Integrable (fun x => g x β γ) ν :=
      (entryCLM β γ).integrable_comp ((hg.mono_exponent le_top).integrable le_rfl)
    obtain ⟨M, _, hM⟩ := compact_continuous_bound
      ((entryCLM α β).continuous.comp (direction_continuous hΨ i))
      ((direction_hasCompactSupport hcs i).comp_left (map_zero _))
    exact (hgβγ.norm.const_mul M).mono'
      (((entryCLM α β).continuous.comp (direction_continuous hΨ i)).aestronglyMeasurable.mul
        hgβγ.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  rw [integral_finsetSum _ fun β _ => hIntTermL β,
    integral_finsetSum _ fun β _ => hIntTermR β, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun β _ => hEntry α β γ

private def mollRadius (δ : ℝ) (n : ℕ) : ℝ := δ / ((n : ℝ) + 2)

private lemma mollRadius_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < mollRadius δ n := by
  unfold mollRadius
  positivity

private lemma mollRadius_lt {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : mollRadius δ n < δ := by
  unfold mollRadius
  have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_lt_self hδ h2

private lemma mollRadius_tendsto {δ : ℝ} : Tendsto (mollRadius δ) atTop (𝓝 0) := by
  unfold mollRadius
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := δ)).mul h

private def mollBump {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0 : E4) where
  rIn := mollRadius δ n / 2
  rOut := mollRadius δ n
  rIn_pos := half_pos (mollRadius_pos hδ n)
  rIn_lt_rOut := half_lt_self (mollRadius_pos hδ n)

private def mollKernel {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (y : E4) : ℝ :=
  (mollBump hδ n).normed volume y

private abbrev scalarAct : ℝ →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  ContinuousLinearMap.lsmul ℝ ℝ

private def mollify {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (h : E4 → Matrix2) (x : E4) : Matrix2 :=
  ∫ y : E4, mollKernel hδ n y • h (x - y) ∂volume

private lemma mollify_smooth {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {h : E4 → Matrix2}
    (hh : LocallyIntegrable h volume) : ContDiff ℝ ∞ (mollify hδ n h) :=
  (mollBump hδ n).hasCompactSupport_normed.contDiff_convolution_left scalarAct
    (mollBump hδ n).contDiff_normed hh

private lemma mollify_direction_eq {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {O : Set E4} (hO : IsOpen O)
    {f P : E4 → Matrix2} {i : Fin 4}
    (hf : MemLp (O.indicator f) 2 volume)
    (hWeak : overlapWeakDerivative O f P i)
    {x : E4} (hx : Metric.closedBall x (mollRadius δ n) ⊆ O) :
    direction (mollify hδ n (O.indicator f)) i x = mollify hδ n (O.indicator P) x := by
  let k : E4 → ℝ := mollKernel hδ n
  have hk : ContDiff ℝ ∞ k := (mollBump hδ n).contDiff_normed
  have hc : HasCompactSupport k := (mollBump hδ n).hasCompactSupport_normed
  have h1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hd : Continuous (fderiv ℝ k) := h1.continuous_fderiv one_ne_zero
  have hfLoc : LocallyIntegrable (O.indicator f) volume := hf.locallyIntegrable (by norm_num)
  have hder : direction (mollify hδ n (O.indicator f)) i x =
      ∫ y : E4, fderiv ℝ k (x - y) (S4StereographicMetric.basis i) • O.indicator f y ∂volume := by
    change fderiv ℝ (k ⋆[scalarAct, volume] O.indicator f) x (S4StereographicMetric.basis i) = _
    have hConv := (hc.hasFDerivAt_convolution_right scalarAct.flip hfLoc h1 x).fderiv
    rw [← convolution_flip scalarAct, hConv,
      convolution_precompR_apply scalarAct.flip hfLoc (hc.fderiv ℝ) hd x
        (S4StereographicMetric.basis i)]
    rfl
  let ψ (y : E4) : ℝ := k (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hψSupp : tsupport ψ ⊆ O := by
    have hSub : tsupport ψ ⊆ Metric.closedBall x (mollRadius δ n) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hxy : x - y ∈ tsupport ((mollBump hδ n).normed volume) := subset_tsupport k hy
      rw [(mollBump hδ n).tsupport_normed_eq (μ := volume)] at hxy
      change x - y ∈ Metric.closedBall (0 : E4) (mollRadius δ n) at hxy
      simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_sub_rev, sub_zero] using hxy
    exact hSub.trans hx
  have hdψ (y : E4) : direction ψ i y = -fderiv ℝ k (x - y) (S4StereographicMetric.basis i) := by
    have hsub : HasFDerivAt (fun z : E4 => x - z) (-(ContinuousLinearMap.id ℝ E4)) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hk' := (hk.differentiable (by simp) (x - y)).hasFDerivAt
    change fderiv ℝ (k ∘ fun z : E4 => x - z) y (S4StereographicMetric.basis i) = _
    rw [(hk'.comp y hsub).fderiv]
    simp
  have hswap : mollify hδ n (O.indicator P) x = ∫ y : E4, ψ y • O.indicator P y ∂volume :=
    convolution_eq_swap (μ := volume) scalarAct
  have hIndP : (∫ y : E4, ψ y • O.indicator P y ∂volume) =
      ∫ y : E4, ψ y • P y ∂(volume.restrict O) := by
    rw [← setIntegral_smul_eq_whole hψSupp (O.indicator P)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    rw [Set.indicator_of_mem hy]
  have hIndF : (∫ y : E4, direction ψ i y • O.indicator f y ∂volume) =
      ∫ y : E4, direction ψ i y • f y ∂(volume.restrict O) := by
    rw [← setIntegral_smul_eq_whole ((direction_tsupport_subset i).trans hψSupp) (O.indicator f)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    rw [Set.indicator_of_mem hy]
  rw [hder, hswap, hIndP, (hWeak ψ hψ hcψ hψSupp).2.2, ← hIndF, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [hdψ]

private def transMap (y : E4) : C(E4, E4) :=
  ⟨fun x => x - y, continuous_id.sub continuous_const⟩

private lemma transMap_preserving (y : E4) : MeasurePreserving (transMap y) volume volume := by
  simpa only [transMap, ContinuousMap.coe_mk, sub_eq_add_neg] using
    measurePreserving_add_right (volume : Measure E4) (-y)

private lemma transMap_continuous : Continuous transMap :=
  ContinuousMap.continuous_of_continuous_uncurry transMap (continuous_snd.sub continuous_fst)

private def transLp (y : E4) (v : Lp Matrix2 2 (volume : Measure E4)) :
    Lp Matrix2 2 (volume : Measure E4) :=
  Lp.compMeasurePreserving (transMap y) (transMap_preserving y) v

private lemma transLp_continuous (v : Lp Matrix2 2 (volume : Measure E4)) :
    Continuous (fun y : E4 => transLp y v) :=
  continuous_const.compMeasurePreservingLp transMap_continuous transMap_preserving (by norm_num)

private lemma transLp_zero (v : Lp Matrix2 2 (volume : Measure E4)) : transLp 0 v = v := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (transMap_preserving (0 : E4))).trans
    (Eventually.of_forall fun x => by simp [transMap])

private def mollLp {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (v : Lp Matrix2 2 (volume : Measure E4)) :
    Lp Matrix2 2 (volume : Measure E4) :=
  ∫ y : E4, mollKernel hδ n y • transLp y v ∂volume

private lemma mollLp_integrable {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (v : Lp Matrix2 2 (volume : Measure E4)) :
    Integrable (fun y : E4 => mollKernel hδ n y • transLp y v) volume :=
  (((mollBump hδ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous.smul (transLp_continuous v)).integrable_of_hasCompactSupport
    ((mollBump hδ n).hasCompactSupport_normed.smul_right (f' := fun y : E4 => transLp y v))

private lemma mollLp_tendsto {δ : ℝ} (hδ : 0 < δ) (v : Lp Matrix2 2 (volume : Measure E4)) :
    Tendsto (fun n => mollLp hδ n v) atTop (𝓝 v) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hnbr : ∀ᶠ y : E4 in 𝓝 (0 : E4), ‖transLp y v - v‖ < ε / 2 := by
    have ht := (transLp_continuous v).continuousAt (x := (0 : E4))
    have hn := ht.eventually (Metric.ball_mem_nhds (transLp 0 v) (half_pos hε))
    exact hn.mono fun y hy => by simpa [Metric.mem_ball, dist_eq_norm, transLp_zero] using hy
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnbr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mollRadius_tendsto (δ := δ)) ρ hρ
  refine ⟨N, fun n hn => ?_⟩
  have hk : Integrable (mollKernel hδ n) volume :=
    ((mollBump hδ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (mollBump hδ n).hasCompactSupport_normed
  have hmass : (∫ y : E4, mollKernel hδ n y ∂volume) = 1 := (mollBump hδ n).integral_normed
  have hIntegral : (∫ y : E4, mollKernel hδ n y • (transLp y v - v) ∂volume) =
      mollLp hδ n v - v := by
    simp_rw [smul_sub]
    rw [integral_sub (mollLp_integrable hδ n v) (hk.smul_const v),
      integral_smul_const, hmass, one_smul]
    rfl
  rw [dist_eq_norm, ← hIntegral]
  calc
    ‖∫ y : E4, mollKernel hδ n y • (transLp y v - v) ∂volume‖
      ≤ ∫ y : E4, (ε / 2) * mollKernel hδ n y ∂volume := by
        apply norm_integral_le_of_norm_le (hk.const_mul (ε / 2))
        refine Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ Metric.closedBall (0 : E4) (mollRadius δ n)
        · have hy' : y ∈ Metric.ball (0 : E4) ρ := by
            have hnρ : mollRadius δ n < ρ := (le_abs_self _).trans_lt (by simpa using hN n hn)
            exact (Metric.mem_closedBall.mp hy).trans_lt hnρ
          rw [norm_smul]
          change ‖(mollBump hδ n).normed volume y‖ * ‖transLp y v - v‖ ≤
            ε / 2 * (mollBump hδ n).normed volume y
          rw [Real.norm_of_nonneg ((mollBump hδ n).nonneg_normed y), mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left (hsmall y hy').le ((mollBump hδ n).nonneg_normed y)
        · have h0 : mollKernel hδ n y = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            change y ∉ tsupport ((mollBump hδ n).normed volume)
            rw [(mollBump hδ n).tsupport_normed_eq (μ := volume)]
            exact hy
          simp [h0]
    _ = ε / 2 := by rw [integral_const_mul, hmass, mul_one]
    _ < ε := half_lt_self hε

private def setIntCLM (s : Set E4) (hs : (volume : Measure E4) s < ⊤) :
    Lp Matrix2 2 (volume : Measure E4) →L[ℝ] Matrix2 := by
  let ν := (volume : Measure E4).restrict s
  let c : ℝ≥0∞ := ν Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  let L : Lp Matrix2 2 (volume : Measure E4) →ₗ[ℝ] Matrix2 :=
    { toFun := fun v => ∫ x in s, v x ∂volume
      map_add' := fun v w => by
        change (∫ x in s, (v + w) x ∂volume) = (∫ x in s, v x ∂volume) + ∫ x in s, w x ∂volume
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))]
        exact integral_add (integrableOn_Lp_of_measure_ne_top v (by norm_num) hs.ne)
          (integrableOn_Lp_of_measure_ne_top w (by norm_num) hs.ne)
      map_smul' := fun r v => by
        change (∫ x in s, (r • v) x ∂volume) = r • ∫ x in s, v x ∂volume
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul r v))]
        exact integral_smul r _ }
  have hc : c ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa [ν] using hs.ne)).ne
  refine L.mkContinuous c.toReal fun v => ?_
  have hv : AEStronglyMeasurable (fun x : E4 => v x) ν := (Lp.aestronglyMeasurable v).restrict
  have hse : eLpNorm (fun x : E4 => v x) 1 ν ≤ eLpNorm v 2 volume * c :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hv).trans
      (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
  change ‖∫ x in s, v x ∂volume‖ ≤ c.toReal * ‖v‖
  calc
    ‖∫ x in s, v x ∂volume‖ ≤ ∫ x in s, ‖v x‖ ∂volume := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : E4 => v x) 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hv, integral_norm_eq_lintegral_enorm hv]
    _ ≤ c.toReal * ‖v‖ := by
      rw [Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) hc) hse

private lemma mollify_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {g : E4 → Matrix2}
    {K : Set E4} (hK : IsCompact K) (hs : Function.support g ⊆ K) :
    HasCompactSupport (mollify hδ n g) := by
  have hc := hK.add (isCompact_closedBall (0 : E4) (mollRadius δ n))
  have hsub : tsupport (mollify hδ n g) ⊆ K + Metric.closedBall (0 : E4) (mollRadius δ n) := by
    apply closure_minimal _ hc.isClosed
    refine (support_convolution_subset_swap scalarAct).trans ?_
    refine add_subset_add hs ?_
    change Function.support ((mollBump hδ n).normed volume) ⊆ Metric.closedBall (0 : E4) (mollBump hδ n).rOut
    rw [← (mollBump hδ n).tsupport_normed_eq (μ := volume)]
    exact subset_tsupport _
  exact hc.of_isClosed_subset (isClosed_tsupport _) hsub

private lemma mollLp_ae {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {g : E4 → Matrix2}
    (hg : MemLp g 2 volume) {K : Set E4} (hK : IsCompact K) (hs : Function.support g ⊆ K) :
    (fun x : E4 => mollLp hδ n (hg.toLp g) x) =ᵐ[volume] mollify hδ n g := by
  let v := hg.toLp g
  have hmem : MemLp (mollify hδ n g) 2 volume :=
    (mollify_smooth hδ n (hg.locallyIntegrable (by norm_num))).continuous.memLp_of_hasCompactSupport
      (mollify_hasCompactSupport hδ n hK hs)
  have hin (f : Lp Matrix2 2 (volume : Measure E4)) (s : Set E4) (_ : MeasurableSet s)
      (hμs : (volume : Measure E4) s < ⊤) : IntegrableOn f s volume :=
    integrableOn_Lp_of_measure_ne_top f (by norm_num) hμs.ne
  refine (Lp.ae_eq_of_forall_setIntegral_eq (mollLp hδ n v) (hmem.toLp _) (by norm_num) (by norm_num)
    (hin _) (hin _) ?_).trans hmem.coeFn_toLp
  intro s _ hμs
  let I : Lp Matrix2 2 (volume : Measure E4) →L[ℝ] Matrix2 := setIntCLM s hμs
  have hk : Integrable (mollKernel hδ n) volume :=
    ((mollBump hδ n).contDiff_normed (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (mollBump hδ n).hasCompactSupport_normed
  have hgInt : Integrable g volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp
      ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact hK)
  have hpairs : Integrable (Function.uncurry (fun x y : E4 => mollKernel hδ n y • g (x - y)))
      ((volume.restrict s).prod volume) :=
    (hk.convolution_integrand scalarAct hgInt).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc
    (∫ x in s, mollLp hδ n v x ∂volume) = I (mollLp hδ n v) := rfl
    _ = ∫ y : E4, I (mollKernel hδ n y • transLp y v) ∂volume :=
      (I.integral_comp_comm (mollLp_integrable hδ n v)).symm
    _ = ∫ y : E4, ∫ x in s, mollKernel hδ n y • g (x - y) ∂volume ∂volume := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∫ x in s, (mollKernel hδ n y • transLp y v) x ∂volume) = _
      apply integral_congr_ae
      have htr : (fun x : E4 => transLp y v x) =ᵐ[volume] fun x => g (x - y) :=
        (Lp.coeFn_compMeasurePreserving v (transMap_preserving y)).trans
          ((transMap_preserving y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
      exact ae_restrict_of_ae ((Lp.coeFn_smul (mollKernel hδ n y) (transLp y v)).trans
        (htr.fun_comp (fun w : Matrix2 => mollKernel hδ n y • w)))
    _ = ∫ x in s, mollify hδ n g x ∂volume := (integral_integral_swap hpairs).symm
    _ = ∫ x in s, hmem.toLp (mollify hδ n g) x ∂volume :=
      integral_congr_ae (ae_restrict_of_ae hmem.coeFn_toLp.symm)

private lemma l2_matrix_mul_norm_integral_le {ν : Measure E4} {a b : E4 → Matrix2}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    Integrable (fun x => a x * b x) ν ∧
      ‖∫ x, a x * b x ∂ν‖ ≤ mulBoundConst * (eLpNorm a 2 ν).toReal * (eLpNorm b 2 ν).toReal := by
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hMeas : AEStronglyMeasurable (fun x => a x * b x) ν := by
    have hEq : (fun x => a x * b x) = fun x => mulR (a x) (b x) := funext fun x => (hMul _ _).symm
    rw [hEq]
    exact mulR.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  have haN : MemLp (fun x => ‖a x‖) 2 ν := ha.norm
  have hbN : MemLp (fun x => ‖b x‖) 2 ν := hb.norm
  have hProdInt : Integrable (fun x => ‖a x‖ * ‖b x‖) ν := by
    refine (L2.integrable_inner (𝕜 := ℝ) (haN.toLp _) (hbN.toLp _)).congr ?_
    filter_upwards [haN.coeFn_toLp, hbN.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  have hDom : ∀ᵐ x ∂ν, ‖a x * b x‖ ≤ mulBoundConst * (‖a x‖ * ‖b x‖) :=
    Eventually.of_forall fun x => (norm_matrix_mul_le (a x) (b x)).trans_eq (by ring)
  have hInt : Integrable (fun x => a x * b x) ν :=
    (hProdInt.const_mul mulBoundConst).mono' hMeas hDom
  refine ⟨hInt, ?_⟩
  have hCS : (∫ x, ‖a x‖ * ‖b x‖ ∂ν) ≤ (eLpNorm a 2 ν).toReal * (eLpNorm b 2 ν).toReal := by
    have hIn : (∫ x, ‖a x‖ * ‖b x‖ ∂ν) = inner ℝ (haN.toLp _) (hbN.toLp _) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [haN.coeFn_toLp, hbN.coeFn_toLp] with x hx hy
      rw [Real.inner_apply, hx, hy, mul_comm]
    rw [hIn]
    have h1 := real_inner_le_norm (haN.toLp _) (hbN.toLp _)
    have hNormA : ‖haN.toLp _‖ = (eLpNorm a 2 ν).toReal := by
      rw [Lp.norm_toLp, eLpNorm_norm]
      exact ha.aestronglyMeasurable
    have hNormB : ‖hbN.toLp _‖ = (eLpNorm b 2 ν).toReal := by
      rw [Lp.norm_toLp, eLpNorm_norm]
      exact hb.aestronglyMeasurable
    rwa [hNormA, hNormB] at h1
  calc
    ‖∫ x, a x * b x ∂ν‖ ≤ ∫ x, mulBoundConst * (‖a x‖ * ‖b x‖) ∂ν :=
      norm_integral_le_of_norm_le (hProdInt.const_mul mulBoundConst) hDom
    _ = mulBoundConst * ∫ x, ‖a x‖ * ‖b x‖ ∂ν := integral_const_mul _ _
    _ ≤ mulBoundConst * ((eLpNorm a 2 ν).toReal * (eLpNorm b 2 ν).toReal) :=
      mul_le_mul_of_nonneg_left hCS mulBoundConst_pos.le
    _ = mulBoundConst * (eLpNorm a 2 ν).toReal * (eLpNorm b 2 ν).toReal := by ring

private lemma tendsto_integral_mul_right_of_moll {δ : ℝ} (hδ : 0 < δ) {O : Set E4}
    (hO : IsOpen O) (hOB : O ⊆ Ball) {a b : E4 → Matrix2}
    (ha : MemLp a 2 (volume.restrict O)) (hb : MemLp b 2 (volume.restrict O)) :
    Tendsto (fun n => ∫ x, mollify hδ n (O.indicator a) x * b x ∂(volume.restrict O)) atTop
      (𝓝 (∫ x, a x * b x ∂(volume.restrict O))) := by
  let ν : Measure E4 := volume.restrict O
  have ha0 : MemLp (O.indicator a) 2 volume :=
    (memLp_indicator_iff_restrict hO.measurableSet).2 ha
  have hSupp : Function.support (O.indicator a) ⊆ Metric.closedBall (0 : E4) 1 :=
    Set.support_indicator_subset.trans (hOB.trans Metric.ball_subset_closedBall)
  have hK : IsCompact (Metric.closedBall (0 : E4) 1) := isCompact_closedBall (0 : E4) 1
  have hTend := mollLp_tendsto hδ (ha0.toLp (O.indicator a))
  have hDiffTend : Tendsto (fun n => ‖mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)‖)
      atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hTend
  have hConstTend : Tendsto (fun n =>
      mulBoundConst * ‖mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)‖ *
        (eLpNorm b 2 ν).toReal)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := mulBoundConst)).mul hDiffTend).mul
      (tendsto_const_nhds (x := (eLpNorm b 2 ν).toReal))
    simpa only [mul_zero, zero_mul] using h1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(Metric.tendsto_nhds.mp hConstTend) ε hε] with n hn
  have hmLp : MemLp (mollify hδ n (O.indicator a)) 2 ν :=
    ((mollify_smooth hδ n (ha0.locallyIntegrable (by norm_num))).continuous.memLp_of_hasCompactSupport
      (mollify_hasCompactSupport hδ n hK hSupp)).mono_measure Measure.restrict_le_self
  have hInt1 := (l2_matrix_mul_norm_integral_le hmLp hb).1
  have hInt2 := (l2_matrix_mul_norm_integral_le ha hb).1
  have hBound := (l2_matrix_mul_norm_integral_le (hmLp.sub ha) hb).2
  have hSubEq : (∫ x, mollify hδ n (O.indicator a) x * b x ∂ν) - (∫ x, a x * b x ∂ν) =
      ∫ x, (mollify hδ n (O.indicator a) x - a x) * b x ∂ν := by
    rw [← integral_sub hInt1 hInt2]
    exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have hAeDiff : (fun x => mollify hδ n (O.indicator a) x - a x) =ᵐ[ν]
      fun x => (mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)) x := by
    have h1 := ae_restrict_of_ae (s := O) (mollLp_ae hδ n ha0 hK hSupp)
    have h2 := ae_restrict_of_ae (s := O) ha0.coeFn_toLp
    have h3 := ae_restrict_of_ae (s := O)
      (Lp.coeFn_sub (mollLp hδ n (ha0.toLp (O.indicator a))) (ha0.toLp (O.indicator a)))
    filter_upwards [h1, h2, h3, ae_restrict_mem hO.measurableSet] with x hx1 hx2 hx3 hxO
    rw [hx3, Pi.sub_apply, hx1, hx2, Set.indicator_of_mem hxO]
  have hELpLe : (eLpNorm (fun x => mollify hδ n (O.indicator a) x - a x) 2 ν).toReal ≤
      ‖mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)‖ := by
    rw [eLpNorm_congr_ae hAeDiff, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  rw [dist_eq_norm, hSubEq]
  have hStep : ‖∫ x, (mollify hδ n (O.indicator a) x - a x) * b x ∂ν‖ ≤
      mulBoundConst * ‖mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)‖ *
        (eLpNorm b 2 ν).toReal :=
    hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hELpLe mulBoundConst_pos.le) ENNReal.toReal_nonneg)
  have hSmall : mulBoundConst * ‖mollLp hδ n (ha0.toLp (O.indicator a)) - ha0.toLp (O.indicator a)‖ *
      (eLpNorm b 2 ν).toReal < ε :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hn)
  exact hStep.trans_lt hSmall

end WeakProduct

theorem the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative :
    ExpectedActualBoundedWeakMatrixProductKeepsItsOrderedDerivative := by
  intro O p f g P Q i hO hOB hp ν hf hg hP hQ hfWeak hgWeak
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  have h2p : (2 : ℝ≥0∞) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have h1p : (1 : ℝ≥0∞) ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h2p
  have hProdTop : MemLp (fun x => f x * g x) ⊤ ν := memLp_matrix_mul_top hf hg
  have hDerivP : MemLp (fun x => P x * g x + f x * Q x) p ν :=
    (memLp_matrix_mul_right_top hP hg).add (memLp_matrix_mul_left_top hf hQ)
  refine ⟨hProdTop, hDerivP, ?_⟩
  intro φ hφ hcs hsupp
  refine ⟨(integrable_smul_of_memLp_one hφ.continuous hcs (hDerivP.integrable h1p)).norm,
    (integrable_smul_of_memLp_one (direction_continuous hφ i) (direction_hasCompactSupport hcs i)
      ((hProdTop.mono_exponent le_top).integrable le_rfl)).norm, ?_⟩
  obtain ⟨δ, hδ, hThick⟩ := hcs.exists_thickening_subset_open hO hsupp
  have hP2 : MemLp P 2 ν := hP.mono_exponent h2p
  have hQ2 : MemLp Q 2 ν := hQ.mono_exponent h2p
  have hf2 : MemLp f 2 ν := hf.mono_exponent le_top
  have hf0 : MemLp (O.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hO.measurableSet).2 hf2
  have hP0 : MemLp (O.indicator P) 2 volume :=
    (memLp_indicator_iff_restrict hO.measurableSet).2 hP2
  have hφg2 : MemLp (fun x => φ x • g x) 2 ν := by
    obtain ⟨M, _, hM⟩ := compact_continuous_bound hφ.continuous hcs
    exact (hg.mono_exponent le_top).of_le_mul (c := M)
      (hφ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hφQ2 : MemLp (fun x => φ x • Q x) 2 ν := by
    obtain ⟨M, _, hM⟩ := compact_continuous_bound hφ.continuous hcs
    exact hQ2.of_le_mul (c := M)
      (hφ.continuous.aestronglyMeasurable.smul hQ2.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hdφg2 : MemLp (fun x => direction φ i x • g x) 2 ν := by
    obtain ⟨M, _, hM⟩ :=
      compact_continuous_bound (direction_continuous hφ i) (direction_hasCompactSupport hcs i)
    exact (hg.mono_exponent le_top).of_le_mul (c := M)
      ((direction_continuous hφ i).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hStage (n : ℕ) :
      (∫ x, mollify hδ n (O.indicator P) x * (φ x • g x) ∂ν) +
        (∫ x, mollify hδ n (O.indicator f) x * (φ x • Q x) ∂ν) =
      -(∫ x, mollify hδ n (O.indicator f) x * (direction φ i x • g x) ∂ν) := by
    let fn := mollify hδ n (O.indicator f)
    let Pn := mollify hδ n (O.indicator P)
    let Ψ (x : E4) : Matrix2 := φ x • fn x
    have hfnSmooth : ContDiff ℝ ∞ fn := mollify_smooth hδ n (hf0.locallyIntegrable (by norm_num))
    have hΨSmooth : ContDiff ℝ ∞ Ψ := hφ.smul hfnSmooth
    have hΨcs : HasCompactSupport Ψ := hcs.smul_right
    have hΨsupp : tsupport Ψ ⊆ O := (tsupport_smul_subset_left φ fn).trans hsupp
    have hBallIn (x : E4) (hx : x ∈ tsupport φ) :
        Metric.closedBall x (mollRadius δ n) ⊆ O := by
      intro y hy
      apply hThick
      exact Metric.mem_thickening_iff.2 ⟨x, hx,
        (Metric.mem_closedBall.mp hy).trans_lt (mollRadius_lt hδ n)⟩
    have hDirΨ (x : E4) : direction Ψ i x = direction φ i x • fn x + φ x • Pn x := by
      have h1 := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := (hfnSmooth.differentiable (by simp) x).hasFDerivAt
      have hProd : direction Ψ i x = direction φ i x • fn x + φ x • direction fn i x := by
        change fderiv ℝ (φ • fn) x (S4StereographicMetric.basis i) = _
        rw [(h1.smul h2).fderiv]
        simp [direction, add_comm]
      rw [hProd]
      by_cases hx : x ∈ tsupport φ
      · rw [mollify_direction_eq hδ n hO hf0 hfWeak (hBallIn x hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
    have hIbp := matrix_test_ibp hOB hg hQ2 hgWeak hΨSmooth hΨcs hΨsupp
    have hK : IsCompact (Metric.closedBall (0 : E4) 1) := isCompact_closedBall (0 : E4) 1
    have hfn2 : MemLp fn 2 ν :=
      (hfnSmooth.continuous.memLp_of_hasCompactSupport
        (mollify_hasCompactSupport hδ n hK
          (Set.support_indicator_subset.trans (hOB.trans Metric.ball_subset_closedBall)))).mono_measure
        Measure.restrict_le_self
    have hPn2 : MemLp Pn 2 ν :=
      ((mollify_smooth hδ n (hP0.locallyIntegrable (by norm_num))).continuous.memLp_of_hasCompactSupport
        (mollify_hasCompactSupport hδ n hK
          (Set.support_indicator_subset.trans (hOB.trans Metric.ball_subset_closedBall)))).mono_measure
        Measure.restrict_le_self
    have hInt1 : Integrable (fun x => fn x * (direction φ i x • g x)) ν :=
      (l2_matrix_mul_norm_integral_le hfn2 hdφg2).1
    have hInt2 : Integrable (fun x => Pn x * (φ x • g x)) ν :=
      (l2_matrix_mul_norm_integral_le hPn2 hφg2).1
    have hR : (fun x => direction Ψ i x * g x) =
        fun x => fn x * (direction φ i x • g x) + Pn x * (φ x • g x) := by
      funext x
      rw [hDirΨ x, add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    have hL : (fun x => Ψ x * Q x) = fun x => fn x * (φ x • Q x) := by
      funext x
      simp only [Ψ, smul_mul_assoc, mul_smul_comm]
    rw [hL, hR, integral_add hInt1 hInt2] at hIbp
    exact eq_neg_of_add_eq_zero_left (by
      rw [hIbp]
      abel)
  have hLimL :=
    (tendsto_integral_mul_right_of_moll hδ hO hOB hP2 hφg2).add
      (tendsto_integral_mul_right_of_moll hδ hO hOB hf2 hφQ2)
  have hLimR := (tendsto_integral_mul_right_of_moll hδ hO hOB hf2 hdφg2).neg
  have hEqLim := tendsto_nhds_unique (hLimL.congr hStage) hLimR
  have hIntA : Integrable (fun x => P x * (φ x • g x)) ν :=
    (l2_matrix_mul_norm_integral_le hP2 hφg2).1
  have hIntB : Integrable (fun x => f x * (φ x • Q x)) ν :=
    (l2_matrix_mul_norm_integral_le hf2 hφQ2).1
  have hLHS : (∫ x, φ x • (P x * g x + f x * Q x) ∂ν) =
      (∫ x, P x * (φ x • g x) ∂ν) + ∫ x, f x * (φ x • Q x) ∂ν := by
    rw [← integral_add hIntA hIntB]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [smul_add, ← mul_smul_comm, ← mul_smul_comm])
  have hRHS : (∫ x, direction φ i x • (f x * g x) ∂ν) =
      ∫ x, f x * (direction φ i x • g x) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x => (mul_smul_comm _ _ _).symm)
  rw [hLHS, hRHS]
  exact hEqLim

/-! Theorem 4: Weak product row of the relative gauge `U W⁻¹`. -/

theorem the_actual_relative_gauge_has_its_original_weak_product_row :
    ExpectedActualRelativeGaugeHasItsOriginalWeakProductRow := by
  intro O G H U W hO hOB hGWeak hHWeak hU hW
  obtain ⟨hUTop, hG⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap O G U hO hOB hGWeak hU
  obtain ⟨hWTop, hH⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap O H W hO hOB hHWeak hW
  have hWInvEq : (fun x => (↑((W x)⁻¹ : SU2) : Matrix2)) = fun x => star (W x : Matrix2) :=
    funext fun x => su2_inv_eq_star (W x)
  have hWInvTop : MemLp (fun x => (↑((W x)⁻¹ : SU2) : Matrix2)) ⊤ (volume.restrict O) := by
    rw [hWInvEq]
    exact memLp_star hWTop
  have hValEq : overlapGaugeValue U W = fun x => (U x : Matrix2) * (↑((W x)⁻¹ : SU2) : Matrix2) :=
    funext fun x => rfl
  refine ⟨hValEq ▸ memLp_matrix_mul_top hUTop hWInvTop, fun i => ?_⟩
  have hQStar2 : MemLp (fun x => star (H.2.1 i x)) 2 (volume.restrict O) := memLp_star (hH i).1
  have hWInvWeak : overlapWeakDerivative O (fun x => (↑((W x)⁻¹ : SU2) : Matrix2))
      (fun x => star (H.2.1 i x)) i := by
    rw [hWInvEq]
    exact the_actual_weak_matrix_star_keeps_its_transposed_derivative O
      (fun x => (W x : Matrix2)) (fun x => H.2.1 i x) i (hH i).2
  have hProd := the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
    O 2 (fun x => (U x : Matrix2)) (fun x => (↑((W x)⁻¹ : SU2) : Matrix2))
    (fun x => G.2.1 i x) (fun x => star (H.2.1 i x)) i hO hOB (Or.inl rfl)
    hUTop hWInvTop (hG i).1 hQStar2 (hG i).2 hWInvWeak
  exact ⟨hProd.2.1, hProd.2.2⟩

/-! Theorem 5 & 6: Star row algebra and cancellation of the common connection `A`. -/

theorem the_actual_gauge_star_row_recovers_its_inverse_derivative :
    ExpectedActualGaugeStarRowRecoversItsInverseDerivative := by
  intro U A a P hP
  rw [hP, star_sub, star_mul, star_mul, star_matrixRead A, star_matrixRead a,
    ← su2_inv_eq_star U]
  simp only [mul_sub, sub_mul, mul_assoc, su2_inv_mul_cancel_left, su2_mul_inv_self,
    mul_one, neg_mul, mul_neg, sub_neg_eq_add, neg_sub]
  abel

theorem the_actual_two_gauge_rows_cancel_the_same_original_connection :
    ExpectedActualTwoGaugeRowsCancelTheSameOriginalConnection := by
  intro O U W A a b P Q hP hQ
  filter_upwards [hP, hQ] with x hPx hQx i
  have hStarQ := the_actual_gauge_star_row_recovers_its_inverse_derivative
    (W x) (A i x) (b i x) (Q i x) (hQx i)
  change P i x * (↑((W x)⁻¹ : SU2) : Matrix2) + (U x : Matrix2) * star (Q i x) =
    ((U x : Matrix2) * (↑((W x)⁻¹ : SU2) : Matrix2)) * matrixRead (b i x) -
      matrixRead (a i x) * ((U x : Matrix2) * (↑((W x)⁻¹ : SU2) : Matrix2))
  rw [hStarQ, hPx i, hQx i]
  simp only [mul_sub, sub_mul, mul_assoc, su2_inv_mul_cancel_left, su2_mul_inv_self,
    mul_one, neg_sub]
  abel

/-! Theorem 7, 8, 9, 10: W^{1,∞} first jet, ordered W^{2,6} second rows, assembly and restriction. -/

theorem the_actual_relative_rows_are_its_bounded_weak_first_jet :
    ExpectedActualRelativeRowsAreItsBoundedWeakFirstJet := by
  intro O h a b D _hO hOB ν hh hab hD
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  refine ⟨hh.mono_exponent le_top, fun i => ?_⟩
  have hRowTop : MemLp (overlapRelativeRow h a b i) ⊤ ν :=
    (memLp_matrix_mul_top hh (memLp_matrixRead (hab i).2)).sub
      (memLp_matrix_mul_top (memLp_matrixRead (hab i).1) hh)
  exact ⟨hRowTop, hRowTop.mono_exponent le_top,
    overlapWeakDerivative_congr_right (hD i).1 (hD i).2⟩

theorem the_actual_relative_first_row_differentiates_to_its_ordered_second_row :
    ExpectedActualRelativeFirstRowDifferentiatesToItsOrderedSecondRow := by
  intro O h a b J K hO hOB ν hh hab hFirst hJK
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  refine ⟨hh.mono_exponent le_top, hFirst, fun j i => ?_⟩
  have haTop : MemLp (fun x => matrixRead (a i x)) ⊤ ν := memLp_matrixRead (hab i).1
  have hbTop : MemLp (fun x => matrixRead (b i x)) ⊤ ν := memLp_matrixRead (hab i).2
  have hJ6 : MemLp (fun x => matrixRead (J j i x)) 6 ν := memLp_matrixRead (hJK j i).1
  have hK6 : MemLp (fun x => matrixRead (K j i x)) 6 ν := memLp_matrixRead (hJK j i).2.1
  have hLeft := the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
    O 6 h (fun x => matrixRead (b i x)) (overlapRelativeRow h a b j)
    (fun x => matrixRead (K j i x)) j hO hOB (Or.inr rfl)
    hh hbTop (hFirst j).1 hK6 (hFirst j).2 (hJK j i).2.2.2
  have hRight := the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
    O 6 (fun x => matrixRead (a i x)) h (fun x => matrixRead (J j i x))
    (overlapRelativeRow h a b j) j hO hOB (Or.inr rfl)
    haTop hh hJ6 (hFirst j).1 (hJK j i).2.2.1 (hFirst j).2
  have hEqSecond : (fun x =>
      (overlapRelativeRow h a b j x * matrixRead (b i x) + h x * matrixRead (K j i x)) -
      (matrixRead (J j i x) * h x + matrixRead (a i x) * overlapRelativeRow h a b j x)) =
      overlapRelativeSecondRow h a b J K j i := by
    funext x
    unfold overlapRelativeSecondRow
    abel
  have hSubMem : MemLp (overlapRelativeSecondRow h a b J K j i) 6 ν := by
    rw [← hEqSecond]
    exact hLeft.2.1.sub hRight.2.1
  have hSubWeak : overlapWeakDerivative O (overlapRelativeRow h a b i)
      (overlapRelativeSecondRow h a b J K j i) j := by
    rw [← hEqSecond]
    exact overlapWeakDerivative_sub hOB hLeft.1 hRight.1
      (hLeft.2.1.mono_exponent (by norm_num)) (hRight.2.1.mono_exponent (by norm_num))
      hLeft.2.2 hRight.2.2
  exact ⟨hSubMem, hSubWeak⟩

theorem the_same_actual_two_coulomb_gauges_return_their_relative_w26 :
    ExpectedActualTwoCoulombGaugesReturnTheirSameRelativeW26 := by
  intro O G H U W A a b J K hO hOB hGWeak hHWeak hU hW hGP hHQ _ν hab hJK
  have hLe : (volume : Measure E4).restrict O ≤ μ := restrict_le_ball hOB
  obtain ⟨hValTop, hProdRow⟩ :=
    the_actual_relative_gauge_has_its_original_weak_product_row O G H U W hO hOB hGWeak hHWeak hU hW
  have hCancel := the_actual_two_gauge_rows_cancel_the_same_original_connection
    O U W A a b (fun i x => G.2.1 i x) (fun i x => H.2.1 i x)
    (ae_mono hLe hGP) (ae_mono hLe hHQ)
  obtain ⟨_, hFirstRows⟩ := the_actual_relative_rows_are_its_bounded_weak_first_jet
    O (overlapGaugeValue U W) a b
    (fun i => overlapGaugeProductRow U W (fun i x => G.2.1 i x) (fun i x => H.2.1 i x) i)
    hO hOB hValTop hab fun i =>
      ⟨(hProdRow i).2, hCancel.mono fun x hx => hx i⟩
  exact the_actual_relative_first_row_differentiates_to_its_ordered_second_row
    O (overlapGaugeValue U W) a b J K hO hOB hValTop hab
    (fun i => ⟨(hFirstRows i).2.1, (hFirstRows i).2.2⟩) hJK

private lemma overlapWeakDerivative_restrict {O O' : Set E4} {f D : E4 → Matrix2} {i : Fin 4}
    (hSub : O' ⊆ O) (h : overlapWeakDerivative O f D i) : overlapWeakDerivative O' f D i := by
  intro φ hφ hcs hsupp
  obtain ⟨hI1, hI2, hInt⟩ := h φ hφ hcs (hsupp.trans hSub)
  refine ⟨hI1.mono_measure (Measure.restrict_mono hSub le_rfl),
    hI2.mono_measure (Measure.restrict_mono hSub le_rfl), ?_⟩
  rw [setIntegral_smul_eq_of_subset hSub hsupp D,
    setIntegral_smul_eq_of_subset hSub ((direction_tsupport_subset i).trans hsupp) f]
  exact hInt

theorem the_actual_relative_w26_returns_the_identical_smaller_overlap_rows :
    ExpectedActualRelativeW26ReturnsTheIdenticalSmallerOverlapRows := by
  intro O O' h a b J K _hO _hO' hSub _hOB hW26
  have hLe : (volume : Measure E4).restrict O' ≤ volume.restrict O :=
    Measure.restrict_mono hSub le_rfl
  exact ⟨hW26.1.mono_measure hLe,
    fun i => ⟨(hW26.2.1 i).1.mono_measure hLe, overlapWeakDerivative_restrict hSub (hW26.2.1 i).2⟩,
    fun j i => ⟨(hW26.2.2 j i).1.mono_measure hLe, overlapWeakDerivative_restrict hSub (hW26.2.2 j i).2⟩⟩

/-! Theorem 11 & 12: Stagewise SU(2) cocycle & deck laws, and pointwise B537 limit. -/

theorem the_actual_relative_transitions_respect_the_literal_deck_action :
    ExpectedActualRelativeTransitionsRespectTheLiteralDeckAction.{u, v} := by
  intro I Γ _ _ _ O U T hT1 hTMul
  refine ⟨fun i j x _ _ => (U i x * (U j x)⁻¹).property,
    fun g i x _ => (U (g • i) (g • x) * T g x * (U i x)⁻¹).property, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x _
    change ((U i x * (U i x)⁻¹ : SU2) : Matrix2) = 1
    simp
  · intro i j l x _ _ _
    change (((U i x * (U j x)⁻¹) * (U j x * (U l x)⁻¹) : SU2) : Matrix2) =
      ((U i x * (U l x)⁻¹ : SU2) : Matrix2)
    congr 1
    group
  · intro i x _
    change ((U ((1 : Γ) • i) ((1 : Γ) • x) * T 1 x * (U i x)⁻¹ : SU2) : Matrix2) = 1
    rw [one_smul, one_smul, hT1 x, mul_one, mul_inv_cancel]
    rfl
  · intro g d i x _
    change ((U ((g * d) • i) ((g * d) • x) * T (g * d) x * (U i x)⁻¹ : SU2) : Matrix2) =
      (((U (g • (d • i)) (g • (d • x)) * T g (d • x) * (U (d • i) (d • x))⁻¹) *
        (U (d • i) (d • x) * T d x * (U i x)⁻¹) : SU2) : Matrix2)
    congr 1
    rw [mul_smul, mul_smul, hTMul g d x]
    group
  · intro g i j x _ _
    change (((U (g • i) (g • x) * T g x * (U i x)⁻¹) * (U i x * (U j x)⁻¹) : SU2) : Matrix2) =
      (((U (g • i) (g • x) * (U (g • j) (g • x))⁻¹) *
        (U (g • j) (g • x) * T g x * (U j x)⁻¹) : SU2) : Matrix2)
    congr 1
    group

theorem the_actual_relative_gauge_limits_keep_the_original_cocycle_and_deck_laws :
    ExpectedActualRelativeGaugeLimitsKeepTheOriginalCocycleAndDeckLaws.{u, v} := by
  intro I Γ _ _ _ O U T h k hShift hT1 hTMul hLim kLim
  exact SameFundamentalCyclicCocycleLimit.same_fundamental_matrix_limit_preserves_cocycle_and_deck_laws
    E4 I Γ O
    (fun n i j => overlapGaugeValue (U n i) (U n j))
    (fun n => overlapDeckValue (U n) T)
    h k hShift hLim kLim
    (fun n => the_actual_relative_transitions_respect_the_literal_deck_action I Γ O (U n) T hT1 hTMul)

end KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

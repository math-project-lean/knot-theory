import KnotHolonomy.ProofExecution20261113.OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

universe u v w

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix FrameColumn)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (actualPolarComparison actualPolarTest IsNativeProjection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

def StrongSixOn {E : Type u} [NormedAddCommGroup E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) : Prop :=
  let μ := (volume : Measure E4).restrict W
  (∀ n, MemLp (f n) 6 μ) ∧ MemLp F 6 μ ∧
  Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 μ) atTop (𝓝 0)

def WeakDirectionalRow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (i : Fin 4) (f D : E4 → E) : Prop :=
  let μ := (volume : Measure E4).restrict W
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
    Integrable (fun x => φ x • D x) μ ∧ Integrable (fun x => direction φ i x • f x) μ ∧
    (∫ x, φ x • D x ∂μ) = -(∫ x, direction φ i x • f x ∂μ)

def WeakFirstJet {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (f : E4 → E) (D : Fin 4 → E4 → E) : Prop :=
  let μ := (volume : Measure E4).restrict W
  MemLp f 6 μ ∧ ∀ i, MemLp (D i) 6 μ ∧ WeakDirectionalRow W i f (D i)

def WeakSecondJet {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (f : E4 → E) (D : Fin 4 → E4 → E) (J : Fin 4 → Fin 4 → E4 → E) : Prop :=
  WeakFirstJet W f D ∧ ∀ i, WeakFirstJet W (D i) (fun j => J j i)

def derivativeRow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E4 → E) (i : Fin 4) (x : E4) : E :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

def SmoothFirstApproximation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) (D : Fin 4 → E4 → E) : Prop :=
  (∀ n, ContDiffOn ℝ ∞ (f n) W) ∧ TendstoUniformlyOn f F atTop W ∧
  StrongSixOn W f F ∧ ∀ i, StrongSixOn W (fun n => derivativeRow (f n) i) (D i)

def SmoothSecondApproximation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) (D : Fin 4 → E4 → E)
    (J : Fin 4 → Fin 4 → E4 → E) : Prop :=
  SmoothFirstApproximation W f F D ∧
  (∀ i, TendstoUniformlyOn (fun n => derivativeRow (f n) i) (D i) atTop W) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ∀ i, ‖derivativeRow (f n) i x‖ ≤ M ∧ ‖D i x‖ ≤ M) ∧
  ∀ j i, StrongSixOn W (fun n => derivativeRow (derivativeRow (f n) i) j) (J j i)

def chainFirst {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (f : E4 → E) (D : Fin 4 → E4 → E) (i : Fin 4) (x : E4) : F :=
  fderiv ℝ g (f x) (D i x)

def chainSecond {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (f : E4 → E) (D : Fin 4 → E4 → E) (J : Fin 4 → Fin 4 → E4 → E)
    (j i : Fin 4) (x : E4) : F :=
  fderiv ℝ (fderiv ℝ g) (f x) (D j x) (D i x) + fderiv ℝ g (f x) (J j i x)


private def ExpectedActualSupportedTestIntegralTendsAlongTheSameStrongLpSix : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) (φ : E4 → ℝ),
    IsOpen W → StrongSixOn W f F → Continuous φ → HasCompactSupport φ →
    let μ := (volume : Measure E4).restrict W
    (∀ n, Integrable (fun x => φ x • f n x) μ) ∧ Integrable (fun x => φ x • F x) μ ∧
      Tendsto (fun n => ∫ x, φ x • f n x ∂μ) atTop (𝓝 (∫ x, φ x • F x ∂μ))

private def ExpectedActualStrongLpSixClosesItsSameDirectionalWeakGraph : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Set E4) (i : Fin 4) (f D : ℕ → E4 → E) (F G : E4 → E),
    IsOpen W → StrongSixOn W f F → StrongSixOn W D G →
    (∀ n, WeakDirectionalRow W i (f n) (D n)) → WeakDirectionalRow W i F G

private def ExpectedActualSmoothApproximantsKeepTheirSameFirstWeakJet : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) (D : Fin 4 → E4 → E),
    IsOpen W → SmoothFirstApproximation W f F D → WeakFirstJet W F D

private def ExpectedActualSmoothApproximantsKeepTheirSameOrderedSecondWeakJet : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E)
    (D : Fin 4 → E4 → E) (J : Fin 4 → Fin 4 → E4 → E),
    IsOpen W → SmoothSecondApproximation W f F D J → WeakSecondJet W F D J

private def ExpectedActualUniformCoefficientsMultiplyTheSameStrongLpSixValues : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set E4) (B : ℕ → E4 → E →L[ℝ] F) (C : E4 → E →L[ℝ] F)
    (f : ℕ → E4 → E) (a : E4 → E) (M : ℝ),
    IsOpen W → StrongSixOn W f a → (∀ n, ContinuousOn (B n) W) → ContinuousOn C W →
    (∀ n x, x ∈ W → ‖B n x‖ ≤ M) → (∀ x ∈ W, ‖C x‖ ≤ M) →
    TendstoUniformlyOn B C atTop W →
    StrongSixOn W (fun n x => B n x (f n x)) (fun x => C x (a x))

private def ExpectedActualSmoothCompositionHasItsSameOrderedTwoDirectionalRows : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set E4) (S : Set E) (f : E4 → E) (g : E → F),
    let D := derivativeRow f
    let J := fun j i => derivativeRow (D i) j
    IsOpen W → IsOpen S → MapsTo f W S → ContDiffOn ℝ ∞ f W → ContDiffOn ℝ ∞ g S →
    (∀ i x, x ∈ W → derivativeRow (g ∘ f) i x = chainFirst g f D i x) ∧
    ∀ j i x, x ∈ W → derivativeRow (derivativeRow (g ∘ f) i) j x = chainSecond g f D J j i x

private def ExpectedActualCompactSpectralValuesControlTheSameTwoDifferentialOperators : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C S : Set E) (g : E → F),
    IsCompact C → IsOpen S → C ⊆ S → ContDiffOn ℝ ∞ g S →
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ C, ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) ∧
      UniformContinuousOn g C ∧ UniformContinuousOn (fderiv ℝ g) C ∧
      UniformContinuousOn (fderiv ℝ (fderiv ℝ g)) C

private def ExpectedActualSmoothChainPassesToItsIdenticalLocalWeakSecondJet : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (W : Set E4) (C S : Set E) (g : E → F) (f : ℕ → E4 → E) (a : E4 → E)
    (D : Fin 4 → E4 → E) (J : Fin 4 → Fin 4 → E4 → E),
    IsOpen W → Bornology.IsBounded W → IsCompact C → IsOpen S → C ⊆ S →
    ContDiffOn ℝ ∞ g S → (∀ n, MapsTo (f n) W C) → MapsTo a W C →
    SmoothSecondApproximation W f a D J →
    SmoothSecondApproximation W (fun n => g ∘ f n) (g ∘ a) (chainFirst g a D) (chainSecond g a D J) ∧
    WeakSecondJet W (g ∘ a) (chainFirst g a D) (chainSecond g a D J)

private def ExpectedActualSmoothBilinearProductKeepsItsSameOrderedWeakJet : Prop :=
  ∀ (E : Type u) (F : Type v) (G : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (W : Set E4) (L : E →L[ℝ] F →L[ℝ] G)
    (f : ℕ → E4 → E) (g : ℕ → E4 → F) (A : E4 → E) (B : E4 → F)
    (DA : Fin 4 → E4 → E) (DB : Fin 4 → E4 → F)
    (JA : Fin 4 → Fin 4 → E4 → E) (JB : Fin 4 → Fin 4 → E4 → F),
    let V := fun x => L (A x) (B x)
    let DV := fun i x => L (DA i x) (B x) + L (A x) (DB i x)
    let JV := fun j i x =>
      L (JA j i x) (B x) + L (DA i x) (DB j x) + L (DA j x) (DB i x) + L (A x) (JB j i x)
    IsOpen W → Bornology.IsBounded W →
    (∀ i, ContinuousOn (DA i) W ∧ ContinuousOn (DB i) W) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖A x‖ ≤ M ∧ ‖B x‖ ≤ M ∧ ∀ i, ‖DA i x‖ ≤ M ∧ ‖DB i x‖ ≤ M) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖f n x‖ ≤ M ∧ ‖g n x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (f n) i x‖ ≤ M ∧ ‖derivativeRow (g n) i x‖ ≤ M) →
    SmoothSecondApproximation W f A DA JA → SmoothSecondApproximation W g B DB JB →
    SmoothSecondApproximation W (fun n x => L (f n x) (g n x)) V DV JV ∧ WeakSecondJet W V DV JV

private def ExpectedActualWeakPolarComparisonHasItsIdenticalFixedQSecondJet : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (W : Set E4)
    (C : Set (AmbientMatrix I × AmbientMatrix I))
    (p : ℕ → E4 → AmbientMatrix I) (P Q : E4 → AmbientMatrix I)
    (D : Fin 4 → E4 → (AmbientMatrix I × AmbientMatrix I))
    (J : Fin 4 → Fin 4 → E4 → (AmbientMatrix I × AmbientMatrix I)),
    let a := fun x => (P x, Q x)
    let g := fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarComparison pq.1 pq.2
    let V := fun x => actualPolarComparison (P x) (Q x)
    IsOpen W → Bornology.IsBounded W → IsCompact C →
    (∀ y ∈ C, ‖actualPolarTest y.1 y.2‖ < 1) →
    (∀ n, MapsTo (fun x => (p n x, Q x)) W C) → MapsTo a W C →
    SmoothSecondApproximation W (fun n x => (p n x, Q x)) a D J →
    SmoothSecondApproximation W (fun n x => actualPolarComparison (p n x) (Q x)) V
      (chainFirst g a D) (chainSecond g a D J) ∧
    WeakSecondJet W V (chainFirst g a D) (chainSecond g a D J)

private def ExpectedActualPolarFrameProductKeepsItsSameWeakJetsAndImage : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (W : Set E4)
    (P Q V : E4 → AmbientMatrix I) (F : E4 → FrameColumn I)
    (v : ℕ → E4 → AmbientMatrix I) (f : ℕ → E4 → FrameColumn I)
    (DV : Fin 4 → E4 → AmbientMatrix I) (DF : Fin 4 → E4 → FrameColumn I)
    (JV : Fin 4 → Fin 4 → E4 → AmbientMatrix I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I),
    let G := fun x => V x * F x
    let DG := fun i x => DV i x * F x + V x * DF i x
    let JG := fun j i x => JV j i x * F x + DV i x * DF j x + DV j x * DF i x + V x * JF j i x
    IsOpen W → Bornology.IsBounded W →
    (∀ x ∈ W, IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1 ∧
      V x = actualPolarComparison (P x) (Q x) ∧ (F x)ᴴ * F x = 1 ∧ F x * (F x)ᴴ = P x) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖V x‖ ≤ M ∧ ‖F x‖ ≤ M ∧ ∀ i, ‖DV i x‖ ≤ M ∧ ‖DF i x‖ ≤ M) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖v n x‖ ≤ M ∧ ‖f n x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (v n) i x‖ ≤ M ∧ ‖derivativeRow (f n) i x‖ ≤ M) →
    (∀ i, ContinuousOn (DV i) W ∧ ContinuousOn (DF i) W) →
    SmoothSecondApproximation W v V DV JV → SmoothSecondApproximation W f F DF JF →
    WeakSecondJet W G DG JG ∧
      ∀ x ∈ W, (G x)ᴴ * G x = 1 ∧ G x * (G x)ᴴ = Q x ∧ (V x)ᴴ * G x = F x

private def ExpectedActualWeakUnitaryGaugeCarriesTheSameNativeConnectionRow : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (g : ℕ → E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2) (H : Fin 4 → Fin 4 → E4 → Matrix2)
    (a : ℕ → Fin 4 → E4 → Matrix2) (A : Fin 4 → E4 → Matrix2)
    (J : Fin 4 → Fin 4 → E4 → Matrix2),
    let u := fun x => (k x : Matrix2)
    let B := fun i x => (u x * A i x - D i x) * (u x)ᴴ
    let L := fun j i x => (D j x * A i x + u x * J j i x - H j i x) * (u x)ᴴ +
      (u x * A i x - D i x) * (D j x)ᴴ
    IsOpen W → Bornology.IsBounded W →
    (∀ i, ContinuousOn (D i) W) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖u x‖ ≤ M ∧ ∀ i, ‖D i x‖ ≤ M ∧ ‖A i x‖ ≤ M) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖g n x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (g n) i x‖ ≤ M ∧ ‖a n i x‖ ≤ M) →
    SmoothSecondApproximation W g u D H →
    (∀ i, SmoothFirstApproximation W (fun n => a n i) (A i) (fun j => J j i)) →
    (∀ i, WeakFirstJet W (B i) (fun j => L j i)) ∧
    ∀ i x, x ∈ W → B i x * u x = u x * A i x - D i x

private theorem restricted_finite_of_bounded {W : Set E4} (hW : Bornology.IsBounded W) :
    IsFiniteMeasure ((volume : Measure E4).restrict W) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hW.measure_lt_top⟩

private theorem support_smul_subset {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E4 → ℝ) (f : E4 → E) :
    Function.support (fun x => φ x • f x) ⊆ tsupport φ :=
  (fun x hx => subset_tsupport φ (fun h => hx (by simp [h])))

private theorem norm_bound_of_compact_test {φ : E4 → ℝ} (hφ : Continuous φ)
    (hK : HasCompactSupport φ) : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hφ.norm.continuousOn).bddAbove
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private theorem test_smul_memLp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure E4} {f : E4 → E} (hf : MemLp f 6 μ) {φ : E4 → ℝ} (hφ : Continuous φ)
    {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) :
    MemLp (fun x => φ x • f x) 6 μ := by
  apply (hf.const_smul M).of_le (hφ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  exact (norm_smul_le (φ x) (f x)).trans
    (by rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_right ((hM x).trans (le_abs_self M)) (norm_nonneg _))

private theorem supported_test_integrable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure E4} [IsFiniteMeasureOnCompacts μ] {f : E4 → E} (hf : MemLp f 6 μ)
    {φ : E4 → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ) :
    Integrable (fun x => φ x • f x) μ := by
  obtain ⟨M, hM⟩ := norm_bound_of_compact_test hφ hK
  let : IsFiniteMeasure (μ.restrict (tsupport φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (integrableOn_iff_integrable_of_support_subset (support_smul_subset φ f)).mp
    ((test_smul_memLp (hf.restrict _) hφ hM).integrable (by norm_num))

theorem the_actual_supported_test_integral_tends_along_the_same_strong_lp_six :
    ExpectedActualSupportedTestIntegralTendsAlongTheSameStrongLpSix.{u} := by
  intro E _ _ _ W f F φ _ hStrong hφ hK μ
  rcases hStrong with ⟨hFn, hF, hlim⟩
  obtain ⟨M, hM⟩ := norm_bound_of_compact_test hφ hK
  let ν := μ.restrict (tsupport φ)
  let : IsFiniteMeasure ν := ⟨by
    change μ.restrict (tsupport φ) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  refine ⟨fun n => supported_test_integrable (hFn n) hφ hK, supported_test_integrable hF hφ hK, ?_⟩
  let g (n : ℕ) (x : E4) := φ x • f n x
  let b (x : E4) := φ x • F x
  have hPull (a : E4 → E) : (∫ x, φ x • a x ∂ν) = ∫ x, φ x • a x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
  change Tendsto (fun n => ∫ x, φ x • f n x ∂μ) atTop (𝓝 (∫ x, φ x • F x ∂μ))
  simp_rw [← hPull]
  apply tendsto_integral_of_L1' b (Eventually.of_forall fun n =>
    (test_smul_memLp ((hFn n).restrict _) hφ hM).integrable (by norm_num))
  let C : ℝ≥0∞ := ν univ ^ (1 - ((6 : ℝ≥0∞).toReal)⁻¹)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν _)
  have hLe (n : ℕ) : eLpNorm (g n - b) 1 ν ≤
      (ENNReal.ofReal M * eLpNorm (fun x => f n x - F x) 6 μ) * C := by
    have hMeas : AEStronglyMeasurable (fun x => φ x • (f n x - F x)) ν :=
      (test_smul_memLp (((hFn n).sub hF).restrict (tsupport φ)) hφ hM).aestronglyMeasurable
    have hClean : g n - b = fun x => φ x • (f n x - F x) := by
      funext x
      exact (smul_sub _ _ _).symm
    rw [hClean]
    have h6 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMeas
      (Eventually.of_forall fun x => (norm_smul_le (φ x) (f n x - F x)).trans
        (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))) (6 : ℝ≥0∞)
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 6) (by norm_num) hMeas
    calc
      _ ≤ eLpNorm (fun x => φ x • (f n x - F x)) 6 ν * C := by
        simpa [C] using h1
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ ENNReal.ofReal M * eLpNorm (fun x => f n x - F x) 6 ν := h6
          _ ≤ _ := by
            gcongr
            exact Measure.restrict_le_self
  have hUpper : Tendsto (fun n => (ENNReal.ofReal M * eLpNorm (fun x => f n x - F x) 6 μ) * C)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => zero_le) hLe

private theorem derivative_row_contDiff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : E4 → E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f i) W :=
  (hf.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem the_actual_strong_lp_six_closes_its_same_directional_weak_graph :
    ExpectedActualStrongLpSixClosesItsSameDirectionalWeakGraph.{u} := by
  intro E _ _ _ W i f D F G hW hf hD hw φ hφ hK hSupport
  have hsmooth : Continuous (fun x => direction φ i x) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hCompact : HasCompactSupport (fun x => direction φ i x) := hK.fderiv_apply _ _
  obtain ⟨_, hL, hLT⟩ :=
    the_actual_supported_test_integral_tends_along_the_same_strong_lp_six E W D G φ
      hW hD hφ.continuous hK
  obtain ⟨_, hR, hRT⟩ :=
    the_actual_supported_test_integral_tends_along_the_same_strong_lp_six E W f F
      (fun x => direction φ i x) hW hf hsmooth hCompact
  refine ⟨hL, hR, tendsto_nhds_unique hLT ?_⟩
  apply hRT.neg.congr'
  exact Eventually.of_forall fun n => ((hw n φ hφ hK hSupport).2.2).symm

private theorem smooth_directional_row {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : Set E4} {f : E4 → E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (i : Fin 4) (h0 : MemLp f 6 (volume.restrict W))
    (h1 : MemLp (derivativeRow f i) 6 (volume.restrict W)) :
    WeakDirectionalRow W i f (derivativeRow f i) := by
  intro φ hφ hK hSupport
  let μ : Measure E4 := volume.restrict W
  have hsmooth : Continuous (fun x => direction φ i x) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hK' : HasCompactSupport (fun x => direction φ i x) := hK.fderiv_apply _ _
  have hSupport' : tsupport (fun x => direction φ i x) ⊆ W :=
    fun x hx => hSupport (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) hx)
  have hLift (ψ : E4 → ℝ) (g : E4 → E) (hψ : tsupport ψ ⊆ W) :
      (∀ x, x ∉ W → ψ x • g x = 0) :=
    fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h)), zero_smul]
  have hInt (ψ : E4 → ℝ) (g : E4 → E) (hψ : tsupport ψ ⊆ W)
      (h : Integrable (fun x => ψ x • g x) μ) : Integrable (fun x => ψ x • g x) volume :=
    (integrableOn_iff_integrable_of_support_subset ((support_smul_subset ψ g).trans hψ)).mp h
  have hLeft := supported_test_integrable h1 hφ.continuous hK
  have hRight := supported_test_integrable h0 hsmooth hK'
  have hBase := supported_test_integrable h0 hφ.continuous hK
  refine ⟨hLeft, hRight, ?_⟩
  change (∫ x, φ x • derivativeRow f i x ∂(volume.restrict W)) =
    -(∫ x, direction φ i x • f x ∂(volume.restrict W))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hLift φ _ hSupport),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hLift (fun x => direction φ i x) _ hSupport')]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hInt _ _ hSupport' hRight) (hInt _ _ hSupport hLeft) (hInt _ _ hSupport hBase)
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (hW.mem_nhds (hSupport hx))).differentiableAt (by simp))

theorem the_actual_smooth_approximants_keep_their_same_first_weak_jet :
    ExpectedActualSmoothApproximantsKeepTheirSameFirstWeakJet.{u} := by
  intro E _ _ _ W f F D hW ha
  refine ⟨ha.2.2.1.2.1, fun i => ⟨(ha.2.2.2 i).2.1, ?_⟩⟩
  exact the_actual_strong_lp_six_closes_its_same_directional_weak_graph E W i f
    (fun n => derivativeRow (f n) i) F (D i) hW ha.2.2.1 (ha.2.2.2 i)
    (fun n => smooth_directional_row hW (ha.1 n) i (ha.2.2.1.1 n) ((ha.2.2.2 i).1 n))

private theorem row_approximation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : ℕ → E4 → E} {F : E4 → E} {D : Fin 4 → E4 → E}
    {J : Fin 4 → Fin 4 → E4 → E} (hW : IsOpen W) (h : SmoothSecondApproximation W f F D J)
    (i : Fin 4) :
    SmoothFirstApproximation W (fun n => derivativeRow (f n) i) (D i) (fun j => J j i) :=
  ⟨fun n => derivative_row_contDiff hW (h.1.1 n) i, h.2.1 i, h.1.2.2.2 i, fun j => h.2.2.2 j i⟩

theorem the_actual_smooth_approximants_keep_their_same_ordered_second_weak_jet :
    ExpectedActualSmoothApproximantsKeepTheirSameOrderedSecondWeakJet.{u} := by
  intro E _ _ _ W f F D J hW h
  exact ⟨the_actual_smooth_approximants_keep_their_same_first_weak_jet E W f F D hW h.1,
    fun i => the_actual_smooth_approximants_keep_their_same_first_weak_jet E W
      (fun n => derivativeRow (f n) i) (D i) (fun j => J j i) hW (row_approximation hW h i)⟩


private theorem tendsto_zero_of_uniform_upper {z : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hz : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, z n ≤ K * ENNReal.ofReal δ) :
    Tendsto z atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hmul : Tendsto (fun r : ℝ => K * ENNReal.ofReal r) (𝓝 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))) (Or.inr hK))
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp (hmul.eventually_lt_const hε)
  have hhalf : dist (r / 2) (0 : ℝ) < r := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  exact (hz (r / 2) (by positivity)).mono fun _ hn => hn.trans (hh hhalf).le

private theorem continuous_uniform_strong_six {E : Type u} [NormedAddCommGroup E]
    {W : Set E4} {f : ℕ → E4 → E} {a : E4 → E}
    (ho : IsOpen W) (hb : Bornology.IsBounded W) (hf : ∀ n, ContinuousOn (f n) W)
    (ha : ContinuousOn a W) (hU : TendstoUniformlyOn f a atTop W)
    {M : ℝ} (hfn : ∀ n x, x ∈ W → ‖f n x‖ ≤ M) (han : ∀ x ∈ W, ‖a x‖ ≤ M) :
    StrongSixOn W f a := by
  let μ : Measure E4 := volume.restrict W
  let : IsFiniteMeasure μ := restricted_finite_of_bounded hb
  have hMeas (n : ℕ) : AEStronglyMeasurable (f n) μ := (hf n).aestronglyMeasurable ho.measurableSet
  have hAM : AEStronglyMeasurable a μ := ha.aestronglyMeasurable ho.measurableSet
  refine ⟨fun n => MemLp.of_bound (hMeas n) M ?_, MemLp.of_bound hAM M ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx using hfn n x hx
  · filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx using han x hx
  · let K := μ univ ^ ((6 : ℝ≥0∞).toReal)⁻¹
    have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
    apply tendsto_zero_of_uniform_upper hK
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with n hn
    apply eLpNorm_le_of_ae_bound ((hMeas n).sub hAM)
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    change ‖f n x - a x‖ ≤ δ
    simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le

private theorem strong_six_congr {E : Type u} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {a b : E4 → E}
    (hW : IsOpen W) (h : StrongSixOn W f a) (hf : ∀ n, Set.EqOn (f n) (g n) W)
    (ha : Set.EqOn a b W) : StrongSixOn W g b := by
  let μ : Measure E4 := volume.restrict W
  have hF (n : ℕ) : f n =ᵐ[μ] g n := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hf n hx
  have hA : a =ᵐ[μ] b := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using ha hx
  refine ⟨fun n => (h.1 n).ae_eq (hF n), h.2.1.ae_eq hA, h.2.2.congr ?_⟩
  intro n
  exact eLpNorm_congr_ae ((hF n).sub hA)

private theorem strong_six_add {E : Type u} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {a b : E4 → E}
    (hf : StrongSixOn W f a) (hg : StrongSixOn W g b) :
    StrongSixOn W (fun n x => f n x + g n x) (fun x => a x + b x) := by
  let μ : Measure E4 := volume.restrict W
  refine ⟨fun n => (hf.1 n).add (hg.1 n), hf.2.1.add hg.2.1, ?_⟩
  have hlim : Tendsto (fun n => eLpNorm (fun x => f n x - a x) 6 μ +
      eLpNorm (fun x => g n x - b x) 6 μ) atTop (𝓝 0) := by
    simpa using hf.2.2.add hg.2.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
  intro n
  have he : (fun x => f n x + g n x - (a x + b x)) =
      (fun x => f n x - a x) + (fun x => g n x - b x) := by
    funext x
    simp only [Pi.add_apply]
    abel
  change eLpNorm (fun x => f n x + g n x - (a x + b x)) 6 μ ≤ _
  rw [he]
  exact eLpNorm_add_le (by norm_num)

private theorem strong_six_neg {E : Type u} [NormedAddCommGroup E] {W : Set E4}
    {f : ℕ → E4 → E} {a : E4 → E} (hf : StrongSixOn W f a) :
    StrongSixOn W (fun n x => -f n x) (fun x => -a x) := by
  refine ⟨fun n => (hf.1 n).neg, hf.2.1.neg, hf.2.2.congr ?_⟩
  intro n
  rw [show (fun x => -f n x - -a x) = -(fun x => f n x - a x) by funext x; change _ = -(_ - _); abel,
    eLpNorm_neg]

theorem the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values :
    ExpectedActualUniformCoefficientsMultiplyTheSameStrongLpSixValues.{u,v} := by
  intro E F _ _ _ _ W B C f a M ho hf hB hC hBM hCM hU
  let μ : Measure E4 := volume.restrict W
  have hBm (n : ℕ) : AEStronglyMeasurable (B n) μ := (hB n).aestronglyMeasurable ho.measurableSet
  have hCm : AEStronglyMeasurable C μ := hC.aestronglyMeasurable ho.measurableSet
  have hLp {b : E4 → E →L[ℝ] F} {z : E4 → E} (hb : AEStronglyMeasurable b μ)
      (hz : MemLp z 6 μ) (hbound : ∀ x ∈ W, ‖b x‖ ≤ M) :
      MemLp (fun x => b x (z x)) 6 μ := by
    apply (hz.const_smul M).of_le ((ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂ hb hz.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    exact (ContinuousLinearMap.le_opNorm (b x) (z x)).trans (by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hbound x hx).trans (le_abs_self M)) (norm_nonneg _))
  refine ⟨fun n => hLp (hBm n) (hf.1 n) (hBM n), hLp hCm hf.2.1 hCM, ?_⟩
  let e (n : ℕ) (x : E4) := B n x (f n x - a x)
  let r (n : ℕ) (x : E4) := (B n x - C x) (a x)
  have hem (n : ℕ) : AEStronglyMeasurable (e n) μ :=
    (ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂
      (hBm n) ((hf.1 n).sub hf.2.1).aestronglyMeasurable
  have hrm (n : ℕ) : AEStronglyMeasurable (r n) μ :=
    (ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂ ((hBm n).sub hCm) hf.2.1.aestronglyMeasurable
  have heLe (n : ℕ) : eLpNorm (e n) 6 μ ≤ ENNReal.ofReal M * eLpNorm (fun x => f n x - a x) 6 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hem n)
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    exact (ContinuousLinearMap.le_opNorm (B n x) (f n x - a x)).trans
      (mul_le_mul_of_nonneg_right (hBM n x hx) (norm_nonneg _))
  have hElim : Tendsto (fun n => eLpNorm (e n) 6 μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (fun x => f n x - a x) 6 μ)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hf.2.2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) heLe
  have hRlim : Tendsto (fun n => eLpNorm (r n) 6 μ) atTop (𝓝 0) := by
    apply tendsto_zero_of_uniform_upper hf.2.1.eLpNorm_ne_top
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with n hn
    rw [mul_comm]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hrm n)
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    have hb : ‖B n x - C x‖ ≤ δ := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le
    exact (ContinuousLinearMap.le_opNorm (B n x - C x) (a x)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have ht : Tendsto (fun n => eLpNorm (e n) 6 μ + eLpNorm (r n) 6 μ) atTop (𝓝 0) := by
    simpa using hElim.add hRlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro n
  have he : (fun x => B n x (f n x) - C x (a x)) = e n + r n := by
    funext x
    change _ = B n x (f n x - a x) + (B n x - C x) (a x)
    rw [map_sub, _root_.sub_apply]
    abel
  change eLpNorm (fun x => B n x (f n x) - C x (a x)) 6 μ ≤ _
  rw [he]
  exact eLpNorm_add_le (by norm_num)


private theorem uniform_on_congr {E : Type u} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {a b : E4 → E} (h : TendstoUniformlyOn f a atTop W)
    (hfg : ∀ n, Set.EqOn (f n) (g n) W) (hab : Set.EqOn a b W) :
    TendstoUniformlyOn g b atTop W := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn
  intro x hx
  rw [← hfg n hx, ← hab hx]
  exact hn x hx

private theorem uniform_comp_on {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {W : Set E4} {C : Set E} {g : E → F} {f : ℕ → E4 → E} {a : E4 → E}
    (hg : UniformContinuousOn g C) (hf : ∀ n, MapsTo (f n) W C) (ha : MapsTo a W C)
    (hU : TendstoUniformlyOn f a atTop W) :
    TendstoUniformlyOn (fun n => g ∘ f n) (g ∘ a) atTop W := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨d, hd, hClose⟩ := Metric.uniformContinuousOn_iff.mp hg ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU d hd] with n hn
  exact fun x hx => hClose (a x) (ha hx) (f n x) (hf n hx) (hn x hx)

private theorem uniform_add {E : Type u} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {a b : E4 → E}
    (hf : TendstoUniformlyOn f a atTop W) (hg : TendstoUniformlyOn g b atTop W) :
    TendstoUniformlyOn (fun n x => f n x + g n x) (fun x => a x + b x) atTop W := by
  exact hf.add hg

private theorem bilinear_norm {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G) (x : E) (y : F) :
    ‖L x y‖ ≤ ‖L‖ * ‖x‖ * ‖y‖ :=
  (ContinuousLinearMap.le_opNorm (L x) y).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L x) (norm_nonneg _))

private theorem uniform_bilinear {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {W : Set E4} {f : ℕ → E4 → E} {g : ℕ → E4 → F} {a : E4 → E} {b : E4 → F}
    (hf : TendstoUniformlyOn f a atTop W) (hg : TendstoUniformlyOn g b atTop W)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ n x, x ∈ W → ‖g n x‖ ≤ N) (ha : ∀ x ∈ W, ‖a x‖ ≤ M) :
    TendstoUniformlyOn (fun n x => L (f n x) (g n x)) (fun x => L (a x) (b x)) atTop W := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let A := ‖L‖ * (M + N) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := ε / A
  have hδ : 0 < δ := div_pos hε hA
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hg δ hδ] with n hn hm
  intro x hx
  have hfn : ‖f n x - a x‖ ≤ δ := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le
  have hgn : ‖g n x - b x‖ ≤ δ := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hm x hx).le
  have hSplit : L (f n x) (g n x) - L (a x) (b x) =
      L (f n x - a x) (g n x) + L (a x) (g n x - b x) := by
    rw [map_sub, _root_.sub_apply, map_sub]
    abel
  rw [dist_comm, dist_eq_norm, hSplit]
  calc
    _ ≤ ‖L‖ * ‖f n x - a x‖ * ‖g n x‖ + ‖L‖ * ‖a x‖ * ‖g n x - b x‖ :=
      (norm_add_le _ _).trans (add_le_add (bilinear_norm L _ _) (bilinear_norm L _ _))
    _ ≤ ‖L‖ * δ * N + ‖L‖ * M * δ := by
      gcongr
      · exact hb n x hx
      · exact ha x hx
    _ < ε := by
      have hEq : A * δ = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε hA.ne'
      calc
        _ = A * δ - δ := by dsimp [A]; ring
        _ < ε := by linarith

private theorem derivative_row_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f g : E4 → E} (hW : IsOpen W) (h : Set.EqOn f g W)
    (i : Fin 4) {x : E4} (hx : x ∈ W) :
    derivativeRow f i x = derivativeRow g i x := by
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hW.mem_nhds hx) (fun _ hy => h hy)
  unfold derivativeRow
  rw [he.fderiv_eq]

theorem the_actual_smooth_composition_has_its_same_ordered_two_directional_rows :
    ExpectedActualSmoothCompositionHasItsSameOrderedTwoDirectionalRows.{u,v} := by
  intro E F _ _ _ _ W S f g D J hW hS hMap hf hg
  have hFirst (i : Fin 4) (x : E4) (hx : x ∈ W) :
      derivativeRow (g ∘ f) i x = chainFirst g f D i x := by
    have ha := (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hb := (hg.contDiffAt (hS.mem_nhds (hMap hx))).differentiableAt (by simp)
    exact congrArg (fun L : E4 →L[ℝ] F => L (S4StereographicMetric.basis i))
      (hb.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  refine ⟨hFirst, ?_⟩
  intro j i x hx
  rw [derivative_row_congr hW (fun y hy => hFirst i y hy) j hx]
  have hD := ((derivative_row_contDiff hW hf i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hf' := (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hg' := ((hg.fderiv_of_isOpen (m := ∞) hS (by simp)).contDiffAt (hS.mem_nhds (hMap hx))).differentiableAt (by simp)
  have hh := (hg'.hasFDerivAt.comp x hf'.hasFDerivAt).clm_apply hD.hasFDerivAt
  calc
    _ = fderiv ℝ g (f x) (J j i x) + fderiv ℝ (fderiv ℝ g) (f x) (D j x) (D i x) :=
      congrArg (fun K : E4 →L[ℝ] F => K (S4StereographicMetric.basis j)) hh.fderiv
    _ = _ := add_comm _ _

private theorem compact_norm_bound {E : Type u} {F : Type v} [TopologicalSpace E]
    [NormedAddCommGroup F] {C : Set E} {f : E → F} (hC : IsCompact C) (hf : ContinuousOn f C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hC.image_of_continuousOn hf.norm).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

theorem the_actual_compact_spectral_values_control_the_same_two_differential_operators :
    ExpectedActualCompactSpectralValuesControlTheSameTwoDifferentialOperators.{u,v} := by
  intro E F _ _ _ _ C S g hC hS hCS hg
  have hD := hg.fderiv_of_isOpen (m := ∞) hS (by simp)
  have hJ := hD.fderiv_of_isOpen (m := ∞) hS (by simp)
  have hgC := hg.continuousOn.mono hCS
  have hDC := hD.continuousOn.mono hCS
  have hJC := hJ.continuousOn.mono hCS
  obtain ⟨M, hM, hgM⟩ := compact_norm_bound hC hgC
  obtain ⟨N, hN, hDN⟩ := compact_norm_bound hC hDC
  obtain ⟨L, hL, hJL⟩ := compact_norm_bound hC hJC
  exact ⟨M + N + L, by positivity, fun x hx => ⟨by linarith [hgM x hx],
    by linarith [hDN x hx], by linarith [hJL x hx]⟩, hC.uniformContinuousOn_of_continuous hgC,
    hC.uniformContinuousOn_of_continuous hDC, hC.uniformContinuousOn_of_continuous hJC⟩


private theorem uniform_clm_apply {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {c : ℕ → E4 → E →L[ℝ] F} {d : E4 → E →L[ℝ] F}
    {f : ℕ → E4 → E} {a : E4 → E}
    (hc : TendstoUniformlyOn c d atTop W) (hf : TendstoUniformlyOn f a atTop W)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hd : ∀ x ∈ W, ‖d x‖ ≤ M) (hfn : ∀ n x, x ∈ W → ‖f n x‖ ≤ N) :
    TendstoUniformlyOn (fun n x => c n x (f n x)) (fun x => d x (a x)) atTop W :=
  uniform_bilinear (ContinuousLinearMap.apply ℝ F).flip hc hf hM hN hfn hd

private theorem clm_apply_bound {E : Type u} {F : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} {v : E} {M N : ℝ} (hM : 0 ≤ M) (hL : ‖L‖ ≤ M) (hv : ‖v‖ ≤ N) :
    ‖L v‖ ≤ M * N :=
  (L.le_opNorm v).trans (mul_le_mul hL hv (norm_nonneg _) hM)

theorem the_actual_smooth_chain_passes_to_its_identical_local_weak_second_jet :
    ExpectedActualSmoothChainPassesToItsIdenticalLocalWeakSecondJet.{u,v} := by
  intro E F _ _ _ _ _ _ W C S g f a D J hW hb hC hS hCS hg hfC haC hApprox
  obtain ⟨M, hM, hBound, hUg, hUd, hUh⟩ :=
    the_actual_compact_spectral_values_control_the_same_two_differential_operators E F C S g
      hC hS hCS hg
  obtain ⟨N, hN, hRowB⟩ := hApprox.2.2.1
  let z (n : ℕ) := g ∘ f n
  let b := g ∘ a
  let d (n : ℕ) := fderiv ℝ g ∘ f n
  let d₀ := fderiv ℝ g ∘ a
  let H (n : ℕ) := fderiv ℝ (fderiv ℝ g) ∘ f n
  let H₀ := fderiv ℝ (fderiv ℝ g) ∘ a
  let p (n : ℕ) := derivativeRow (f n)
  have hfS (n : ℕ) : MapsTo (f n) W S := fun _ hx => hCS (hfC n hx)
  have haS : MapsTo a W S := fun _ hx => hCS (haC hx)
  have ha := hApprox.1.2.1.continuousOn (Frequently.of_forall fun n => (hApprox.1.1 n).continuousOn)
  have hp (n : ℕ) (i : Fin 4) : ContinuousOn (p n i) W :=
    (derivative_row_contDiff hW (hApprox.1.1 n) i).continuousOn
  have hD (i : Fin 4) : ContinuousOn (D i) W :=
    (hApprox.2.1 i).continuousOn (Frequently.of_forall fun n => hp n i)
  have hpB (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖p n i x‖ ≤ N :=
    (hRowB n x hx i).1
  have hDB (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖D i x‖ ≤ N :=
    (hRowB 0 x hx i).2
  have hg' := hg.fderiv_of_isOpen (m := ∞) hS (by simp)
  have hg'' := hg'.fderiv_of_isOpen (m := ∞) hS (by simp)
  have hz (n : ℕ) : ContDiffOn ℝ ∞ (z n) W := hg.comp (hApprox.1.1 n) (hfS n)
  have hd (n : ℕ) : ContinuousOn (d n) W := hg'.continuousOn.comp (hApprox.1.1 n).continuousOn (hfS n)
  have hd₀ : ContinuousOn d₀ W := hg'.continuousOn.comp ha haS
  have hH (n : ℕ) : ContinuousOn (H n) W := hg''.continuousOn.comp (hApprox.1.1 n).continuousOn (hfS n)
  have hH₀ : ContinuousOn H₀ W := hg''.continuousOn.comp ha haS
  have hdz (n : ℕ) : ∀ x ∈ W, ‖d n x‖ ≤ M := fun x hx => (hBound _ (hfC n hx)).2.1
  have hdz₀ : ∀ x ∈ W, ‖d₀ x‖ ≤ M := fun x hx => (hBound _ (haC hx)).2.1
  have hHZ (n : ℕ) : ∀ x ∈ W, ‖H n x‖ ≤ M := fun x hx => (hBound _ (hfC n hx)).2.2
  have hHZ₀ : ∀ x ∈ W, ‖H₀ x‖ ≤ M := fun x hx => (hBound _ (haC hx)).2.2
  have hU : TendstoUniformlyOn z b atTop W := uniform_comp_on hUg hfC haC hApprox.1.2.1
  have hdU : TendstoUniformlyOn d d₀ atTop W := uniform_comp_on hUd hfC haC hApprox.1.2.1
  have hHU : TendstoUniformlyOn H H₀ atTop W := uniform_comp_on (F := E →L[ℝ] E →L[ℝ] F) hUh hfC haC hApprox.1.2.1
  have hzL : StrongSixOn W z b :=
    continuous_uniform_strong_six hW hb (fun n => (hz n).continuousOn) (hg.continuousOn.comp ha haS) hU
      (fun n x hx => (hBound _ (hfC n hx)).1) (fun x hx => (hBound _ (haC hx)).1)
  have hRows (n : ℕ) :=
    the_actual_smooth_composition_has_its_same_ordered_two_directional_rows E F W S (f n) g
      hW hS (hfS n) (hApprox.1.1 n) hg
  have hFirst (n : ℕ) (i : Fin 4) :
      Set.EqOn (fun x => d n x (p n i x)) (derivativeRow (z n) i) W :=
    fun _ hx => ((hRows n).1 i _ hx).symm
  have hFirstU (i : Fin 4) :
      TendstoUniformlyOn (fun n => derivativeRow (z n) i) (chainFirst g a D i) atTop W :=
    uniform_on_congr (uniform_clm_apply hdU (hApprox.2.1 i) hM hN hdz₀ (fun n => hpB n i))
      (fun n => hFirst n i) (fun _ _ => rfl)
  have hFirstL (i : Fin 4) :
      StrongSixOn W (fun n => derivativeRow (z n) i) (chainFirst g a D i) :=
    strong_six_congr hW
      (the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values E F W d d₀
        (fun n => p n i) (D i) M hW (hApprox.1.2.2.2 i) hd hd₀ hdz hdz₀ hdU)
      (fun n => hFirst n i) (fun _ _ => rfl)
  have hSecondL (j i : Fin 4) :
      StrongSixOn W (fun n => derivativeRow (derivativeRow (z n) i) j) (chainSecond g a D J j i) := by
    let R (n : ℕ) (x : E4) := H n x (p n j x)
    let R₀ (x : E4) := H₀ x (D j x)
    let q (n : ℕ) := derivativeRow (p n i) j
    have hR (n : ℕ) : ContinuousOn (R n) W := (hH n).clm_apply (hp n j)
    have hR₀ : ContinuousOn R₀ W := hH₀.clm_apply (hD j)
    have hRB (n : ℕ) : ∀ x ∈ W, ‖R n x‖ ≤ M * N :=
      fun x hx => clm_apply_bound hM (hHZ n x hx) (hpB n j x hx)
    have hRB₀ : ∀ x ∈ W, ‖R₀ x‖ ≤ M * N :=
      fun x hx => clm_apply_bound hM (hHZ₀ x hx) (hDB j x hx)
    have hRU : TendstoUniformlyOn R R₀ atTop W :=
      uniform_clm_apply hHU (hApprox.2.1 j) hM hN hHZ₀ (fun n => hpB n j)
    have hTerm₁ := the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values E F W R R₀
      (fun n => p n i) (D i) (M * N) hW (hApprox.1.2.2.2 i) hR hR₀ hRB hRB₀ hRU
    have hTerm₂ := the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values E F W d d₀
      q (J j i) M hW (hApprox.2.2.2 j i) hd hd₀ hdz hdz₀ hdU
    exact strong_six_congr hW (strong_six_add hTerm₁ hTerm₂)
      (fun n _ hx => ((hRows n).2 j i _ hx).symm) (fun _ _ => rfl)
  have hOut : SmoothSecondApproximation W z b (chainFirst g a D) (chainSecond g a D J) := by
    refine ⟨⟨hz, hU, hzL, hFirstL⟩, hFirstU, ⟨M * N, mul_nonneg hM hN, ?_⟩, hSecondL⟩
    intro n x hx i
    rw [← hFirst n i hx]
    exact ⟨clm_apply_bound hM (hdz n x hx) (hpB n i x hx), clm_apply_bound hM (hdz₀ x hx) (hDB i x hx)⟩
  exact ⟨hOut, the_actual_smooth_approximants_keep_their_same_ordered_second_weak_jet
    F W z b (chainFirst g a D) (chainSecond g a D J) hW hOut⟩


private theorem strong_bilinear_left {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {W : Set E4} {f : ℕ → E4 → E} {g : ℕ → E4 → F} {a : E4 → E} {b : E4 → F}
    (hW : IsOpen W) (hf : ∀ n, ContinuousOn (f n) W) (ha : ContinuousOn a W)
    (hU : TendstoUniformlyOn f a atTop W) (hS : StrongSixOn W g b)
    {M : ℝ} (hfn : ∀ n x, x ∈ W → ‖f n x‖ ≤ M) (han : ∀ x ∈ W, ‖a x‖ ≤ M) :
    StrongSixOn W (fun n x => L (f n x) (g n x)) (fun x => L (a x) (b x)) :=
  the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values F G W (fun n => L ∘ f n)
    (L ∘ a) g b (‖L‖ * M) hW hS (fun n => L.continuous.comp_continuousOn (hf n))
    (L.continuous.comp_continuousOn ha)
    (fun n x hx => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfn n x hx) (norm_nonneg _)))
    (fun x hx => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (han x hx) (norm_nonneg _)))
    (L.uniformContinuous.comp_tendstoUniformlyOn hU)

private theorem derivative_row_bilinear {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {f : E4 → E} {g : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    derivativeRow (fun y => L (f y) (g y)) i x =
      L (derivativeRow f i x) (g x) + L (f x) (derivativeRow g i x) := by
  have h := ((L.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv
  calc
    _ = L (f x) (derivativeRow g i x) + L (derivativeRow f i x) (g x) :=
      congrArg (fun K : E4 →L[ℝ] G => K (S4StereographicMetric.basis i)) h
    _ = _ := add_comm _ _

private theorem smooth_bilinear {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {W : Set E4} {f : E4 → E} {g : E4 → F}
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) :
    ContDiffOn ℝ ∞ (fun x => L (f x) (g x)) W :=
  (L.contDiff.comp_contDiffOn hf).clm_apply hg

private theorem smooth_first_bilinear {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {W : Set E4} {f : ℕ → E4 → E} {g : ℕ → E4 → F} {a : E4 → E} {b : E4 → F}
    {DA : Fin 4 → E4 → E} {DB : Fin 4 → E4 → F}
    (hW : IsOpen W) (hf : SmoothFirstApproximation W f a DA) (hg : SmoothFirstApproximation W g b DB)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ n x, x ∈ W → ‖f n x‖ ≤ M) (haB : ∀ x ∈ W, ‖a x‖ ≤ M)
    (hgB : ∀ n x, x ∈ W → ‖g n x‖ ≤ N) (hbB : ∀ x ∈ W, ‖b x‖ ≤ N) :
    SmoothFirstApproximation W (fun n x => L (f n x) (g n x)) (fun x => L (a x) (b x))
      (fun i x => L (DA i x) (b x) + L (a x) (DB i x)) := by
  have hfc (n : ℕ) := (hf.1 n).continuousOn
  have hgc (n : ℕ) := (hg.1 n).continuousOn
  have hAc := hf.2.1.continuousOn (Frequently.of_forall hfc)
  have hBc := hg.2.1.continuousOn (Frequently.of_forall hgc)
  refine ⟨fun n => smooth_bilinear L (hf.1 n) (hg.1 n),
    uniform_bilinear L hf.2.1 hg.2.1 hM hN hgB haB,
    strong_bilinear_left L hW hfc hAc hf.2.1 hg.2.2.1 hfB haB, ?_⟩
  intro i
  have h₁ := strong_bilinear_left L.flip hW hgc hBc hg.2.1 (hf.2.2.2 i) hgB hbB
  have h₂ := strong_bilinear_left L hW hfc hAc hf.2.1 (hg.2.2.2 i) hfB haB
  apply strong_six_congr hW (strong_six_add h₁ h₂) _ (fun _ _ => rfl)
  intro n x hx
  exact (derivative_row_bilinear L
    (((hf.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    (((hg.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i).symm

private theorem product_second_read {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G)
    {W : Set E4} {f : E4 → E} {g : E4 → F}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W)
    (j i : Fin 4) {x : E4} (hx : x ∈ W) :
    derivativeRow (derivativeRow (fun y => L (f y) (g y)) i) j x =
      L (derivativeRow (derivativeRow f i) j x) (g x) +
        L (derivativeRow f i x) (derivativeRow g j x) +
        L (derivativeRow f j x) (derivativeRow g i x) +
        L (f x) (derivativeRow (derivativeRow g i) j x) := by
  have hRow (a : Fin 4) (y : E4) (hy : y ∈ W) :=
    derivative_row_bilinear L ((hf.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)) a
  rw [derivative_row_congr hW (fun y hy => hRow i y hy) j hx]
  have hFi := derivative_row_contDiff hW hf i
  have hGi := derivative_row_contDiff hW hg i
  have hLeft := ((smooth_bilinear L hFi hg).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hRight := ((smooth_bilinear L hf hGi).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hL := derivative_row_bilinear L ((hFi.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) j
  have hR := derivative_row_bilinear L ((hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    ((hGi.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) j
  have hSum :
      derivativeRow (fun y => L (derivativeRow f i y) (g y) + L (f y) (derivativeRow g i y)) j x =
        derivativeRow (fun y => L (derivativeRow f i y) (g y)) j x +
          derivativeRow (fun y => L (f y) (derivativeRow g i y)) j x :=
    congrArg (fun K : E4 →L[ℝ] G => K (S4StereographicMetric.basis j))
      (hLeft.hasFDerivAt.add hRight.hasFDerivAt).fderiv
  rw [hSum, hL, hR]
  abel

theorem the_actual_smooth_bilinear_product_keeps_its_same_ordered_weak_jet :
    ExpectedActualSmoothBilinearProductKeepsItsSameOrderedWeakJet.{u,v,w} := by
  intro E F G _ _ _ _ _ _ _ _ _ W L f g A B DA DB JA JB V DV JV hW _hb hCont hBounds hBoundsN hf hg
  obtain ⟨M, hM, hM'⟩ := hBounds
  obtain ⟨N, hN, hN'⟩ := hBoundsN
  have hfn (n : ℕ) (x : E4) (hx : x ∈ W) := (hN' n x hx).1
  have hgn (n : ℕ) (x : E4) (hx : x ∈ W) := (hN' n x hx).2.1
  have hAn (x : E4) (hx : x ∈ W) := (hM' x hx).1
  have hBn (x : E4) (hx : x ∈ W) := (hM' x hx).2.1
  have hfn' (i : Fin 4) (n : ℕ) (x : E4) (hx : x ∈ W) := ((hN' n x hx).2.2 i).1
  have hgn' (i : Fin 4) (n : ℕ) (x : E4) (hx : x ∈ W) := ((hN' n x hx).2.2 i).2
  have hAn' (i : Fin 4) (x : E4) (hx : x ∈ W) := ((hM' x hx).2.2 i).1
  have hBn' (i : Fin 4) (x : E4) (hx : x ∈ W) := ((hM' x hx).2.2 i).2
  let R := max M N
  have hR : 0 ≤ R := hM.trans (le_max_left _ _)
  have hSimple := smooth_first_bilinear L hW hf.1 hg.1 hR hR
    (fun n x hx => (hfn n x hx).trans (le_max_right _ _))
    (fun x hx => (hAn x hx).trans (le_max_left _ _))
    (fun n x hx => (hgn n x hx).trans (le_max_right _ _))
    (fun x hx => (hBn x hx).trans (le_max_left _ _))
  have hFirst (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ W) :=
    derivative_row_bilinear L (((hf.1.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      (((hg.1.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i
  have hFc (n : ℕ) := (hf.1.1 n).continuousOn
  have hGc (n : ℕ) := (hg.1.1 n).continuousOn
  have hAc := hf.1.2.1.continuousOn (Frequently.of_forall hFc)
  have hBc := hg.1.2.1.continuousOn (Frequently.of_forall hGc)
  have hDf (n : ℕ) (i : Fin 4) := (derivative_row_contDiff hW (hf.1.1 n) i).continuousOn
  have hOut : SmoothSecondApproximation W (fun n x => L (f n x) (g n x)) V DV JV := by
    refine ⟨hSimple, ?_, ?_, ?_⟩
    · intro i
      have hu₁ := uniform_bilinear L (hf.2.1 i) hg.1.2.1 hM hN hgn (hAn' i)
      have hu₂ := uniform_bilinear L hf.1.2.1 (hg.2.1 i) hM hN (hgn' i) hAn
      exact uniform_on_congr (uniform_add hu₁ hu₂) (fun n x hx => (hFirst n i x hx).symm)
        (fun _ _ => rfl)
    · refine ⟨2 * (‖L‖ * R * R), by positivity, ?_⟩
      intro n x hx i
      have bound (a : E) (b : F) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
          ‖L a b‖ ≤ ‖L‖ * R * R := (bilinear_norm L _ _).trans (by gcongr)
      rw [hFirst n i x hx]
      constructor
      · have h₁ := bound _ _ ((hfn' i n x hx).trans (le_max_right _ _)) ((hgn n x hx).trans (le_max_right _ _))
        have h₂ := bound _ _ ((hfn n x hx).trans (le_max_right _ _)) ((hgn' i n x hx).trans (le_max_right _ _))
        exact (norm_add_le _ _).trans (by linarith)
      · have h₁ := bound _ _ ((hAn' i x hx).trans (le_max_left _ _)) ((hBn x hx).trans (le_max_left _ _))
        have h₂ := bound _ _ ((hAn x hx).trans (le_max_left _ _)) ((hBn' i x hx).trans (le_max_left _ _))
        exact (norm_add_le _ _).trans (by linarith)
    · intro j i
      have rhs₁ := strong_bilinear_left L.flip hW hGc hBc hg.1.2.1 (hf.2.2.2 j i)
        (fun n x hx => (hgn n x hx).trans (le_max_right _ _))
        (fun x hx => (hBn x hx).trans (le_max_left _ _))
      have rhs₂ := strong_bilinear_left L hW (fun n => hDf n i) (hCont i).1 (hf.2.1 i)
        (hg.1.2.2.2 j) (fun n x hx => (hfn' i n x hx).trans (le_max_right _ _))
        (fun x hx => (hAn' i x hx).trans (le_max_left _ _))
      have rhs₃ := strong_bilinear_left L hW (fun n => hDf n j) (hCont j).1 (hf.2.1 j)
        (hg.1.2.2.2 i) (fun n x hx => (hfn' j n x hx).trans (le_max_right _ _))
        (fun x hx => (hAn' j x hx).trans (le_max_left _ _))
      have rhs₄ := strong_bilinear_left L hW hFc hAc hf.1.2.1 (hg.2.2.2 j i)
        (fun n x hx => (hfn n x hx).trans (le_max_right _ _))
        (fun x hx => (hAn x hx).trans (le_max_left _ _))
      exact strong_six_congr hW (strong_six_add (strong_six_add (strong_six_add rhs₁ rhs₂) rhs₃) rhs₄)
        (fun n _ hx => (product_second_read L hW (hf.1.1 n) (hg.1.1 n) j i hx).symm) (fun _ _ => rfl)
  exact ⟨hOut, the_actual_smooth_approximants_keep_their_same_ordered_second_weak_jet G W
    (fun n x => L (f n x) (g n x)) V DV JV hW hOut⟩


open OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
  (the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (the_actual_polar_comparison_carries_the_same_original_frame_columns)

theorem the_actual_weak_polar_comparison_has_its_identical_fixed_qsecond_jet :
    ExpectedActualWeakPolarComparisonHasItsIdenticalFixedQSecondJet.{u} := by
  intro I _ _ W C p P Q D J a g V hW hb hC hBuffer hp hP h
  let S := {pq : AmbientMatrix I × AmbientMatrix I | ‖actualPolarTest pq.1 pq.2‖ < 1}
  have hs := the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain I
  exact the_actual_smooth_chain_passes_to_its_identical_local_weak_second_jet
    (AmbientMatrix I × AmbientMatrix I) (AmbientMatrix I) W C S g
    (fun n x => (p n x, Q x)) a D J hW hb hC hs.1 hBuffer hs.2 hp hP h

private def matrix_product_clm {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] :
    Matrix m n ℂ →L[ℝ] Matrix n l ℂ →L[ℝ] Matrix m l ℂ :=
  (show IsBoundedBilinearMap ℝ (fun p : Matrix m n ℂ × Matrix n l ℂ => p.1 * p.2) from
    ⟨fun x y z => Matrix.add_mul x y z, fun c x y => Matrix.smul_mul c x y,
      fun x y z => Matrix.mul_add x y z, fun c x y => Matrix.mul_smul x c y,
      ⟨1, one_pos, fun x y => by simpa only [one_mul] using Matrix.l2_opNorm_mul x y⟩⟩
    ).toContinuousLinearMap

theorem the_actual_polar_frame_product_keeps_its_same_weak_jets_and_image :
    ExpectedActualPolarFrameProductKeepsItsSameWeakJetsAndImage.{u} := by
  intro I _ _ W P Q V F v f DV DF JV JF G DG JG hW hb hAt hBound hBoundN hCont hv hf
  have hProd := the_actual_smooth_bilinear_product_keeps_its_same_ordered_weak_jet
    (AmbientMatrix I) (FrameColumn I) (FrameColumn I) W matrix_product_clm v f V F DV DF JV JF
    hW hb hCont hBound hBoundN hv hf
  refine ⟨hProd.2, ?_⟩
  intro x hx
  obtain ⟨hP, hQ, hClose, hV, hFF, hFP⟩ := hAt x hx
  dsimp only [G]
  rw [hV]
  exact the_actual_polar_comparison_carries_the_same_original_frame_columns
    I (P x) (Q x) (F x) hP hQ hClose hFF hFP

private def adjoint_clm : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun c A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

private theorem derivative_row_linear {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : E4 → E} {x : E4} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    derivativeRow (L ∘ f) i x = L (derivativeRow f i x) :=
  congrArg (fun K : E4 →L[ℝ] F => K (S4StereographicMetric.basis i))
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem smooth_first_linear {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {W : Set E4} {f : ℕ → E4 → E} {a : E4 → E} {D : Fin 4 → E4 → E}
    (hW : IsOpen W) (hf : SmoothFirstApproximation W f a D) :
    SmoothFirstApproximation W (fun n => L ∘ f n) (L ∘ a) (fun i => L ∘ D i) := by
  have lift {p : ℕ → E4 → E} {q : E4 → E} (h : StrongSixOn W p q) :
      StrongSixOn W (fun n => L ∘ p n) (L ∘ q) :=
    the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values E F W
      (fun _ _ => L) (fun _ => L) p q ‖L‖ hW h (fun _ => continuousOn_const)
      continuousOn_const (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).tendstoUniformlyOn_const W)
  refine ⟨fun n => L.contDiff.comp_contDiffOn (hf.1 n),
    L.uniformContinuous.comp_tendstoUniformlyOn hf.2.1, lift hf.2.2.1, ?_⟩
  intro i
  exact strong_six_congr hW (lift (hf.2.2.2 i))
    (fun n x hx => (derivative_row_linear L
      (((hf.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i).symm)
    (fun _ _ => rfl)

private theorem smooth_first_sub {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f g : ℕ → E4 → E} {a b : E4 → E} {D J : Fin 4 → E4 → E}
    (hW : IsOpen W) (hf : SmoothFirstApproximation W f a D) (hg : SmoothFirstApproximation W g b J) :
    SmoothFirstApproximation W (fun n x => f n x - g n x) (fun x => a x - b x)
      (fun i x => D i x - J i x) := by
  have lift {f g : ℕ → E4 → E} {a b : E4 → E} (hf : StrongSixOn W f a) (hg : StrongSixOn W g b) :
      StrongSixOn W (fun n x => f n x - g n x) (fun x => a x - b x) := by
    simpa only [sub_eq_add_neg] using strong_six_add hf (strong_six_neg hg)
  refine ⟨fun n => (hf.1 n).sub (hg.1 n), hf.2.1.sub hg.2.1, lift hf.2.2.1 hg.2.2.1, ?_⟩
  intro i
  apply strong_six_congr hW (lift (hf.2.2.2 i) (hg.2.2.2 i)) _ (fun _ _ => rfl)
  intro n x hx
  have ha := ((hf.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hb := ((hg.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  exact (congrArg (fun K : E4 →L[ℝ] E => K (S4StereographicMetric.basis i))
    (ha.hasFDerivAt.sub hb.hasFDerivAt).fderiv).symm

theorem the_actual_weak_unitary_gauge_carries_the_same_native_connection_row :
    ExpectedActualWeakUnitaryGaugeCarriesTheSameNativeConnectionRow := by
  intro W k g D H a A J u B L hW _hb _hCont hB hBn hg ha
  obtain ⟨M, hM, hM'⟩ := hB
  obtain ⟨N, hN, hN'⟩ := hBn
  let C := max M N
  have hC : 0 ≤ C := hM.trans (le_max_left _ _)
  have hU (x : E4) (hx : x ∈ W) : ‖u x‖ ≤ C := (hM' x hx).1.trans (le_max_left _ _)
  have hUN (n : ℕ) (x : E4) (hx : x ∈ W) : ‖g n x‖ ≤ C :=
    (hN' n x hx).1.trans (le_max_right _ _)
  have hA (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖A i x‖ ≤ C :=
    ((hM' x hx).2 i).2.trans (le_max_left _ _)
  have hAN (i : Fin 4) (n : ℕ) (x : E4) (hx : x ∈ W) : ‖a n i x‖ ≤ C :=
    ((hN' n x hx).2 i).2.trans (le_max_right _ _)
  have hD (i : Fin 4) (x : E4) (hx : x ∈ W) : ‖D i x‖ ≤ C :=
    ((hM' x hx).2 i).1.trans (le_max_left _ _)
  have hDN (i : Fin 4) (n : ℕ) (x : E4) (hx : x ∈ W) : ‖derivativeRow (g n) i x‖ ≤ C :=
    ((hN' n x hx).2 i).1.trans (le_max_right _ _)
  have hStar := smooth_first_linear adjoint_clm hW hg.1
  constructor
  · intro i
    let mul : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 := matrix_product_clm
    have hp := smooth_first_bilinear mul hW hg.1 (ha i) hC hC hUN hU (hAN i) (hA i)
    have hm := smooth_first_sub hW hp (row_approximation hW hg i)
    have hBound (X Y Z : Matrix2) (hX : ‖X‖ ≤ C) (hY : ‖Y‖ ≤ C) (hZ : ‖Z‖ ≤ C) :
        ‖X * Y - Z‖ ≤ C * C + C :=
      (norm_sub_le _ _).trans (add_le_add
        ((Matrix.l2_opNorm_mul X Y).trans (mul_le_mul hX hY (norm_nonneg _) hC)) hZ)
    have hM' (x : E4) (hx : x ∈ W) := hBound _ _ _ (hU x hx) (hA i x hx) (hD i x hx)
    have hN' (n : ℕ) (x : E4) (hx : x ∈ W) :=
      hBound _ _ _ (hUN n x hx) (hAN i n x hx) (hDN i n x hx)
    have hStarB (x : E4) (hx : x ∈ W) : ‖adjoint_clm (u x)‖ ≤ C := by
      change ‖(u x)ᴴ‖ ≤ C
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hU x hx
    have hStarBN (n : ℕ) (x : E4) (hx : x ∈ W) : ‖adjoint_clm (g n x)‖ ≤ C := by
      change ‖(g n x)ᴴ‖ ≤ C
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hUN n x hx
    have hFinal := smooth_first_bilinear mul hW hm hStar (M := C * C + C) (by positivity) hC
      hN' hM' hStarBN hStarB
    exact the_actual_smooth_approximants_keep_their_same_first_weak_jet Matrix2 W _ (B i)
      (fun j => L j i) hW hFinal
  · intro i x _hx
    have hxU : (u x)ᴴ * u x = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (k x).property).1
    change (u x * A i x - D i x) * (u x)ᴴ * u x = u x * A i x - D i x
    rw [Matrix.mul_assoc, hxU, Matrix.mul_one]

end KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets


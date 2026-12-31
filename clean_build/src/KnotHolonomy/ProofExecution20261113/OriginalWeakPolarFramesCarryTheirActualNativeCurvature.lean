import KnotHolonomy.ProofExecution20261113.OriginalColumnApproximantsReachTheirActualWeakPolarFrames
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram metricTwoSquare)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix FrameColumn)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames (NativeProjectionFrame)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap (actualPolarComparison IsNativeProjection)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (StrongSixOn WeakFirstJet WeakSecondJet SmoothFirstApproximation SmoothSecondApproximation derivativeRow)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow actualAd)

def polarGaugeDerivative (row : Fin 4 → Matrix2) : E4 →L[ℝ] Matrix2 :=
  ∑ i, (innerSL ℝ (S4StereographicMetric.basis i)).smulRight (row i)

def polarGaugeValue {I : Type u} [Fintype I] (F G : E4 → FrameColumn I) (x : E4) : Matrix2 :=
  (F x)ᴴ * G x

def polarGaugeFirst {I : Type u} [Fintype I] (F G : E4 → FrameColumn I)
    (DG : Fin 4 → E4 → FrameColumn I) (i : Fin 4) (x : E4) : Matrix2 :=
  (derivativeRow F i x)ᴴ * G x + (F x)ᴴ * DG i x

def polarGaugeSecond {I : Type u} [Fintype I] (F G : E4 → FrameColumn I)
    (DG : Fin 4 → E4 → FrameColumn I) (JG : Fin 4 → Fin 4 → E4 → FrameColumn I)
    (j i : Fin 4) (x : E4) : Matrix2 :=
  (derivativeRow (derivativeRow F i) j x)ᴴ * G x + (derivativeRow F i x)ᴴ * DG j x +
    (derivativeRow F j x)ᴴ * DG i x + (F x)ᴴ * JG j i x

def nativeWeakGaugeValue (U : E4 → Matrix2) (A D : Fin 4 → E4 → Matrix2)
    (i : Fin 4) (x : E4) : Matrix2 :=
  (U x * A i x - D i x) * (U x)ᴴ

def nativeWeakGaugeJet (U : E4 → Matrix2) (A D : Fin 4 → E4 → Matrix2)
    (J H : Fin 4 → Fin 4 → E4 → Matrix2) (j i : Fin 4) (x : E4) : Matrix2 :=
  (D j x * A i x + U x * J j i x - H j i x) * (U x)ᴴ +
    (U x * A i x - D i x) * (D j x)ᴴ

def nativeMatrixCurvature (A : Fin 4 → E4 → Matrix2) (J : Fin 4 → Fin 4 → E4 → Matrix2)
    (i j : Fin 4) (x : E4) : Matrix2 :=
  J i j x - J j i x + (A i x * A j x - A j x * A i x)

def ExpectedActualFixedSmoothFrameGivesItsSameConstantSecondApproximants : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4) (F : E4 → FrameColumn I),
    let DF := fun i => derivativeRow F i
    let JF := fun j i => derivativeRow (DF i) j
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → W ⊆ K → ContDiffOn ℝ ∞ F U →
    SmoothSecondApproximation W (fun _ : ℕ => F) F DF JF ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖F x‖ ≤ C ∧ ∀ i, ‖DF i x‖ ≤ C ∧ ∀ j, ‖JF j i x‖ ≤ C

def ExpectedActualWeakPolarAndFixedFrameReadTheirSameSU2Gauge : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (W : Set E4)
    (P Q : E4 → AmbientMatrix I) (F₀ F G : E4 → FrameColumn I),
    (∀ x ∈ W, NativeProjectionFrame (P x) (F x) ∧ NativeProjectionFrame (Q x) (F₀ x) ∧
      IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1 ∧
      G x = actualPolarComparison (P x) (Q x) * F x) →
    ∃ k : E4 → SU2, ∀ x ∈ W,
      (k x : Matrix2) = polarGaugeValue F₀ G x ∧ F₀ x * (k x : Matrix2) = G x

def ExpectedActualFixedFrameProductKeepsItsSameGaugeApproximation : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4)
    (F G : E4 → FrameColumn I) (gn : ℕ → E4 → FrameColumn I)
    (DG : Fin 4 → E4 → FrameColumn I) (JG : Fin 4 → Fin 4 → E4 → FrameColumn I),
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → W ⊆ K →
    ContDiffOn ℝ ∞ F U → ContinuousOn G K → (∀ n, ContinuousOn (gn n) K) →
    SmoothSecondApproximation W gn G DG JG →
    SmoothSecondApproximation W (fun n => polarGaugeValue F (gn n))
      (polarGaugeValue F G) (polarGaugeFirst F G DG) (polarGaugeSecond F G DG JG) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖polarGaugeValue F G x‖ ≤ M ∧
      ∀ n, ‖polarGaugeValue F (gn n) x‖ ≤ M)

def ExpectedActualSmoothSecondGaugeRowsAreSymmetricAlmostEverywhere : Prop :=
  ∀ (W : Set E4) (f : ℕ → E4 → Matrix2) (F : E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2) (J : Fin 4 → Fin 4 → E4 → Matrix2),
    IsOpen W → SmoothSecondApproximation W f F D J →
    ∀ᵐ x ∂((volume : Measure E4).restrict W), ∀ i j, J i j x = J j i x

def ExpectedActualLocalUniformGaugeRowsAreItsSameClassicalRows : Prop :=
  ∀ (W : Set E4) (f : ℕ → E4 → Matrix2) (F : E4 → Matrix2)
    (D : Fin 4 → E4 → Matrix2) (J : Fin 4 → Fin 4 → E4 → Matrix2),
    IsOpen W → SmoothSecondApproximation W f F D J →
    (∀ x ∈ W, HasFDerivAt F (polarGaugeDerivative (fun i => D i x)) x) ∧
    (∀ i x, x ∈ W → derivativeRow F i x = D i x) ∧ ContDiffOn ℝ 1 F W

def ExpectedActualSU2GaugeDifferentiatesItsSameInverseMatrix : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (D : Fin 4 → E4 → Matrix2),
    let U := fun x => (k x : Matrix2)
    IsOpen W → (∀ x ∈ W, HasFDerivAt U (polarGaugeDerivative (fun i => D i x)) x) →
    ∀ i x, x ∈ W → derivativeRow (fun y => (U y)ᴴ) i x =
      -(U x)ᴴ * D i x * (U x)ᴴ ∧ (D i x)ᴴ = -(U x)ᴴ * D i x * (U x)ᴴ

def ExpectedActualWeakGaugeCurvatureIsItsSameConjugatedMatrix : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (A D : Fin 4 → E4 → Matrix2)
    (J H : Fin 4 → Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    let U := fun x => (k x : Matrix2)
    let B := nativeWeakGaugeValue U A D
    let L := nativeWeakGaugeJet U A D J H
    IsOpen W →
    (∀ i x, x ∈ W → (D i x)ᴴ = -(U x)ᴴ * D i x * (U x)ᴴ) →
    (∀ᵐ x ∂μ, ∀ i j, H i j x = H j i x) →
    ∀ᵐ x ∂μ, ∀ i j, nativeMatrixCurvature B L i j x =
      U x * nativeMatrixCurvature A J i j x * (U x)ᴴ

def ExpectedActualNativeCurvatureReadsItsSamePhysicalGram : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (A a : Fin 4 → E4 → V)
    (J j : Fin 4 → Fin 4 → E4 → V) (D : Fin 4 → E4 → Matrix2)
    (H : Fin 4 → Fin 4 → E4 → Matrix2) (M : E4 → Gram),
    let μ := (volume : Measure E4).restrict W
    let U := fun x => (k x : Matrix2)
    let F := fun x => curvatureRow (fun i => A i x) (fun i j => J i j x)
    let f := fun x => curvatureRow (fun i => a i x) (fun l i => j l i x)
    let Aₘ := fun i x => matrixRead (A i x)
    let Jₘ := fun l i x => matrixRead (J l i x)
    IsOpen W →
    (∀ i x, x ∈ W → (D i x)ᴴ = -(U x)ᴴ * D i x * (U x)ᴴ) →
    (∀ᵐ x ∂μ, (∀ i j, H i j x = H j i x) ∧
      (∀ i, matrixRead (a i x) = nativeWeakGaugeValue U Aₘ D i x) ∧
      (∀ l i, matrixRead (j l i x) = nativeWeakGaugeJet U Aₘ D Jₘ H l i x)) →
    (∀ i j, (fun x => f x i j) =ᵐ[μ] fun x => actualAd (k x) (F x i j)) ∧
    (fun x => metricTwoSquare (M x) (f x)) =ᵐ[μ] (fun x => metricTwoSquare (M x) (F x)) ∧
    ∀ p : ℝ≥0∞, eLpNorm (fun x => Real.sqrt (metricTwoSquare (M x) (f x))) p μ =
      eLpNorm (fun x => Real.sqrt (metricTwoSquare (M x) (F x))) p μ

def ExpectedActualWeakPolarFrameSuppliesItsSameNativeConnectionAndCurvature : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4)
    (P Q : E4 → AmbientMatrix I) (F F₀ G : E4 → FrameColumn I)
    (f : ℕ → E4 → FrameColumn I) (DG : Fin 4 → E4 → FrameColumn I)
    (JG : Fin 4 → Fin 4 → E4 → FrameColumn I)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (a : ℕ → Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    let G₁ := polarGaugeFirst F₀ G DG
    let G₂ := polarGaugeSecond F₀ G DG JG
    let Aₘ := fun i x => matrixRead (A i x)
    let Jₘ := fun j i x => matrixRead (J j i x)
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → W ⊆ K →
    ContDiffOn ℝ ∞ F₀ U → ContinuousOn G K → (∀ n, ContinuousOn (f n) K) →
    (∀ x ∈ W, NativeProjectionFrame (P x) (F x) ∧ NativeProjectionFrame (Q x) (F₀ x) ∧
      IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1 ∧
      G x = actualPolarComparison (P x) (Q x) * F x) →
    SmoothSecondApproximation W f G DG JG →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ W → ∀ i, ‖a n i x‖ ≤ C ∧ ‖Aₘ i x‖ ≤ C) →
    (∀ i, SmoothFirstApproximation W (fun n => a n i) (Aₘ i) (fun j => Jₘ j i)) →
    ∃ k : E4 → SU2,
      let H := fun x => (k x : Matrix2)
      let B := nativeWeakGaugeValue H Aₘ G₁
      let L := nativeWeakGaugeJet H Aₘ G₁ Jₘ G₂
      (∀ x ∈ W, H x = polarGaugeValue F₀ G x ∧ F₀ x * H x = G x) ∧
      (∀ i x, x ∈ W → derivativeRow H i x = G₁ i x) ∧ ContDiffOn ℝ 1 H W ∧
      WeakSecondJet W H G₁ G₂ ∧
      (∀ᵐ x ∂μ, ∀ i j, G₂ i j x = G₂ j i x) ∧
      (∀ i, WeakFirstJet W (B i) (fun j => L j i)) ∧
      (∀ i x, x ∈ W → B i x * H x = H x * Aₘ i x - G₁ i x) ∧
      (∀ᵐ x ∂μ, ∀ i j, nativeMatrixCurvature B L i j x =
        H x * nativeMatrixCurvature Aₘ Jₘ i j x * (H x)ᴴ) ∧
      ∀ c : Fin 4 → Fin 4 → E4 → ℝ, ∀ᵐ x ∂μ,
        (∑ i, ∑ j, c i j x • nativeMatrixCurvature B L i j x) =
          H x * (∑ i, ∑ j, c i j x • nativeMatrixCurvature Aₘ Jₘ i j x) * (H x)ᴴ


open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
open OriginalColumnApproximantsReachTheirActualWeakPolarFrames
  (the_actual_frame_adjoints_keep_their_same_ordered_approximation)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (QuaternionicColumn the_actual_projection_frames_read_their_literal_su2_overlap)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (the_actual_polar_formula_gives_its_own_full_image_comparison
    the_actual_polar_comparison_carries_the_same_original_frame_columns)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (the_actual_quaternionic_conjugation_is_its_real_isometric_involution)

private theorem row_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : E4 → E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f i) W :=
  (hf.fderiv_of_isOpen (m := ∞) hW (by simp)).clm_apply contDiffOn_const

private theorem compact_norm_bound {E : Type*} [NormedAddCommGroup E] {K : Set E4}
    {f : E4 → E} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem compact_window_memLp {E : Type*} [NormedAddCommGroup E] {K W : Set E4}
    {f : E4 → E} (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K) (hf : ContinuousOn f K) :
    MemLp f 6 ((volume : Measure E4).restrict W) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hK.isBounded.subset hWK).measure_lt_top⟩
  obtain ⟨M, _, hM⟩ := compact_norm_bound hK hf
  refine MemLp.of_bound ((hf.mono hWK).aestronglyMeasurable hW.measurableSet) M ?_
  filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hM x (hWK hx)

private theorem uniform_const_sequence {E : Type*} [PseudoMetricSpace E]
    (K : Set E4) (f : E4 → E) : TendstoUniformlyOn (fun _ : ℕ => f) f atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa

private theorem strongSix_const_sequence {E : Type*} [NormedAddCommGroup E] {W : Set E4}
    {f : E4 → E} (hf : MemLp f 6 ((volume : Measure E4).restrict W)) :
    StrongSixOn W (fun _ => f) f := by
  refine ⟨fun _ => hf, hf, ?_⟩
  simp only [sub_self]
  change Tendsto (fun _ : ℕ => eLpNorm (0 : E4 → E) 6 (volume.restrict W)) atTop (𝓝 0)
  simpa only [eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

private theorem uniform_congr_on {E : Type*} [UniformSpace E] {K : Set E4}
    {f g : ℕ → E4 → E} {F G : E4 → E} (h : TendstoUniformlyOn f F atTop K)
    (hf : ∀ n, EqOn (f n) (g n) K) (hF : EqOn F G K) : TendstoUniformlyOn g G atTop K :=
  (h.congr (Eventually.of_forall hf)).congr_right hF

private theorem uniform_compact_family_bound {E : Type*} [NormedAddCommGroup E] {W K : Set E4}
    {f : ℕ → E4 → E} {F : E4 → E} (hK : IsCompact K) (hWK : W ⊆ K)
    (hf : ∀ n, ContinuousOn (f n) K) (hF : ContinuousOn F K)
    (hu : TendstoUniformlyOn f F atTop W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖f n x‖ ≤ M ∧ ‖F x‖ ≤ M := by
  obtain ⟨C, hC, hCF⟩ := compact_norm_bound hK hF
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos)
  let fHead (x : E4) (i : Fin N) := f i.val x
  obtain ⟨L, hL, hLf⟩ := compact_norm_bound hK
    (show ContinuousOn fHead K from continuousOn_pi.mpr (fun i => hf i.val))
  refine ⟨max (C + 1) L, hL.trans (le_max_right _ _), ?_⟩
  intro n x hx
  have hb : ‖F x‖ ≤ C := hCF x (hWK hx)
  refine ⟨?_, hb.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))⟩
  by_cases hn : N ≤ n
  · have hd : ‖f n x - F x‖ < 1 := by simpa only [dist_eq_norm, norm_sub_rev] using hN n hn x hx
    have hs := norm_add_le (f n x - F x) (F x)
    rw [sub_add_cancel] at hs
    exact (hs.trans (by linarith only [hb, hd])).trans (le_max_left _ _)
  · let i : Fin N := ⟨n, Nat.lt_of_not_ge hn⟩
    exact (norm_le_pi_norm (fHead x) i).trans ((hLf x (hWK hx)).trans (le_max_right _ _))

private def matrixProduct {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] :
    Matrix m n ℂ →L[ℝ] Matrix n l ℂ →L[ℝ] Matrix m l ℂ :=
  (show IsBoundedBilinearMap ℝ (fun p : Matrix m n ℂ × Matrix n l ℂ => p.1 * p.2) from
    ⟨fun x y z => Matrix.add_mul x y z, fun c x y => Matrix.smul_mul c x y,
      fun x y z => Matrix.mul_add x y z, fun c x y => Matrix.mul_smul x c y,
      ⟨1, one_pos, fun x y => by simpa only [one_mul] using Matrix.l2_opNorm_mul x y⟩⟩
    ).toContinuousLinearMap

private def matrixAdjoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  (show Matrix m n ℂ →ₗ[ℝ] Matrix n m ℂ from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun c A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

private theorem row_comp_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : E4 → E} {x : E4} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    derivativeRow (L ∘ f) i x = L (derivativeRow f i x) :=
  congrArg (fun K : E4 →L[ℝ] F => K (S4StereographicMetric.basis i))
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem approximated_rows_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : ℕ → E4 → E} {F : E4 → E}
    {D : Fin 4 → E4 → E} {J : Fin 4 → Fin 4 → E4 → E} (hW : IsOpen W)
    (h : SmoothSecondApproximation W f F D J) (i : Fin 4) : ContinuousOn (D i) W :=
  (h.2.1 i).continuousOn (Frequently.of_forall fun n => (row_contDiffOn hW (h.1.1 n) i).continuousOn)

theorem the_actual_fixed_smooth_frame_gives_its_same_constant_second_approximants :
    ExpectedActualFixedSmoothFrameGivesItsSameConstantSecondApproximants.{u} := by
  intro I _ _ U K W F DF JF hU hK hKU hW hWK hF
  have hFK := hF.continuousOn.mono hKU
  have hDF (i : Fin 4) : ContDiffOn ℝ ∞ (DF i) U := row_contDiffOn hU hF i
  have hDFK (i : Fin 4) := (hDF i).continuousOn.mono hKU
  have hJFK (j i : Fin 4) := (row_contDiffOn hU (hDF i) j).continuousOn.mono hKU
  let rows (x : E4) := (F x, (fun i => DF i x), (fun i j => JF j i x))
  have hRows : ContinuousOn rows K :=
    hFK.prodMk ((continuousOn_pi.mpr hDFK).prodMk
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hJFK j i))
  obtain ⟨C, hC, hBound⟩ := compact_norm_bound hK hRows
  have hAll (x : E4) (hx : x ∈ K) : ‖F x‖ ≤ C ∧ ∀ i, ‖DF i x‖ ≤ C ∧ ∀ j, ‖JF j i x‖ ≤ C := by
    have hb := norm_prod_le_iff.mp (hBound x hx)
    have hc := norm_prod_le_iff.mp hb.2
    exact ⟨hb.1, fun i => ⟨(norm_le_pi_norm (fun k => DF k x) i).trans hc.1,
      fun j => ((norm_le_pi_norm (fun k => JF k i x) j).trans
        (norm_le_pi_norm (fun l k => JF k l x) i)).trans hc.2⟩⟩
  exact ⟨⟨⟨fun _ => hF.mono (hWK.trans hKU), uniform_const_sequence W F,
    strongSix_const_sequence (compact_window_memLp hK hW hWK hFK),
    fun i => strongSix_const_sequence (compact_window_memLp hK hW hWK (hDFK i))⟩,
    fun i => uniform_const_sequence W (DF i),
    ⟨C, hC, fun _ x hx i => ⟨((hAll x (hWK hx)).2 i).1, ((hAll x (hWK hx)).2 i).1⟩⟩,
    fun j i => strongSix_const_sequence (compact_window_memLp hK hW hWK (hJFK j i))⟩, C, hC, hAll⟩

private theorem transported_polar_frame {I : Type u} [Fintype I] [DecidableEq I]
    (P Q : AmbientMatrix I) (F : FrameColumn I)
    (hF : NativeProjectionFrame P F) (hP : IsNativeProjection P) (hQ : IsNativeProjection Q)
    (hClose : ‖Q - P‖ < 1) : NativeProjectionFrame Q (actualPolarComparison P Q * F) := by
  let V₀ := actualPolarComparison P Q
  have hv := the_actual_polar_formula_gives_its_own_full_image_comparison I P Q hP hQ hClose
  have hf := the_actual_polar_comparison_carries_the_same_original_frame_columns I P Q
    F hP hQ hClose hF.1 hF.2.1
  have hComm := ((the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.2.2.2 V₀).mp
    hv.2.2.2.2
  refine ⟨hf.1, hf.2.1, ?_⟩
  intro z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF.2.2, hComm]

theorem the_actual_weak_polar_and_fixed_frame_read_their_same_su2_gauge :
    ExpectedActualWeakPolarAndFixedFrameReadTheirSameSU2Gauge.{u} := by
  classical
  intro I _ _ W P Q F₀ F G hAt
  have hFrame (x : E4) (hx : x ∈ W) : ∃ k : SU2,
      (k : Matrix2) = polarGaugeValue F₀ G x ∧ F₀ x * (k : Matrix2) = G x := by
    obtain ⟨hF, hF₀, hP, hQ, hClose, hG⟩ := hAt x hx
    have hGframe : NativeProjectionFrame (Q x) (G x) := by
      rw [hG]
      exact transported_polar_frame (P x) (Q x) (F x) hF hP hQ hClose
    exact (the_actual_projection_frames_read_their_literal_su2_overlap I (Q x)
      (F₀ x) (G x) hF₀ hGframe).exists
  let k (x : E4) : SU2 := if hx : x ∈ W then (hFrame x hx).choose else 1
  refine ⟨k, fun x hx => ?_⟩
  dsimp only [k]
  rw [dite_eq_left hx]
  exact (hFrame x hx).choose_spec

theorem the_actual_fixed_frame_product_keeps_its_same_gauge_approximation :
    ExpectedActualFixedFrameProductKeepsItsSameGaugeApproximation.{u} := by
  intro I _ _ U K W F G gn DG JG hU hK hKU hW hWK hF hG hgn ha
  let A := fun x => (F x)ᴴ
  let DA := fun i x => (derivativeRow F i x)ᴴ
  let JA := fun j i x => (derivativeRow (derivativeRow F i) j x)ᴴ
  obtain ⟨hf, M, hM, hMF⟩ := the_actual_fixed_smooth_frame_gives_its_same_constant_second_approximants
    I U K W F hU hK hKU hW hWK hF
  have hAdj := the_actual_frame_adjoints_keep_their_same_ordered_approximation I W
    (fun _ => F) F (derivativeRow F) (fun j i => derivativeRow (derivativeRow F i) j) hW hf
  have hDA (i : Fin 4) : ContinuousOn (DA i) W :=
    (matrixAdjoint (m := I × Fin 2) (n := Fin 2)).continuous.comp_continuousOn
      ((row_contDiffOn hU hF i).continuousOn.mono (hWK.trans hKU))
  have hRow (i : Fin 4) (x : E4) (hx : x ∈ W) : derivativeRow A i x = DA i x :=
    row_comp_linear (matrixAdjoint (m := I × Fin 2) (n := Fin 2))
      ((hF.contDiffAt (hU.mem_nhds (hKU (hWK hx)))).differentiableAt (by simp)) i
  obtain ⟨N, hN, hNG⟩ := uniform_compact_family_bound hK hWK hgn hG ha.1.2.1
  obtain ⟨P₀, _, hPG⟩ := ha.2.2.1
  let R := max M (max N P₀)
  have hMR : M ≤ R := le_max_left _ _
  have hNR : N ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hPR : P₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 ≤ R := hM.trans hMR
  have hAB (x : E4) (hx : x ∈ W) : ‖A x‖ ≤ R ∧ ∀ i, ‖DA i x‖ ≤ R := by
    refine ⟨?_, fun i => ?_⟩
    · exact (Matrix.l2_opNorm_conjTranspose (F x)).le.trans ((hMF x (hWK hx)).1.trans hMR)
    · exact (Matrix.l2_opNorm_conjTranspose (derivativeRow F i x)).le.trans
        (((hMF x (hWK hx)).2 i).1.trans hMR)
  have hProduct := the_actual_smooth_bilinear_product_keeps_its_same_ordered_weak_jet
    (Matrix (Fin 2) (I × Fin 2) ℂ) (FrameColumn I) Matrix2 W matrixProduct
    (fun _ => A) gn A G DA DG JA JG hW (hK.isBounded.subset hWK)
    (fun i => ⟨hDA i, approximated_rows_continuous hW ha i⟩)
    ⟨R, hR, fun x hx => ⟨(hAB x hx).1, (hNG 0 x hx).2.trans hNR,
      fun i => ⟨(hAB x hx).2 i, (hPG 0 x hx i).2.trans hPR⟩⟩⟩
    ⟨R, hR, fun n x hx => ⟨(hAB x hx).1, (hNG n x hx).1.trans hNR, fun i =>
      ⟨(hRow i x hx).symm ▸ (hAB x hx).2 i, (hPG n x hx i).1.trans hPR⟩⟩⟩ hAdj ha
  refine ⟨hProduct.1, R * R, mul_nonneg hR hR, fun x hx => ⟨?_, fun n => ?_⟩⟩
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hAB x hx).1 ((hNG 0 x hx).2.trans hNR) (norm_nonneg _) hR)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hAB x hx).1 ((hNG n x hx).1.trans hNR) (norm_nonneg _) hR)



private theorem second_row_symmetry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : E4 → E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {x : E4} (hx : x ∈ W) (i j : Fin 4) :
    derivativeRow (derivativeRow f j) i x = derivativeRow (derivativeRow f i) j x := by
  have hfd := (hf.fderiv_of_isOpen (m := ∞) hW (by simp)).contDiffAt (hW.mem_nhds hx)
  let e := S4StereographicMetric.basis
  have hRow (i j : Fin 4) : derivativeRow (derivativeRow f j) i x =
      fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    let L := ContinuousLinearMap.apply ℝ E (e j)
    exact row_comp_linear L (hfd.differentiableAt (by simp)) i
  rw [hRow i j, hRow j i]
  exact ((hf.contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq (e i) (e j)

private theorem strongSix_limit_unique {E : Type*} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {F G : E4 → E} (hW : IsOpen W)
    (hf : StrongSixOn W f F) (hg : StrongSixOn W g G) (hfg : ∀ n, EqOn (f n) (g n) W) :
    F =ᵐ[(volume : Measure E4).restrict W] G := by
  let μ : Measure E4 := volume.restrict W
  let df := fun n x => f n x - F x
  let dg := fun n x => g n x - G x
  have hLe (n : ℕ) : eLpNorm (fun x => F x - G x) 6 μ ≤
      eLpNorm (df n) 6 μ + eLpNorm (dg n) 6 μ := by
    have he : (fun x => F x - G x) =ᵐ[μ] (-df n + dg n) := by
      filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx
      change F x - G x = -(f n x - F x) + (g n x - G x)
      rw [hfg n hx]
      abel
    rw [eLpNorm_congr_ae he]
    simpa only [eLpNorm_neg] using
      (eLpNorm_add_le (f := -df n) (g := dg n) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 6))
  have hT : Tendsto (fun n => eLpNorm (df n) 6 μ + eLpNorm (dg n) 6 μ) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.2.2.add hg.2.2
  have hz : eLpNorm (fun x => F x - G x) 6 μ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hT (Eventually.of_forall hLe)) bot_le
  exact ((eLpNorm_eq_zero_iff (by norm_num : (6 : ℝ≥0∞) ≠ 0)).mp hz).mono
    (fun x hx => sub_eq_zero.mp hx)

theorem the_actual_smooth_second_gauge_rows_are_symmetric_almost_everywhere :
    ExpectedActualSmoothSecondGaugeRowsAreSymmetricAlmostEverywhere := by
  intro W f F D J hW ha
  refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
  exact strongSix_limit_unique hW (ha.2.2.2 i j) (ha.2.2.2 j i)
    (fun n _ hx => second_row_symmetry hW (ha.1.1 n) hx i j)

open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
  (actualTransitionDerivative the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative)

private def matrixNormEquiv : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] Matrix2 :=
  (show (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix2 from
    { toFun := fun A => A
      invFun := fun A => A
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem fromEntry_derivative (row : Fin 4 → Matrix2) :
    matrixNormEquiv.toContinuousLinearMap.comp
      (actualTransitionDerivative (fun i => matrixNormEquiv.symm (row i))) =
      polarGaugeDerivative row := by
  apply ContinuousLinearMap.ext
  intro z
  let coeff (i : Fin 4) := (innerSL ℝ (S4StereographicMetric.basis i)) z
  let term (i : Fin 4) : Fin 2 → Fin 2 → ℂ := coeff i • matrixNormEquiv.symm (row i)
  have hrs : (actualTransitionDerivative (fun i => matrixNormEquiv.symm (row i))) z =
      ∑ i, term i := by
    simp only [actualTransitionDerivative, _root_.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  change matrixNormEquiv.toContinuousLinearMap
    (actualTransitionDerivative (fun i => matrixNormEquiv.symm (row i)) z) = polarGaugeDerivative row z
  calc
    _ = matrixNormEquiv.toContinuousLinearMap (∑ i, term i) :=
      congrArg (fun A : Fin 2 → Fin 2 → ℂ => matrixNormEquiv.toContinuousLinearMap A) hrs
    _ = ∑ i, matrixNormEquiv.toContinuousLinearMap (term i) :=
      map_sum matrixNormEquiv.toContinuousLinearMap term Finset.univ
    _ = _ := by
      simp only [polarGaugeDerivative, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact (map_smul matrixNormEquiv.toContinuousLinearMap (coeff i) (matrixNormEquiv.symm (row i))).trans
        (congrArg (fun A : Matrix2 => coeff i • A) (matrixNormEquiv.apply_symm_apply (row i)))

private theorem derivative_read_basis (row : Fin 4 → Matrix2) (i : Fin 4) :
    polarGaugeDerivative row (S4StereographicMetric.basis i) = row i := by
  classical
  have hInner (k : Fin 4) (z : E4) : innerSL ℝ (S4StereographicMetric.basis k) z = z k := by
    simp [S4StereographicMetric.basis, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp only [polarGaugeDerivative, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, hInner]
  simp [S4StereographicMetric.basis, EuclideanSpace.single, PiLp.single_apply]

private theorem smooth_cutoff_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : E4 → E} {x : E4} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) (b : ContDiffBump x) (hb : tsupport b ⊆ W) :
    ContDiff ℝ 1 (fun y => b y • f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ W
  · exact (b.contDiff.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hy))).of_le (by simp)
  · have hSupp : y ∈ (tsupport b)ᶜ := fun hs => hy (hb hs)
    have he : (fun z => b z • f z) =ᶠ[𝓝 y] (fun _ => (0 : E)) := by
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hSupp] with z hz
      have hz₀ : b z = 0 := by
        by_contra hne
        exact hz (subset_tsupport _ hne)
      simp [hz₀]
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq he

private theorem local_classical_gauge {W : Set E4} {f : ℕ → E4 → Matrix2} {F : E4 → Matrix2}
    {D₀ : Fin 4 → E4 → Matrix2} {J : Fin 4 → Fin 4 → E4 → Matrix2} (hW : IsOpen W)
    (ha : SmoothSecondApproximation W f F D₀ J) (x : E4) (hx : x ∈ W) :
    HasFDerivAt F (polarGaugeDerivative (fun i => D₀ i x)) x ∧ ContDiffAt ℝ 1 F x := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hx)
  let K := Metric.closedBall x (r / 4)
  let B := Metric.ball x (r / 4)
  let b : ContDiffBump x := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hb : tsupport b ⊆ W := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hrW
  have hKW : K ⊆ W := (Metric.closedBall_subset_ball (by linarith)).trans hrW
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hxB : x ∈ B := Metric.mem_ball_self (by positivity)
  let cut (n : ℕ) (y : E4) := b y • f n y
  have hs (n : ℕ) : ContDiff ℝ 1 (cut n) :=
    smooth_cutoff_extension hW (ha.1.1 n) b hb
  have hNear (n : ℕ) (y : E4) (hy : y ∈ K) : cut n =ᶠ[𝓝 y] f n := by
    have hyb : y ∈ Metric.ball x (r / 2) := Metric.closedBall_subset_ball (by linarith) hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with z hz
    have hOne := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [cut, hOne]
  have hValue : TendstoUniformlyOn cut F atTop K :=
    uniform_congr_on (ha.1.2.1.mono hKW) (fun n y hy => ((hNear n y hy).self_of_nhds).symm)
      (fun _ _ => rfl)
  have hRow (i : Fin 4) : TendstoUniformlyOn (fun n => derivativeRow (cut n) i) (D₀ i) atTop K :=
    uniform_congr_on ((ha.2.1 i).mono hKW) (fun n y hy =>
      (congrArg (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis i))
        ((hNear n y hy).fderiv_eq)).symm) (fun _ _ => rfl)
  let read := matrixNormEquiv.symm.toContinuousLinearMap
  let restore := matrixNormEquiv.toContinuousLinearMap
  let es (n : ℕ) : E4 → (Fin 2 → Fin 2 → ℂ) := read ∘ cut n
  let Ef : E4 → (Fin 2 → Fin 2 → ℂ) := read ∘ F
  let ED (i : Fin 4) : E4 → (Fin 2 → Fin 2 → ℂ) := read ∘ D₀ i
  have hEVal : TendstoUniformlyOn es Ef atTop K :=
    read.uniformContinuous.comp_tendstoUniformlyOn hValue
  have hERow (i : Fin 4) : TendstoUniformlyOn (fun n => derivativeRow (es n) i) (ED i) atTop K :=
    uniform_congr_on (read.uniformContinuous.comp_tendstoUniformlyOn (hRow i))
      (fun n y _ => (row_comp_linear read ((hs n).differentiable (by norm_num) y) i).symm)
      (fun _ _ => rfl)
  have hEntry := the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative
    B K es Ef ED Metric.isOpen_ball hBK (fun n => read.contDiff.comp (hs n)) hEVal hERow
  have hrecovered : restore ∘ Ef = F := funext fun y => matrixNormEquiv.apply_symm_apply (F y)
  have hAt := restore.hasFDerivAt.comp x (hEntry.1 x hxB)
  rw [hrecovered] at hAt
  refine ⟨?_, ?_⟩
  · exact (fromEntry_derivative (fun i => D₀ i x)) ▸ hAt
  · have hc := (restore.contDiff.comp_contDiffOn hEntry.2.2).contDiffAt (Metric.isOpen_ball.mem_nhds hxB)
    simpa only [hrecovered] using hc

theorem the_actual_local_uniform_gauge_rows_are_its_same_classical_rows :
    ExpectedActualLocalUniformGaugeRowsAreItsSameClassicalRows := by
  intro W f F D J hW ha
  have h := local_classical_gauge hW ha
  refine ⟨fun x hx => (h x hx).1, ?_, fun x hx => (h x hx).2.contDiffWithinAt⟩
  intro i x hx
  change fderiv ℝ F x (S4StereographicMetric.basis i) = _
  rw [(h x hx).1.fderiv]
  exact derivative_read_basis _ _



private theorem product_direction_row {E F G : Type*}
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

private theorem su2_left_inverse (k : SU2) : (k : Matrix2)ᴴ * (k : Matrix2) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp k.property.1

private theorem su2_right_inverse (k : SU2) : (k : Matrix2) * (k : Matrix2)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp k.property.1

private theorem su2_inverse_eq_adjoint (k : SU2) : (↑(k⁻¹ : SU2) : Matrix2) = (k : Matrix2)ᴴ := rfl

theorem the_actual_su2_gauge_differentiates_its_same_inverse_matrix :
    ExpectedActualSU2GaugeDifferentiatesItsSameInverseMatrix := by
  intro W k D U _hW hAt i x hx
  let ad : Matrix2 →L[ℝ] Matrix2 := matrixAdjoint
  have hU := (hAt x hx).differentiableAt
  have hAdj : DifferentiableAt ℝ (fun y => (U y)ᴴ) x := ad.differentiableAt.comp x hU
  have hD : derivativeRow U i x = D i x := by
    change fderiv ℝ U x (S4StereographicMetric.basis i) = _
    rw [(hAt x hx).fderiv]
    exact derivative_read_basis _ _
  have hAdjRow : derivativeRow (fun y => (U y)ᴴ) i x = (D i x)ᴴ := by
    change derivativeRow (ad ∘ U) i x = ad (D i x)
    rw [row_comp_linear ad hU i, hD]
  have hConst : (fun y => U y * (U y)ᴴ) = (fun _ => (1 : Matrix2)) :=
    funext (fun y => su2_right_inverse (k y))
  have hZero : derivativeRow (fun y => U y * (U y)ᴴ) i x = 0 := by
    rw [hConst]
    simp [derivativeRow]
  have hProd : derivativeRow (fun y => U y * (U y)ᴴ) i x =
      derivativeRow U i x * (U x)ᴴ + U x * derivativeRow (fun y => (U y)ᴴ) i x :=
    product_direction_row (matrixProduct (m := Fin 2) (n := Fin 2) (l := Fin 2)) hU hAdj i
  rw [hProd, hD, hAdjRow] at hZero
  have hLeft : (U x)ᴴ * U x = 1 := su2_left_inverse (k x)
  have hLinear : (U x)ᴴ * D i x * (U x)ᴴ + (D i x)ᴴ = 0 := by
    have hh := congrArg (fun Z : Matrix2 => (U x)ᴴ * Z) hZero
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hLeft, Matrix.one_mul, Matrix.mul_zero] using hh
  have hAns : (D i x)ᴴ = -(U x)ᴴ * D i x * (U x)ᴴ := by
    simp only [neg_mul]
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm]
    exact hLinear
  exact ⟨hAdjRow.trans hAns, hAns⟩

private theorem native_jet_split (U A J Pi Pj H : Matrix2) :
    (Pj * A + U * J - H) * Uᴴ + (U * A - Pi) * (-(Uᴴ * Pj * Uᴴ)) =
      (Pj * A + U * J) * Uᴴ + (U * A) * (-(Uᴴ * Pj * Uᴴ)) -
        (H * Uᴴ + Pi * (-(Uᴴ * Pj * Uᴴ))) := by
  noncomm_ring

theorem the_actual_weak_gauge_curvature_is_its_same_conjugated_matrix :
    ExpectedActualWeakGaugeCurvatureIsItsSameConjugatedMatrix := by
  intro W k A D J H μ U B L hW hInv hSym
  have hmem : ∀ᵐ x ∂μ, x ∈ W := ae_restrict_mem hW.measurableSet
  filter_upwards [hSym, hmem] with x hS hx
  intro i j
  have hValue (l : Fin 4) : B l x = U x * A l x * (U x)ᴴ - D l x * (U x)ᴴ :=
    Matrix.sub_mul _ _ _
  have hL (l m : Fin 4) : L l m x =
      (D l x * A m x + U x * J l m x) * (U x)ᴴ +
        (U x * A m x) * (-((U x)ᴴ * D l x * (U x)ᴴ)) -
        (H l m x * (U x)ᴴ + D m x * (-((U x)ᴴ * D l x * (U x)ᴴ))) := by
    change (D l x * A m x + U x * J l m x - H l m x) * (U x)ᴴ +
      (U x * A m x - D m x) * (D l x)ᴴ = _
    rw [hInv l x hx, neg_mul, neg_mul]
    exact native_jet_split _ _ _ _ _ _
  simp only [nativeMatrixCurvature, hValue, hL, hS j i]
  exact KnotHolonomy.Dots.Development.GaugeGeometry.gauge_curvature_algebra
    (U x) (U x)ᴴ (D i x) (D j x) (A i x) (A j x) (J i j x) (J j i x) (H i j x)
    (su2_left_inverse (k x))

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (actualGaugeRows transformedValue transformedDerivative the_same_weak_gauge_curvature_preserves_its_physical_norms)

theorem the_actual_native_curvature_reads_its_same_physical_gram :
    ExpectedActualNativeCurvatureReadsItsSamePhysicalGram := by
  intro W k A a J j D H M μ U F f Aₘ Jₘ hW hInv hRead
  have hmem : ∀ᵐ x ∂μ, x ∈ W := ae_restrict_mem hW.measurableSet
  have hRows : ∀ᵐ x ∂μ, actualGaugeRows (k x) (fun i => A i x) (fun l i => J l i x)
      (fun i => D i x) (fun l i => H l i x) (fun i => a i x) (fun l i => j l i x) := by
    filter_upwards [hRead, hmem] with x hr hx
    refine ⟨hr.1, ?_, ?_⟩
    · intro i
      change matrixRead (a i x) = transformedValue (k x) (A i x) (D i x)
      rw [hr.2.1 i, transformedValue, su2_inverse_eq_adjoint]
      exact Matrix.sub_mul _ _ _
    · intro l i
      change matrixRead (j l i x) = transformedDerivative (k x) (A i x) (J l i x)
        (D l x) (D i x) (H l i x)
      rw [hr.2.2 l i]
      unfold transformedDerivative nativeWeakGaugeJet
      dsimp only
      rw [su2_inverse_eq_adjoint]
      change (D l x * matrixRead (A i x) + U x * matrixRead (J l i x) - H l i x) * (U x)ᴴ +
        (U x * matrixRead (A i x) - D i x) * (D l x)ᴴ = _
      rw [hInv l x hx, neg_mul, neg_mul]
      exact native_jet_split _ _ _ _ _ _
  have hConj := the_same_weak_gauge_curvature_preserves_its_physical_norms μ k
    (fun x i => A i x) (fun x i => a i x) (fun x l i => J l i x) (fun x l i => j l i x)
    (fun x i => D i x) (fun x l i => H l i x) M hRows
  exact ⟨hConj.1, hConj.2.1, hConj.2.2.1⟩

private theorem approximation_change_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : ℕ → E4 → E} {F G : E4 → E}
    {D : Fin 4 → E4 → E} {J : Fin 4 → Fin 4 → E4 → E} (hW : IsOpen W)
    (h : SmoothSecondApproximation W f F D J) (hFG : EqOn F G W) :
    SmoothSecondApproximation W f G D J := by
  have hEq : F =ᵐ[(volume : Measure E4).restrict W] G := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hFG hx
  have hF := h.1.2.2.1
  have hNew : StrongSixOn W f G :=
    ⟨hF.1, hF.2.1.ae_eq hEq, hF.2.2.congr
      (fun n => eLpNorm_congr_ae ((EventuallyEq.refl _ (f n)).sub hEq))⟩
  exact ⟨⟨h.1.1, h.1.2.1.congr_right hFG, hNew, h.1.2.2.2⟩, h.2⟩

private theorem common_weak_connection_bounds
    {W : Set E4} {v : ℕ → E4 → Matrix2} {H : E4 → Matrix2}
    {G₁ : Fin 4 → E4 → Matrix2} {G₂ : Fin 4 → Fin 4 → E4 → Matrix2}
    {Aₘ : Fin 4 → E4 → Matrix2} {a : ℕ → Fin 4 → E4 → Matrix2}
    (hv : SmoothSecondApproximation W v H G₁ G₂)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖H x‖ ≤ M ∧ ∀ n, ‖v n x‖ ≤ M)
    (ha : ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ∀ i, ‖a n i x‖ ≤ M ∧ ‖Aₘ i x‖ ≤ M) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖H x‖ ≤ M ∧ ∀ i, ‖G₁ i x‖ ≤ M ∧ ‖Aₘ i x‖ ≤ M) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖v n x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (v n) i x‖ ≤ M ∧ ‖a n i x‖ ≤ M) := by
  obtain ⟨C, hC, hCb⟩ := hb
  obtain ⟨D, _, hDb⟩ := hv.2.2.1
  obtain ⟨E, _, hEb⟩ := ha
  let M := max C (max D E)
  have hCM : C ≤ M := le_max_left _ _
  have hDM : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hEM : E ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨M, hC.trans hCM, fun x hx => ⟨(hCb x hx).1.trans hCM, fun i =>
    ⟨(hDb 0 x hx i).2.trans hDM, (hEb 0 x hx i).2.trans hEM⟩⟩⟩,
    ⟨M, hC.trans hCM, fun n x hx => ⟨((hCb x hx).2 n).trans hCM, fun i =>
      ⟨(hDb n x hx i).1.trans hDM, (hEb n x hx i).1.trans hEM⟩⟩⟩⟩

private theorem native_curvature_linear_rows {W : Set E4} {H : E4 → Matrix2}
    {A B : Fin 4 → E4 → Matrix2} {J L : Fin 4 → Fin 4 → E4 → Matrix2}
    (h : ∀ᵐ x ∂((volume : Measure E4).restrict W), ∀ i j, nativeMatrixCurvature B L i j x =
      H x * nativeMatrixCurvature A J i j x * (H x)ᴴ) (c : Fin 4 → Fin 4 → E4 → ℝ) :
    ∀ᵐ x ∂((volume : Measure E4).restrict W),
      (∑ i, ∑ j, c i j x • nativeMatrixCurvature B L i j x) =
        H x * (∑ i, ∑ j, c i j x • nativeMatrixCurvature A J i j x) * (H x)ᴴ := by
  filter_upwards [h] with x hx
  let mul : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 := matrixProduct
  let Lx := (mul.flip (H x)ᴴ).comp (mul (H x))
  change (∑ i, ∑ j, c i j x • nativeMatrixCurvature B L i j x) = Lx _
  have hm : Lx (∑ i, ∑ j, c i j x • nativeMatrixCurvature A J i j x) =
      ∑ i, ∑ j, c i j x • Lx (nativeMatrixCurvature A J i j x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul Lx _ _
  apply Eq.trans _ hm.symm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun M : Matrix2 => c i j x • M) (hx i j)

theorem the_actual_weak_polar_frame_supplies_its_same_native_connection_and_curvature :
    ExpectedActualWeakPolarFrameSuppliesItsSameNativeConnectionAndCurvature.{u} := by
  intro I _ _ U K W P Q F F₀ G f DG JG A J a μ G₁ G₂ Aₘ Jₘ
    hU hK hKU hW hWK hF₀ hG hf hAt hAppro hAB ha
  obtain ⟨k, hk⟩ := the_actual_weak_polar_and_fixed_frame_read_their_same_su2_gauge
    I W P Q F₀ F G hAt
  let H := fun x => (k x : Matrix2)
  let gn := fun n => polarGaugeValue F₀ (f n)
  let B := nativeWeakGaugeValue H Aₘ G₁
  let L := nativeWeakGaugeJet H Aₘ G₁ Jₘ G₂
  obtain ⟨hApprox, M, hM, hMv⟩ := the_actual_fixed_frame_product_keeps_its_same_gauge_approximation
    I U K W F₀ G f DG JG hU hK hKU hW hWK hF₀ hG hf hAppro
  have hSame : EqOn (polarGaugeValue F₀ G) H W := fun x hx => (hk x hx).1.symm
  have hApproxH : SmoothSecondApproximation W gn H G₁ G₂ :=
    approximation_change_limit hW hApprox hSame
  have hHbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖H x‖ ≤ M ∧ ∀ n, ‖gn n x‖ ≤ M := by
    refine ⟨M, hM, fun x hx => ?_⟩
    exact ⟨(congrArg norm (hk x hx).1).le.trans (hMv x hx).1, (hMv x hx).2⟩
  have hClass := the_actual_local_uniform_gauge_rows_are_its_same_classical_rows W gn H G₁ G₂ hW hApproxH
  have hSecond := the_actual_smooth_approximants_keep_their_same_ordered_second_weak_jet
    Matrix2 W gn H G₁ G₂ hW hApproxH
  have hSym := the_actual_smooth_second_gauge_rows_are_symmetric_almost_everywhere W gn H G₁ G₂ hW hApproxH
  have hInv (i : Fin 4) (x : E4) (hx : x ∈ W) :
      (G₁ i x)ᴴ = -(H x)ᴴ * G₁ i x * (H x)ᴴ :=
    (the_actual_su2_gauge_differentiates_its_same_inverse_matrix W k G₁ hW hClass.1 i x hx).2
  have hBounds := common_weak_connection_bounds hApproxH hHbound hAB
  have hConn := the_actual_weak_unitary_gauge_carries_the_same_native_connection_row W k gn G₁ G₂
    a Aₘ Jₘ hW (hK.isBounded.subset hWK) (approximated_rows_continuous hW hApproxH)
    hBounds.1 hBounds.2 hApproxH ha
  have hCurv := the_actual_weak_gauge_curvature_is_its_same_conjugated_matrix W k Aₘ G₁ Jₘ G₂
    hW hInv hSym
  exact ⟨k, hk, hClass.2.1, hClass.2.2, hSecond, hSym, hConn.1, hConn.2, hCurv,
    native_curvature_linear_rows (H := H) (A := Aₘ) (B := B) (J := Jₘ) (L := L) hCurv⟩

end KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature


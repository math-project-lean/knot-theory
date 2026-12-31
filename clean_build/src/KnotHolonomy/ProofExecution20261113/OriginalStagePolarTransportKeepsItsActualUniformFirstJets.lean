import KnotHolonomy.ProofExecution20261113.OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStagePolarTransportKeepsItsActualUniformFirstJets

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix FrameColumn)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (IsNativeProjection actualPolarComparison actualPolarTest)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualPhysicalFourRowsKeepTheirSameUniformFrechetDerivative : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E4) (f : ℕ → E4 → E) (F : E4 → E),
    (∀ k, TendstoUniformlyOn (fun n => derivativeRow (f n) k) (derivativeRow F k) atTop K) →
    TendstoUniformlyOn (fun n x => fderiv ℝ (f n) x) (fun x => fderiv ℝ F x) atTop K

def ExpectedActualStagePolarsKeepTheirSameFirstJetsInTheFixedTarget : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K : Set E4)
    (Pn : ℕ → E4 → AmbientMatrix I) (P Q : E4 → AmbientMatrix I) (N : ℕ) (ρ : ℝ),
    let R := fun x => actualPolarComparison (P x) (Q x)
    let V := fun n x => actualPolarComparison (Pn (n + N) x) (P x)
    let T := fun n x => R x * V n x
    IsOpen U → IsCompact K → K ⊆ U → 0 ≤ ρ → ρ < 1 →
    (∀ n, ContDiffOn ℝ 1 (Pn n) U) → ContDiffOn ℝ 1 P U → ContDiffOn ℝ 1 Q U →
    (∀ x ∈ U, IsNativeProjection (P x) ∧ R x * P x = R x) →
    (∀ x ∈ K, ‖P x‖ ≤ 1 ∧ ‖actualPolarTest (P x) (Q x)‖ < 1) →
    (∀ n x, x ∈ K → ‖Pn (n + N) x‖ ≤ 1 ∧ ‖actualPolarTest (Pn (n + N) x) (P x)‖ ≤ ρ) →
    TendstoUniformlyOn Pn P atTop K →
    (∀ k, TendstoUniformlyOn (fun n => derivativeRow (Pn n) k) (derivativeRow P k) atTop K) →
    (∀ x ∈ K, ContDiffAt ℝ 1 R x ∧ ∀ n, ContDiffAt ℝ 1 (V n) x ∧ ContDiffAt ℝ 1 (T n) x) ∧
    ContinuousOn (fun x => fderiv ℝ R x) K ∧
    TendstoUniformlyOn V P atTop K ∧
    TendstoUniformlyOn (fun n x => fderiv ℝ (V n) x) (fun x => fderiv ℝ P x) atTop K ∧
    TendstoUniformlyOn T R atTop K ∧
    TendstoUniformlyOn (fun n x => fderiv ℝ (T n) x) (fun x => fderiv ℝ R x) atTop K

def ExpectedActualStageTargetFrameMatrixKeepsItsSameUniformFirstJets : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K : Set E4)
    (Fstage : ℕ → E4 → FrameColumn I) (F G : E4 → FrameColumn I)
    (T : ℕ → E4 → AmbientMatrix I) (R : E4 → AmbientMatrix I) (N : ℕ),
    let k := fun x => (G x)ᴴ * (R x * F x)
    let kn := fun n x => (G x)ᴴ * (T n x * Fstage (n + N) x)
    IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 1 F U → ContDiffOn ℝ 1 G U → (∀ n, ContDiffOn ℝ 1 (Fstage n) U) →
    (∀ x ∈ K, DifferentiableAt ℝ R x ∧ ∀ n, DifferentiableAt ℝ (T n) x) →
    ContinuousOn (fun x => fderiv ℝ R x) K →
    TendstoUniformlyOn Fstage F atTop K →
    (∀ j, TendstoUniformlyOn (fun n => derivativeRow (Fstage n) j) (derivativeRow F j) atTop K) →
    TendstoUniformlyOn T R atTop K →
    TendstoUniformlyOn (fun n x => fderiv ℝ (T n) x) (fun x => fderiv ℝ R x) atTop K →
    TendstoUniformlyOn kn k atTop K ∧
    TendstoUniformlyOn (fun n x => fderiv ℝ (kn n) x) (fun x => fderiv ℝ k x) atTop K


set_option Elab.async false
set_option maxHeartbeats 500000

open OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
  (the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain
   the_actual_varying_original_projections_converge_with_one_fixed_smooth_comparison
   the_actual_varying_original_projections_keep_their_first_jets_with_one_fixed_smooth_comparison)

open private uniform_tail uniform_const_sequence uniform_pair polar_test_corner polar_same_projection from
  KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

/-! ### The four physical directions control the operator norm -/

private theorem physical_basis_expansion (v : E4) :
    ∑ k, v k • S4StereographicMetric.basis k = v := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem opNorm_le_sum_physical_rows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E4 →L[ℝ] E) : ‖L‖ ≤ ∑ k, ‖L (S4StereographicMetric.basis k)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hexpand : L v = ∑ k, v k • L (S4StereographicMetric.basis k) := by
    simpa only [map_sum, map_smul] using congrArg L (physical_basis_expansion v).symm
  rw [hexpand]
  calc
    ‖∑ k, v k • L (S4StereographicMetric.basis k)‖ ≤
        ∑ k, ‖v k • L (S4StereographicMetric.basis k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖L (S4StereographicMetric.basis k)‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v k) (norm_nonneg _)
    _ = (∑ k, ‖L (S4StereographicMetric.basis k)‖) * ‖v‖ := (Finset.sum_mul ..).symm

theorem the_actual_physical_four_rows_keep_their_same_uniform_frechet_derivative :
    ExpectedActualPhysicalFourRowsKeepTheirSameUniformFrechetDerivative.{u} := by
  intro E _ _ K f F hrow
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hall : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ K,
      dist (derivativeRow F k x) (derivativeRow (f n) k x) < ε / 4 :=
    Filter.eventually_all.mpr fun k => Metric.tendstoUniformlyOn_iff.mp (hrow k) _ (by positivity)
  filter_upwards [hall] with n hn x hx
  rw [dist_eq_norm]
  refine (opNorm_le_sum_physical_rows (fderiv ℝ F x - fderiv ℝ (f n) x)).trans_lt ?_
  have hk (k : Fin 4) :=
    show ‖derivativeRow F k x - derivativeRow (f n) k x‖ < ε / 4 by
      simpa only [dist_eq_norm] using hn k x hx
  simp only [_root_.sub_apply, Fin.sum_univ_four]
  simp only [derivativeRow] at hk
  linarith only [hk 0, hk 1, hk 2, hk 3]

/-! ### Products on compact windows in their operator norms -/

private theorem uniform_compact_composition {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {K : Set E4} {f : ℕ → E4 → A} {F : E4 → A}
    (hK : IsCompact K) (hF : ContinuousOn F K) (h : TendstoUniformlyOn f F atTop K)
    {g : A → B} (hg : Continuous g) :
    TendstoUniformlyOn (fun n x => g (f n x)) (fun x => g (F x)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hr := (hK.image_of_continuousOn hF).uniformContinuousAt_of_continuousAt g
    (fun z _ => hg.continuousAt (x := z)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp hr
  filter_upwards [h δ hδ] with n hn x hx
  exact hclose (hn x hx) (mem_image_of_mem F hx)

private theorem bilinear_uniform_on {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) {K : Set E4} (hK : IsCompact K)
    {f : ℕ → E4 → A} {F : E4 → A} {g : ℕ → E4 → B} {G : E4 → B}
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun n x => L (f n x) (g n x)) (fun x => L (F x) (G x)) atTop K :=
  uniform_compact_composition hK (hF.prodMk hG) (uniform_pair hf hg) L.isBoundedBilinearMap.continuous

private theorem bilinear_uniform_first_jets {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) {K : Set E4} (hK : IsCompact K)
    {f : ℕ → E4 → A} {F : E4 → A} {g : ℕ → E4 → B} {G : E4 → B}
    (hF : ∀ x ∈ K, DifferentiableAt ℝ F x) (hG : ∀ x ∈ K, DifferentiableAt ℝ G x)
    (hf : ∀ n x, x ∈ K → DifferentiableAt ℝ (f n) x)
    (hg : ∀ n x, x ∈ K → DifferentiableAt ℝ (g n) x)
    (hDF : ContinuousOn (fderiv ℝ F) K) (hDG : ContinuousOn (fderiv ℝ G) K)
    (hfu : TendstoUniformlyOn f F atTop K) (hgu : TendstoUniformlyOn g G atTop K)
    (hdfu : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ F) atTop K)
    (hdgu : TendstoUniformlyOn (fun n => fderiv ℝ (g n)) (fderiv ℝ G) atTop K) :
    ContinuousOn (fderiv ℝ (fun x => L (F x) (G x))) K ∧
    TendstoUniformlyOn (fun n x => L (f n x) (g n x)) (fun x => L (F x) (G x)) atTop K ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (fun x => L (f n x) (g n x)))
      (fderiv ℝ (fun x => L (F x) (G x))) atTop K := by
  have hFc : ContinuousOn F K := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G K := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hLeft := bilinear_uniform_on (L.precompR E4) hK hFc hDG hfu hdgu
  have hRight := bilinear_uniform_on (L.precompL E4) hK hDF hGc hdfu hgu
  have hLeftCont := (L.precompR E4).isBoundedBilinearMap.continuous.comp_continuousOn
    (hFc.prodMk hDG)
  have hRightCont := (L.precompL E4).isBoundedBilinearMap.continuous.comp_continuousOn
    (hDF.prodMk hGc)
  refine ⟨(hLeftCont.add hRightCont).congr (fun x hx => L.fderiv_of_bilinear (hF x hx) (hG x hx)),
    bilinear_uniform_on L hK hFc hGc hfu hgu, ?_⟩
  refine ((hLeft.add hRight).congr (Eventually.of_forall (fun n x hx =>
    (L.fderiv_of_bilinear (hf n x hx) (hg n x hx)).symm))).congr_right ?_
  intro x hx
  exact (L.fderiv_of_bilinear (hF x hx) (hG x hx)).symm

private def matrix_productCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] :
    Matrix a b ℂ →L[ℝ] Matrix b c ℂ →L[ℝ] Matrix a c ℂ := by
  let mul : Matrix a b ℂ →ₗ[ℝ] Matrix b c ℂ →ₗ[ℝ] Matrix a c ℂ :=
    LinearMap.mk₂ ℝ (fun A B => A * B) Matrix.add_mul Matrix.smul_mul
      Matrix.mul_add (fun r A B => Matrix.mul_smul A r B)
  have hBound (A : Matrix a b ℂ) (B : Matrix b c ℂ) : ‖mul A B‖ ≤ 1 * ‖A‖ * ‖B‖ := by
    change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
    simpa only [one_mul] using Matrix.l2_opNorm_mul A B
  exact mul.mkContinuous₂ 1 hBound

private def matrix_adjointCLM {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] :
    Matrix a b ℂ →L[ℝ] Matrix b a ℂ := by
  let adj : Matrix a b ℂ →ₗ[ℝ] Matrix b a ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by simpa only [RingHom.id_apply, star_trivial] using
        (Matrix.conjTranspose_smul r A) }
  have hBound (A : Matrix a b ℂ) : ‖adj A‖ ≤ 1 * ‖A‖ := by
    change ‖Aᴴ‖ ≤ 1 * ‖A‖
    rw [Matrix.l2_opNorm_conjTranspose, one_mul]
  exact adj.mkContinuous 1 hBound

/-! ### The same stage transport into the fixed target -/

private theorem polar_contDiffAt {I : Type u} [Fintype I] [DecidableEq I]
    {A B : E4 → AmbientMatrix I} {x : E4} (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x)
    (htest : ‖actualPolarTest (A x) (B x)‖ < 1) :
    ContDiffAt ℝ 1 (fun y => actualPolarComparison (A y) (B y)) x := by
  let M := AmbientMatrix I
  let S : Set (M × M) := {pq | ‖actualPolarTest pq.1 pq.2‖ < 1}
  let comparison : M × M → M := fun pq => actualPolarComparison pq.1 pq.2
  have hsmooth := the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain I
  have hopen : IsOpen S := hsmooth.1
  have hcomp : ContDiffOn ℝ ∞ comparison S := hsmooth.2
  have hmem : (A x, B x) ∈ S := htest
  have hat : ContDiffAt ℝ ∞ comparison (A x, B x) := hcomp.contDiffAt (hopen.mem_nhds hmem)
  have hOne : ContDiffAt ℝ 1 comparison (A x, B x) := hat.of_le (by simp)
  exact hOne.comp x (hA.prodMk hB)

theorem the_actual_stage_polars_keep_their_same_first_jets_in_the_fixed_target :
    ExpectedActualStagePolarsKeepTheirSameFirstJetsInTheFixedTarget.{u} := by
  intro I _ _ U K Pn P Q N ρ R V T hU hK hKU hρ hρlt hPn hP hQ hNative hPBound hNBound hPu hRow
  let A := AmbientMatrix I
  let Ptail := fun n => Pn (n + N)
  let samePolar := fun x => actualPolarComparison (P x) (P x)
  have hSame : EqOn samePolar P U := fun x hx => polar_same_projection (hNative x hx).1
  have hRight : EqOn (fun x => R x * P x) R U := fun x hx => (hNative x hx).2
  have hBound (x : E4) (hx : x ∈ K) :
      ‖P x‖ ≤ 1 ∧ ‖actualPolarTest (P x) (P x)‖ ≤ ρ := by
    refine ⟨(hPBound x hx).1, ?_⟩
    rw [polar_test_corner _ (hNative x (hKU hx)).1.2.1, sub_self, Matrix.mul_zero, Matrix.zero_mul,
      norm_zero]
    exact hρ
  have hTail : TendstoUniformlyOn Ptail P atTop K := uniform_tail hPu N
  have hDTail : TendstoUniformlyOn (fun n => fderiv ℝ (Ptail n)) (fderiv ℝ P) atTop K :=
    uniform_tail (the_actual_physical_four_rows_keep_their_same_uniform_frechet_derivative
      A K Pn P hRow) N
  have hVu : TendstoUniformlyOn V P atTop K :=
    (the_actual_varying_original_projections_converge_with_one_fixed_smooth_comparison
      I K Ptail P P ρ 1 hρ hρlt zero_le_one
      (fun x hx => ⟨(hBound x hx).1, hBound x hx⟩) hNBound hTail).congr_right
      (fun x hx => hSame (hKU hx))
  have hDVu : TendstoUniformlyOn (fun n => fderiv ℝ (V n)) (fderiv ℝ P) atTop K :=
    (the_actual_varying_original_projections_keep_their_first_jets_with_one_fixed_smooth_comparison
      I K U Ptail P P ρ hK hU hKU hρ hρlt (fun n => hPn (n + N)) hP hP
      hBound hNBound hTail hDTail).congr_right
      (fun x hx => (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
        (mem_of_superset (hU.mem_nhds (hKU hx)) (fun _ hy => hSame hy))))
  have hRat (x : E4) (hx : x ∈ K) : ContDiffAt ℝ 1 R x :=
    polar_contDiffAt (hP.contDiffAt (hU.mem_nhds (hKU hx))) (hQ.contDiffAt (hU.mem_nhds (hKU hx)))
      (hPBound x hx).2
  have hVat (n : ℕ) (x : E4) (hx : x ∈ K) : ContDiffAt ℝ 1 (V n) x :=
    polar_contDiffAt ((hPn (n + N)).contDiffAt (hU.mem_nhds (hKU hx)))
      (hP.contDiffAt (hU.mem_nhds (hKU hx))) ((hNBound n x hx).2.trans_lt hρlt)
  have hDR : ContinuousOn (fderiv ℝ R) K := fun x hx =>
    ((hRat x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hDP : ContinuousOn (fderiv ℝ P) K :=
    (hP.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  let L : A →L[ℝ] A →L[ℝ] A := matrix_productCLM
  have hProduct := bilinear_uniform_first_jets L hK
    (fun x hx => (hRat x hx).differentiableAt_one)
    (fun x hx => (hP.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_one)
    (fun _ x hx => (hRat x hx).differentiableAt_one)
    (fun n x hx => (hVat n x hx).differentiableAt_one)
    hDR hDP (uniform_const_sequence K R) hVu
    (uniform_const_sequence K (fderiv ℝ R)) hDVu
  refine ⟨fun x hx => ⟨hRat x hx, fun n => ⟨hVat n x hx, (hRat x hx).mul (hVat n x hx)⟩⟩,
    hDR, hVu, hDVu, ?_, ?_⟩
  · exact hProduct.2.1.congr_right (fun x hx => hRight (hKU hx))
  · refine hProduct.2.2.congr_right ?_
    intro x hx
    exact Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (mem_of_superset (hU.mem_nhds (hKU hx)) (fun _ hy => hRight hy))

/-! ### The actual target-frame compression -/

theorem the_actual_stage_target_frame_matrix_keeps_its_same_uniform_first_jets :
    ExpectedActualStageTargetFrameMatrixKeepsItsSameUniformFirstJets.{u} := by
  intro I _ _ U K Fstage F G T R N k kn hU hK hKU hF hG hStage hDiff hDR hFu hFrow hTu hDTu
  let A := AmbientMatrix I
  let C := FrameColumn I
  let CAdj := Matrix (Fin 2) (I × Fin 2) ℂ
  let H := fun x => (G x)ᴴ
  let Ftail := fun n => Fstage (n + N)
  let mulAC : A →L[ℝ] C →L[ℝ] C := matrix_productCLM
  let read : CAdj →L[ℝ] C →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := matrix_productCLM
  have hFat (x : E4) (hx : x ∈ K) : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_one
  have hStageAt (n : ℕ) (x : E4) (hx : x ∈ K) : DifferentiableAt ℝ (Ftail n) x :=
    ((hStage (n + N)).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_one
  have hDF : ContinuousOn (fderiv ℝ F) K :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hFtail := uniform_tail hFu N
  have hDFtail := uniform_tail (the_actual_physical_four_rows_keep_their_same_uniform_frechet_derivative
    C K Fstage F hFrow) N
  have hInner := bilinear_uniform_first_jets mulAC hK (fun x hx => (hDiff x hx).1) hFat
    (fun n x hx => (hDiff x hx).2 n) hStageAt hDR hDF hTu hFtail hDTu hDFtail
  let adj : C →L[ℝ] CAdj := matrix_adjointCLM
  have hGAt (x : E4) (hx : x ∈ K) : HasFDerivAt H (adj.comp (fderiv ℝ G x)) x :=
    adj.hasFDerivAt.comp x ((hG.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt_one).hasFDerivAt
  have hDH : ContinuousOn (fderiv ℝ H) K := by
    have hDg := (hG.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
    have hc : ContinuousOn (fun x => adj.comp (fderiv ℝ G x)) K :=
      ((ContinuousLinearMap.compL ℝ E4 C CAdj) adj).continuous.comp_continuousOn hDg
    exact hc.congr (fun x hx => (hGAt x hx).fderiv)
  have hOuter := bilinear_uniform_first_jets read hK
    (fun x hx => (hGAt x hx).differentiableAt)
    (fun x hx => (mulAC.hasFDerivAt_of_bilinear (hDiff x hx).1.hasFDerivAt
      (hFat x hx).hasFDerivAt).differentiableAt)
    (fun _ x hx => (hGAt x hx).differentiableAt)
    (fun n x hx => (mulAC.hasFDerivAt_of_bilinear ((hDiff x hx).2 n).hasFDerivAt
      (hStageAt n x hx).hasFDerivAt).differentiableAt)
    hDH hInner.1 (uniform_const_sequence K H) hInner.2.1
    (uniform_const_sequence K (fderiv ℝ H)) hInner.2.2
  exact hOuter.2


end KnotHolonomy.ProofExecution20261113.OriginalStagePolarTransportKeepsItsActualUniformFirstJets

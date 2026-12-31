import KnotHolonomy.ProofExecution20261113.OriginalConvergentFirstRowsAreAllTheClassicalDerivativesOfTheSameLimit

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
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
set_option maxHeartbeats 92000000
set_option maxRecDepth 28000
set_option maxHeartbeats 112000000
set_option maxRecDepth 40000
open OriginalConvergentFirstRowsAreAllTheClassicalDerivativesOfTheSameLimit
set_option maxHeartbeats 130000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeRatioHasItsClassicalLimitAndAllTheActualFirstRows

/-- Both the unitary equations and the determinant equation survive
pointwise convergence in the physical matrix space. -/
private theorem closed_special_unitary_limit
    (H : ℕ → E4 → Matrix2)
    (h : E4 → Matrix2)
    (X : Set E4)
    (hunit : ∀ n z, z ∈ X →
      H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hpoint : ∀ z ∈ X, Tendsto (fun n => H n z) atTop (𝓝 (h z))) :
    ∀ z ∈ X, h z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hdet : Continuous (Matrix.det : Matrix2 → ℂ) := by
    have hformula : (Matrix.det : Matrix2 → ℂ) =
        fun A : Matrix2 => A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
      funext Matrix.det_fin_two
    rw [hformula]
    fun_prop
  have hset :
      (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) =
        (unitary Matrix2 : Set Matrix2) ∩
          Matrix.det ⁻¹' ({1} : Set ℂ) := by
    ext A
    exact Matrix.mem_specialUnitaryGroup_iff
  have hclosed :
      IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set Matrix2) := by
    rw [hset]
    exact isClosed_unitary.inter (isClosed_singleton.preimage hdet)
  intro z hz
  exact hclosed.mem_of_tendsto (hpoint z hz)
    (Eventually.of_forall fun n => hunit n z hz)

/-- Read both adjoint coordinates through the actual real linear map.
The ratio multiplies the B row on the left and the W row on the right. -/
private theorem continuity_of_the_two_sided_expression :
    Continuous (fun p : Matrix2 × V × V =>
      p.1 * matrixRead p.2.2 - matrixRead p.2.1 * p.1) := by
  obtain ⟨read, _, hread, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have heq : matrixRead = (fun v : V => read v) := by
    funext v
    exact (hread v).symm
  have hc : Continuous matrixRead := by
    rw [heq]
    exact read.continuous
  have hratio : Continuous (fun p : Matrix2 × V × V => p.1) :=
    continuous_fst
  have hW : Continuous (fun p : Matrix2 × V × V => matrixRead p.2.1) :=
    hc.comp (continuous_fst.comp continuous_snd)
  have hB : Continuous (fun p : Matrix2 × V × V => matrixRead p.2.2) :=
    hc.comp (continuous_snd.comp continuous_snd)
  exact (hratio.mul hB).sub (hW.mul hratio)

/-- Pair the three sequences with their original common index. The compact
set allows a return from locally uniform convergence of the product to
uniform convergence over the whole set. -/
private theorem joint_limit_of_the_three_inputs
    (K : Set E4)
    (hK : IsCompact K)
    (H : ℕ → E4 → Matrix2)
    (h : E4 → Matrix2)
    (W B : ℕ → E4 → V)
    (w b : E4 → V)
    (hH : TendstoUniformlyOn H h atTop K)
    (hW : TendstoUniformlyOn W w atTop K)
    (hB : TendstoUniformlyOn B b atTop K) :
    TendstoUniformlyOn
      (fun n z => (H n z, W n z, B n z))
      (fun z => (h z, w z, b z)) atTop K := by
  have hpair :
      TendstoLocallyUniformlyOn
        (fun n z => (W n z, B n z))
        (fun z => (w z, b z)) atTop K :=
    hW.tendstoLocallyUniformlyOn.prodMk hB.tendstoLocallyUniformlyOn
  have htuple :
      TendstoLocallyUniformlyOn
        (fun n z => (H n z, W n z, B n z))
        (fun z => (h z, w z, b z)) atTop K :=
    hH.tendstoLocallyUniformlyOn.prodMk hpair
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    htuple

/-- Only the limiting triples have to lie in the compact image. Uniform
control with the first argument in this image allows the approximants
to take arbitrary values in the ambient product space. -/
private theorem continuous_expression_on_the_compact_limit
    (K : Set E4)
    (hK : IsCompact K)
    (F : ℕ → E4 → Matrix2 × V × V)
    (f : E4 → Matrix2 × V × V)
    (Φ : Matrix2 × V × V → Matrix2)
    (hf : ContinuousOn f K)
    (hΦ : Continuous Φ)
    (hlim : TendstoUniformlyOn F f atTop K) :
    TendstoUniformlyOn (fun n => Φ ∘ F n) (Φ ∘ f) atTop K := by
  have himage : IsCompact (f '' K) :=
    hK.image_of_continuousOn hf
  intro u hu
  let t : Set ((Matrix2 × V × V) × (Matrix2 × V × V)) :=
    {p | p.1 ∈ f '' K → (Φ p.1, Φ p.2) ∈ u}
  have ht : t ∈ uniformity (Matrix2 × V × V) :=
    himage.uniformContinuousAt_of_continuousAt Φ
      (fun _ _ => hΦ.continuousAt) hu
  have hnear :
      ∀ᶠ n in atTop, ∀ z ∈ K, (f z, F n z) ∈ t :=
    hlim t ht
  refine hnear.mono ?_
  intro n hn z hz
  have hzimage : f z ∈ f '' K :=
    ⟨z, hz, rfl⟩
  have hstep : f z ∈ f '' K → (Φ (f z), Φ (F n z)) ∈ u :=
    hn z hz
  exact hstep hzimage

/-- Use the signed two-sided formula at every point of a fixed compact
set to transfer convergence to the classical directional derivatives. -/
private theorem uniform_limit_for_one_actual_direction
    (K : Set E4)
    (hK : IsCompact K)
    (H : ℕ → E4 → Matrix2)
    (h : E4 → Matrix2)
    (W B : ℕ → E4 → V)
    (w b : E4 → V)
    (v : E4)
    (hrow : ∀ n z, z ∈ K →
      fderiv ℝ (H n) z v =
        H n z * matrixRead (B n z) - matrixRead (W n z) * H n z)
    (hc : ContinuousOn h K)
    (hw : ContinuousOn w K)
    (hb : ContinuousOn b K)
    (hH : TendstoUniformlyOn H h atTop K)
    (hW : TendstoUniformlyOn W w atTop K)
    (hB : TendstoUniformlyOn B b atTop K) :
    TendstoUniformlyOn
      (fun n z => fderiv ℝ (H n) z v)
      (fun z => h z * matrixRead (b z) - matrixRead (w z) * h z)
      atTop K := by
  let F : ℕ → E4 → Matrix2 × V × V :=
    fun n z => (H n z, W n z, B n z)
  let f : E4 → Matrix2 × V × V :=
    fun z => (h z, w z, b z)
  let Φ : Matrix2 × V × V → Matrix2 :=
    fun p => p.1 * matrixRead p.2.2 - matrixRead p.2.1 * p.1
  have hf : ContinuousOn f K :=
    hc.prodMk (hw.prodMk hb)
  have hΦ : Continuous Φ :=
    continuity_of_the_two_sided_expression
  have hlim : TendstoUniformlyOn F f atTop K :=
    joint_limit_of_the_three_inputs K hK H h W B w b hH hW hB
  have hproducts :
      TendstoUniformlyOn (fun n => Φ ∘ F n) (Φ ∘ f) atTop K :=
    continuous_expression_on_the_compact_limit K hK F f Φ hf hΦ hlim
  have hreplace (n : ℕ) :
      EqOn (Φ ∘ F n) (fun z => fderiv ℝ (H n) z v) K := by
    intro z hz
    exact (hrow n z hz).symm
  exact hproducts.congr (Eventually.of_forall hreplace)


theorem the_same_limiting_ratio_obeys_the_actual_two_sided_row_identity_in_the_operator_norm_limit :
  ∀ (X : Set E4) (H : ℕ → E4 → Matrix2) (h : E4 → Matrix2)
    (W B : ℕ → Fin 4 → E4 → V) (w b : Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    IsOpen X → (∀ n, ContDiffOn ℝ 1 (H n) X) →
    (∀ n z, z ∈ X → H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n j z, z ∈ X → fderiv ℝ (H n) z (e j) =
      H n z * matrixRead (B n j z) - matrixRead (W n j z) * H n z) →
    ContinuousOn h X →
    (∀ K : Set E4, IsCompact K → K ⊆ X → TendstoUniformlyOn H h atTop K) →
    (∀ j, ContinuousOn (w j) X ∧ ContinuousOn (b j) X ∧
      TendstoUniformlyOn (fun n => W n j) (w j) atTop X ∧
      TendstoUniformlyOn (fun n => B n j) (b j) atTop X) →
    (∀ z ∈ X, h z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    let D := fun j z => h z * matrixRead (b j z) - matrixRead (w j z) * h z
    ContDiffOn ℝ 1 h X ∧
    (∀ z ∈ X, ∀ j, fderiv ℝ h z (e j) = D j z) ∧
    ∀ K : Set E4, IsCompact K → K ⊆ X →
      TendstoUniformlyOn (fun n => fderiv ℝ (H n)) (fderiv ℝ h) atTop K := by
  intro X H h W B w b e hX hsmooth hunit hrow hc hH hfields
  have hpoint :
      ∀ z ∈ X, Tendsto (fun n => H n z) atTop (𝓝 (h z)) := by
    intro z hz
    have hsub : ({z} : Set E4) ⊆ X :=
      singleton_subset_iff.mpr hz
    have hsingle : TendstoUniformlyOn H h atTop {z} :=
      hH {z} isCompact_singleton hsub
    exact hsingle.tendsto_at (mem_singleton z)
  have hspecial :
      ∀ z ∈ X, h z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    closed_special_unitary_limit H h X hunit hpoint
  refine ⟨hspecial, ?_⟩
  let D : Fin 4 → E4 → Matrix2 :=
    fun j z => h z * matrixRead (b j z) - matrixRead (w j z) * h z
  have hD : ∀ j, ContinuousOn (D j) X := by
    intro j
    obtain ⟨hw, hb, _, _⟩ := hfields j
    have htuple :
        ContinuousOn (fun z => (h z, w j z, b j z)) X :=
      hc.prodMk (hw.prodMk hb)
    exact continuity_of_the_two_sided_expression.comp_continuousOn htuple
  have hconv :
      ∀ K : Set E4, IsCompact K → K ⊆ X → ∀ j,
        TendstoUniformlyOn
          (fun n z => fderiv ℝ (H n) z (e j))
          (D j) atTop K := by
    intro K hK hsub j
    obtain ⟨hw, hb, hWlim, hBlim⟩ := hfields j
    have hidentity :
        ∀ n z, z ∈ K → fderiv ℝ (H n) z (e j) =
          H n z * matrixRead (B n j z) -
            matrixRead (W n j z) * H n z := by
      intro n z hz
      exact hrow n j z (hsub hz)
    have hratio : TendstoUniformlyOn H h atTop K :=
      hH K hK hsub
    have hleft :
        TendstoUniformlyOn (fun n => W n j) (w j) atTop K :=
      hWlim.mono hsub
    have hright :
        TendstoUniformlyOn (fun n => B n j) (b j) atTop K :=
      hBlim.mono hsub
    exact uniform_limit_for_one_actual_direction
      K hK H h (fun n => W n j) (fun n => B n j)
      (w j) (b j) (e j) hidentity
      (hc.mono hsub) (hw.mono hsub) (hb.mono hsub)
      hratio hleft hright
  exact locally_uniform_limits_of_all_four_actual_directional_rows_determine_the_classical_matrix_derivative
    X H h D hX hsmooth hpoint hD hconv

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeRatioHasItsClassicalLimitAndAllTheActualFirstRows

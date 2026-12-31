import KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorCurvatureGivesItsSamePhysicalChernDensity

noncomputable section
namespace KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorChernDensityIsItsSameNormalizedASDEnergy
open Set Filter MeasureTheory Matrix Complex
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 22000000

section D207ExactDensity

open KnotHolonomy.FullContracts20261013
open ASDSectors (SU2Model)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)

open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace BigOperators

private abbrev d207_curv (P : Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  fderiv ℝ (P j) x (S4StereographicMetric.basis i) -
    fderiv ℝ (P i) x (S4StereographicMetric.basis j) + P i x * P j x - P j x * P i x

private abbrev d207_chern (F : Fin 4 → Fin 4 → Matrix2) : ℝ :=
  2 * ((Matrix.trace (F 0 1 * F 2 3)) - (Matrix.trace (F 0 2 * F 1 3)) +
    (Matrix.trace (F 0 3 * F 1 2))).re

set_option backward.isDefEq.respectTransparency false in
private theorem d207_trace_square (T : V) :
    (Matrix.trace (matrixRead T * matrixRead T)).re = -2 * ‖T‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hm : ASDAdjoint.modelMatrix T = LinearMap.toMatrix b.toBasis b.toBasis
      (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap := by
    ext i j
    simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, b]
  have hs : (ASDAdjoint.AdjointFiber.toEnd SU2Model T).adjoint =
      -(ASDAdjoint.AdjointFiber.toEnd SU2Model T) := by
    have h := T.property.1
    change star T.val = -T.val at h
    exact h
  have h := ASDAdjoint.AdjointFiber.norm_sq_trace SU2Model T
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis] at h
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    hs] at h
  simp only [ContinuousLinearMap.toLinearMap_neg, map_neg, ← hm,
    Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  change (Matrix.trace (ASDAdjoint.modelMatrix T * ASDAdjoint.modelMatrix T)).re = _
  linarith

private theorem d207_sum4 {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := by decide
  have h2 : (0 : Fin 2).succ.succ = (2 : Fin 4) := by decide
  have h3 : (0 : Fin 1).succ.succ.succ = (3 : Fin 4) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc, h1, h2, h3]

private theorem d207_coordinateTwoSquare_nonneg (F : Fin 4 → Fin 4 → V) :
    0 ≤ coordinateTwoSquare F :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

set_option backward.isDefEq.respectTransparency false in
private theorem d207_chern_eq_twice (P : Fin 4 → E4 → Matrix2) (x : E4)
    (F : Fin 4 → Fin 4 → V)
    (hF : ∀ i j, d207_curv P i j x = matrixRead (F i j))
    (hASD : ∀ l : Fin 6,
      F (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) +
        F (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)) = 0) :
    d207_chern (fun i j => d207_curv P i j x) = 2 * coordinateTwoSquare F := by
  rcases the_original_adjoint_rows_read_the_same_unitary_matrix with ⟨hInj, hSub, _, _, _⟩
  have hZero : matrixRead (0 : V) = (0 : Matrix2) := by
    ext i j
    simp [matrixRead, ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  have hNeg (A : V) : matrixRead (-A) = -matrixRead A := by
    simpa only [zero_sub, hZero] using hSub (0 : V) A
  have hSkew (i j : Fin 4) : F j i = -F i j := by
    apply hInj
    rw [hNeg, ← hF j i, ← hF i j]
    dsimp only [d207_curv]
    abel
  have hDiag (i : Fin 4) : F i i = 0 := by
    apply hInj
    rw [hZero, ← hF i i]
    simp [d207_curv]
  have h01 : F 0 1 + F 2 3 = 0 := by
    simpa [ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
      using hASD (0 : Fin 6)
  have h02 : F 0 2 + F 3 1 = 0 := by
    simpa [ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
      using hASD (1 : Fin 6)
  have h03 : F 0 3 + F 1 2 = 0 := by
    simpa [ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
      using hASD (2 : Fin 6)
  have h23 : F 2 3 = -F 0 1 := by
    calc
      _ = -F 0 1 + (F 0 1 + F 2 3) := by abel
      _ = _ := by rw [h01, add_zero]
  have h31 : F 3 1 = -F 0 2 := by
    calc
      _ = -F 0 2 + (F 0 2 + F 3 1) := by abel
      _ = _ := by rw [h02, add_zero]
  have h13 : F 1 3 = F 0 2 := by rw [hSkew 3 1, h31, neg_neg]
  have h12 : F 1 2 = -F 0 3 := by
    calc
      _ = -F 0 3 + (F 0 3 + F 1 2) := by abel
      _ = _ := by rw [h03, add_zero]
  have hBack (i j : Fin 4) : ‖F j i‖ ^ 2 = ‖F i j‖ ^ 2 := by rw [hSkew i j, norm_neg]
  have hCoord : coordinateTwoSquare F = 2 * (‖F 0 1‖ ^ 2 + ‖F 0 2‖ ^ 2 + ‖F 0 3‖ ^ 2) := by
    simp only [coordinateTwoSquare, d207_sum4, hDiag, norm_zero,
      hBack 0 1, hBack 0 2, hBack 0 3, hBack 1 2, hBack 1 3, hBack 2 3,
      h23, h13, h12, norm_neg]
    ring
  rw [hCoord]
  dsimp only [d207_chern]
  rw [hF 0 1, hF 2 3, hF 0 2, hF 1 3, hF 0 3, hF 1 2, h23, h13, h12]
  simp only [hNeg, Matrix.mul_neg, Matrix.trace_neg, Complex.add_re, Complex.sub_re,
    Complex.neg_re, d207_trace_square]
  ring

end D207ExactDensity

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

private theorem d207_energy_overlap {I : Type*} (U : Set E4)
    (W : I → I → Set E4) (T : I → I → E4 → E4) (r : I → ℝ)
    (density εflat : I → E4 → ℝ)
    (hInside : ∀ c d x, x ∈ W c d → x ∈ U ∧ T c d x ∈ U)
    (hDensity : ∀ c d x, x ∈ W c d →
      density c x = (r c / r d) ^ 4 * density d (T c d x))
    (hTwice : ∀ c x, x ∈ U → density c x = 2 * εflat c x) :
    ∀ c d x, x ∈ W c d → εflat c x = (r c / r d) ^ 4 * εflat d (T c d x) := by
  intro c d x hx
  obtain ⟨hc, hd⟩ := hInside c d x hx
  calc
    εflat c x = density c x / 2 := by rw [hTwice c x hc]; ring
    _ = ((r c / r d) ^ 4 * density d (T c d x)) / 2 := by
      rw [hDensity c d x hx]
    _ = (r c / r d) ^ 4 * εflat d (T c d x) := by
      rw [hTwice d (T c d x) hd]
      ring

private theorem d207_energy_glue {I : Type*}
    (U : Set E4) (domain : I → Set E4) (chart : I → E4 → E4)
    (r : I → ℝ) (density εflat : I → E4 → ℝ) (Dphys : E4 → ℝ)
    (hDom : ∀ c, domain c = chart c '' U)
    (hOpen : ∀ c, IsOpen (domain c))
    (hSmooth : ContDiffOn ℝ ∞ Dphys (⋃ c, domain c))
    (hZero : ∀ p ∉ (⋃ c, domain c), Dphys p = 0)
    (hRead : ∀ c x, x ∈ U → Dphys (chart c x) = (r c)⁻¹ ^ 4 * density c x)
    (hTwice : ∀ c x, x ∈ U → density c x = 2 * εflat c x)
    (hNonneg : ∀ c x, x ∈ U → 0 ≤ εflat c x) :
    Measurable (fun p => Dphys p / 2) ∧
      ContDiffOn ℝ ∞ (fun p => Dphys p / 2) (⋃ c, domain c) ∧
      (∀ p, 0 ≤ Dphys p / 2 ∧ Dphys p = 2 * (Dphys p / 2)) ∧
      (∀ p ∉ (⋃ c, domain c), Dphys p / 2 = 0) ∧
      (∀ c x, x ∈ U → Dphys (chart c x) / 2 = (r c)⁻¹ ^ 4 * εflat c x) := by
  classical
  let Ω : Set E4 := ⋃ c, domain c
  let εphys : E4 → ℝ := fun p => Dphys p / 2
  change Measurable εphys ∧ ContDiffOn ℝ ∞ εphys Ω ∧
    (∀ p, 0 ≤ εphys p ∧ Dphys p = 2 * εphys p) ∧
    (∀ p ∉ Ω, εphys p = 0) ∧
    (∀ c x, x ∈ U → εphys (chart c x) = (r c)⁻¹ ^ 4 * εflat c x)
  have hΩ : IsOpen Ω := isOpen_iUnion hOpen
  have hs : ContDiffOn ℝ ∞ εphys Ω := hSmooth.div_const 2
  have hz (p : E4) (hp : p ∉ Ω) : εphys p = 0 := by
    change Dphys p / 2 = 0
    rw [hZero p hp, zero_div]
  have hf : Ω.piecewise εphys (fun _ => (0 : ℝ)) = εphys := by
    funext p
    by_cases hp : p ∈ Ω
    · simp only [Set.piecewise, if_pos hp]
    · simp only [Set.piecewise, if_neg hp, hz p hp]
  have hm : Measurable εphys := by
    rw [← hf]
    exact hs.continuousOn.measurable_piecewise continuousOn_const hΩ.measurableSet
  have he (c : I) (x : E4) (hx : x ∈ U) :
      εphys (chart c x) = (r c)⁻¹ ^ 4 * εflat c x := by
    change Dphys (chart c x) / 2 = (r c)⁻¹ ^ 4 * εflat c x
    rw [hRead c x hx, hTwice c x hx]
    ring
  refine ⟨hm, hs, fun p => ⟨?_, ?_⟩, hz, he⟩
  · by_cases hp : p ∈ Ω
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (show p ∈ ⋃ c, domain c from hp)
      rw [hDom c] at hc
      obtain ⟨x, hx, hxp⟩ := hc
      rw [← hxp, he c x hx]
      exact mul_nonneg ((show Even (4 : ℕ) from ⟨2, by norm_num⟩).pow_nonneg ((r c)⁻¹))
        (hNonneg c x hx)
    · simpa only [hz p hp] using (le_refl (0 : ℝ))
  · change Dphys p = 2 * (Dphys p / 2)
    ring

open MeasureTheory Filter
open scoped ENNReal

open private d205_weighted_cells from KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorCurvatureGivesItsSamePhysicalChernDensity

private theorem d207_compact_energy_measures {Ω K : Set E4}
    (εphys Dphys : E4 → ℝ) (hE : ContinuousOn εphys Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hEmeas : Measurable εphys) (hENonneg : ∀ p, 0 ≤ εphys p)
    (hDouble : ∀ p, Dphys p = 2 * εphys p) :
    let μ := (volume : Measure E4).restrict K
    let νE := μ.withDensity (fun p => ENNReal.ofReal (εphys p))
    let νD := μ.withDensity (fun p => ENNReal.ofReal (Dphys p))
    IntegrableOn εphys K ∧ IsFiniteMeasure νE ∧ IsFiniteMeasure νD ∧
      νD = (2 : ℝ≥0∞) • νE := by
  intro μ νE νD
  have hEi : Integrable εphys μ := (hE.mono hKΩ).integrableOn_compact hK
  have hDi : Integrable Dphys μ := by
    rw [show Dphys = (fun p => 2 * εphys p) from funext hDouble]
    exact hEi.const_mul 2
  have hDNonneg (p : E4) : 0 ≤ Dphys p := by
    rw [hDouble]
    exact mul_nonneg (by norm_num) (hENonneg p)
  have hFinite (g : E4 → ℝ) (hg : Integrable g μ) (hg0 : ∀ p, 0 ≤ g p) :
      IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (g p))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hEi, hFinite εphys hEi hENonneg, hFinite Dphys hDi hDNonneg, ?_⟩
  have hTwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hDensity :
      (fun p => ENNReal.ofReal (Dphys p)) =
        (2 : ℝ≥0∞) • (fun p => ENNReal.ofReal (εphys p)) := by
    funext p
    simp only [hDouble, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), hTwo]
  change μ.withDensity (fun p => ENNReal.ofReal (Dphys p)) =
    (2 : ℝ≥0∞) • μ.withDensity (fun p => ENNReal.ofReal (εphys p))
  rw [hDensity]
  exact withDensity_smul 2 hEmeas.ennreal_ofReal



theorem the_same_exhausted_separator_chern_density_is_its_same_normalized_asd_energy :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C) ∧
    ∀ (σ₀ : ℕ → ℕ), StrictMono σ₀ →
      let Wp := fun cd : I × I => W cd.1 cd.2
      let hp := fun (cd : I × I) n => h n cd.1 cd.2
      let Dp := fun (cd : I × I) n => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow
        (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      ∃ (r : ℕ → ℕ) (Kex : (I × I) → ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (L : (cd : I × I) → (n : ℕ) → KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence.OverlapWindowLimit (Kex cd n))
        (H : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (D : (I × I) → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (G : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
        let q := σ₀ ∘ r
        StrictMono r ∧ StrictMono q ∧ StrictMono (τ ∘ q) ∧
        (StrictMono ι → StrictMono (k ∘ q)) ∧
        (∀ cd, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.IsActualOverlapCompactExhaustion (Wp cd) (Kex cd)) ∧
        KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.ExhaustedOverlapRowsOf Wp Kex
          (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd → ∃ j, K ⊆ interior (Kex cd j)) ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd →
          let νK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict K
          Tendsto (fun n => eLpNorm (fun x => hp cd (q n) x - H cd x) 6 νK) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun x => Dp cd (q n) i x - D cd i x) 6 νK) atTop (𝓝 0)) ∧
        (∀ cd x, x ∈ Wp cd → ((G cd x : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = H cd x) ∧
        (∀ cd, ContinuousOn (G cd) (Wp cd)) ∧
        (∀ c x, x ∈ W c c → G (c,c) x = 1) ∧
        (∀ c d l x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          G (c,d) x * G (d,l) (T c d x) = G (c,l) x) ∧
        (∀ c d x, x ∈ W c d → G (d,c) (T c d x) = (G (c,d) x)⁻¹) ∧
        (∀ n c d B, MeasurableSet B → B ⊆ W c d →
          (∫ x in B, f c (τ (q n)) x) = ∫ x in T c d '' B, f d (τ (q n)) x) ∧
        (∀ c d i, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapWeakDerivative (W c d) (H (c,d)) (D (c,d) i) i) ∧
        (∀ c d, ContDiffOn ℝ 1 (H (c,d)) (W c d)) ∧
        (∀ c d x, x ∈ W c d →
          HasFDerivAt (H (c,d)) (KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows.actualTransitionDerivative (fun i => D (c,d) i x)) x) ∧
        (∀ c d i x, x ∈ W c d → fderiv ℝ (H (c,d)) x (KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis i) = D (c,d) i x) ∧
        (∀ c i x, x ∈ W c c → D (c,c) i x = 0) ∧
        (∀ c d l i x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          D (c,d) i x * H (d,l) (T c d x) +
            (radius c.val / radius d.val) • (H (c,d) x * D (d,l) i (T c d x)) =
              D (c,l) i x) ∧
        let aL := fun c i (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
          ∑ z : Fin m, (@dite ℝ (x ∈ Kchart) (Classical.propDecidable _) (fun hx => vLim c z i ⟨x,hx⟩) (fun _ => 0)) • b z
        let M := KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead
        let Lc := fun c i x => M (aL c i x)
        let Rc := fun c d i x => M ((radius c.val / radius d.val) • aL d i (T c d x))
        let eᵢ := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.basis
        let derivative := fun (F : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 →
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i x => fderiv ℝ F x (eᵢ i)
        let curv := fun P i j x => derivative (P j) i x - derivative (P i) j x + P i x * P j x - P j x * P i x
        (∀ c i, ContinuousOn (aL c i) U) ∧
        (∀ c i (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
          IsCompact K → K ⊆ U →
          Tendsto (fun n => eLpNorm (fun x => aRead c (q n) i x - aL c i x) 6 (volume.restrict K)) atTop (𝓝 0)) ∧
        (∀ c d i x, x ∈ W c d →
          D (c,d) i x = H (c,d) x * Rc c d i x - Lc c i x * H (c,d) x) ∧
        ((∀ c i, ContDiffOn ℝ ∞ (Lc c i) U) →
          (∀ c d, ContDiffOn ℝ ∞ (H (c,d)) (W c d)) ∧
          (∀ c d i, ContDiffOn ℝ ∞ (D (c,d) i) (W c d)) ∧
          (∀ c d i x, x ∈ W c d →
            let inv := fun y => (↑((G (c,d) y)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            derivative inv i x = inv x * Lc c i x - Rc c d i x * inv x) ∧
          (∀ c d i j x, x ∈ W c d →
            let inv := (↑((G (c,d) x)⁻¹) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
            curv (Lc c) i j x = (radius c.val / radius d.val)^2 •
              (H (c,d) x * curv (Lc d) i j (T c d x) * inv)) ∧
          let chart := fun (c : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => c.val + radius c.val • x
          let chartInv := fun (c : I) (p : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius c.val)⁻¹ • (p - c.val)
          let domain := fun c : I => chart c '' U
          let Ω := ⋃ c : I, domain c
          let density := fun (c : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) =>
            2 * ((Matrix.trace (curv (Lc c) 0 1 x * curv (Lc c) 2 3 x)) -
              (Matrix.trace (curv (Lc c) 0 2 x * curv (Lc c) 1 3 x)) +
              (Matrix.trace (curv (Lc c) 0 3 x * curv (Lc c) 1 2 x))).re
          (∀ c, ContDiffOn ℝ ∞ (density c) U ∧ IsOpen (domain c) ∧
            Function.LeftInverse (chartInv c) (chart c) ∧
            Function.RightInverse (chartInv c) (chart c)) ∧
          (∀ c d x, x ∈ W c d →
            density c x = (radius c.val / radius d.val)^4 * density d (T c d x)) ∧
          ∃ (Dphys : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (cell : I → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
            ContDiffOn ℝ ∞ Dphys Ω ∧ (∀ p ∉ Ω, Dphys p = 0) ∧
            (∀ c x, x ∈ U → Dphys (chart c x) = (radius c.val)⁻¹ ^ 4 * density c x) ∧
            (∀ c, MeasurableSet (cell c) ∧ cell c ⊆ domain c) ∧
            Pairwise (fun c d : I => Disjoint (cell c) (cell d)) ∧ (⋃ c, cell c) = Ω ∧
            (∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω → IntegrableOn Dphys K) ∧
            (∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω →
              letI : Fintype I := centers.finite_toSet.fintype
              ∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → (∀ p, |w p| ≤ M₀) →
              (∀ c : I,
                IntegrableOn (fun x => w (chart c x) * density c x)
                  (chartInv c '' (K ∩ cell c)) ∧
                (∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x) =
                  ∫ p in K ∩ cell c, w p * Dphys p) ∧
              (∫ p in K, w p * Dphys p) =
                ∑ c : I, ∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * density c x) ∧
            ∀ (F : I → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → Fin 4 → Fin 4 → KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel),
              (∀ c x, x ∈ U → ∀ i j, curv (Lc c) i j x = KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (F c x i j)) →
              (∀ c x, x ∈ U → ∀ l : Fin 6,
                F c x (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst l) (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond l) +
                  F c x (KnotHolonomy.FullContracts20261013.ASDGeometry.pairFirst (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair l))
                    (KnotHolonomy.FullContracts20261013.ASDGeometry.pairSecond (KnotHolonomy.FullContracts20261013.ASDGeometry.complementaryPair l)) = 0) →
              let εflat := fun c x => KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (F c x)
              (∀ c x, x ∈ U → density c x = 2 * εflat c x) ∧
              (∀ c d x, x ∈ W c d → εflat c x =
                (radius c.val / radius d.val)^4 * εflat d (T c d x)) ∧
              ∃ εphys : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ,
                Measurable εphys ∧ ContDiffOn ℝ ∞ εphys Ω ∧
                (∀ p, 0 ≤ εphys p ∧ Dphys p = 2 * εphys p) ∧
                (∀ p ∉ Ω, εphys p = 0) ∧
                (∀ c x, x ∈ U → εphys (chart c x) = (radius c.val)⁻¹ ^ 4 * εflat c x) ∧
                (∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω →
                  let μ := (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict K
                  let νE := μ.withDensity (fun x => ENNReal.ofReal (εphys x))
                  let νD := μ.withDensity (fun x => ENNReal.ofReal (Dphys x))
                  IntegrableOn εphys K ∧ IsFiniteMeasure νE ∧ IsFiniteMeasure νD ∧
                  νD = (2 : ℝ≥0∞) • νE) ∧
                ∀ (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Ω →
                  letI : Fintype I := centers.finite_toSet.fintype
                  ∀ (w : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (M₀ : ℝ), Measurable w → (∀ p, |w p| ≤ M₀) →
                  (∀ c : I, IntegrableOn (fun x => w (chart c x) * εflat c x)
                    (chartInv c '' (K ∩ cell c)) ∧
                    (∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * εflat c x) =
                    ∫ p in K ∩ cell c, w p * εphys p) ∧
                  (∫ p in K, w p * εphys p) =
                      ∑ c : I, ∫ x in chartInv c '' (K ∩ cell c), w (chart c x) * εflat c x) := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  obtain ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, hLater⟩ :=
    OriginalExhaustedSeparatorCurvatureGivesItsSamePhysicalChernDensity.the_same_exhausted_separator_curvature_gives_its_same_physical_chern_density
      centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
      hRadius hs hTail hτ hδ hQ hC₃ hC₆ dm aGauge g a a₄ f v vLim
      hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable
  refine ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, ?_⟩
  intro σ₀ hσ₀ Wp hp Dp
  obtain ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple,
    hColorC, hColor6, hLaw, hLaterSmooth⟩ :=
    hLater σ₀ hσ₀
  refine ⟨r, Kex, L, H, D₀, G, hr, hq, hτq, hkq, hKex, hRows, hCompact, hStrong,
    hG, hGCont, hGOne, hGTriple, hGInv, hMassQ, hWeak, hDiff, hDeriv, hRead, hZero, hTriple, ?_⟩
  intro aL readM Lc Rc eᵢ derivative curv
  refine ⟨hColorC, hColor6, hLaw, ?_⟩
  intro hSmooth
  obtain ⟨hHSmooth, hDSmooth, hInvDerivative, hGaugeCurvature, hLocal, hOverlap, hGlued⟩ :=
    hLaterSmooth hSmooth
  refine ⟨hHSmooth, hDSmooth, hInvDerivative, hGaugeCurvature, ?_⟩
  intro chart chartInv domain Ω density
  refine ⟨hLocal, hOverlap, ?_⟩
  obtain ⟨Dphys, cell, hDS, hDZero, hDRead, hCell, hDisj, hUnion, hDInt, hDWeighted⟩ := hGlued
  refine ⟨Dphys, cell, hDS, hDZero, hDRead, hCell, hDisj, hUnion, hDInt, hDWeighted, ?_⟩
  intro F hF hASD εflat
  have hTwice (c : I) (x : E4) (hx : x ∈ U) : density c x = 2 * εflat c x :=
    d207_chern_eq_twice (Lc c) x (F c x) (hF c x hx) (hASD c x hx)
  have hFlatNonneg (c : I) (x : E4) (_ : x ∈ U) : 0 ≤ εflat c x :=
    d207_coordinateTwoSquare_nonneg (F c x)
  have hFlatOverlap (c d : I) (x : E4) (hx : x ∈ W c d) :
      εflat c x = (radius c.val / radius d.val)^4 * εflat d (T c d x) :=
    d207_energy_overlap U W T (fun i : I => radius i.val) density εflat
      (fun _ _ _ hw => hw) hOverlap hTwice c d x hx
  refine ⟨hTwice, hFlatOverlap, ?_⟩
  let εphys : E4 → ℝ := fun p => Dphys p / 2
  obtain ⟨hEMeas, hESmooth, hEPair, hEZero, hERead⟩ :=
    d207_energy_glue U domain chart (fun c : I => radius c.val) density εflat Dphys
      (fun _ => rfl) (fun c => (hLocal c).2.1) hDS hDZero hDRead hTwice hFlatNonneg
  refine ⟨εphys, hEMeas, hESmooth, hEPair, hEZero, hERead, ?_, ?_⟩
  · intro K hK hKΩ
    exact d207_compact_energy_measures εphys Dphys hESmooth.continuousOn hK hKΩ
      hEMeas (fun p => (hEPair p).1) (fun p => (hEPair p).2)
  · intro K hK hKΩ w M₀ hw hwB
    letI : Fintype I := centers.finite_toSet.fintype
    exact d205_weighted_cells (fun c : I => c.val) (fun c : I => radius c.val) U Ω K εphys εflat
      cell hRadius hK hKΩ hESmooth.continuousOn hERead hCell hDisj hUnion w M₀ hw hwB

end KnotHolonomy.ProofExecution20261113.OriginalExhaustedSeparatorChernDensityIsItsSameNormalizedASDEnergy

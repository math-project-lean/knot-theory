import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped _root_.Topology ContDiff BigOperators ENNReal Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPuncturedASDRescalesItsActualSmallAnnulus

open RoundS4CyclicGeometry (E4)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualPuncturedASDRescalesItsSameSmallAnnulus : Prop :=
  ∀ (R a b : ℝ) (C : Fin 4 → E4 → Matrix2) (Gv : Fin 4 → Fin 4 → E4 → V),
    let punctured := {x : E4 | x ≠ 0 ∧ ‖x‖ < R}
    let annulus := {x : E4 | a < ‖x‖ ∧ ‖x‖ < b}
    let G := nativeMatrixCurvature C (fun j i => derivativeRow (C i) j)
    let energyG := fun x => coordinateTwoSquare (fun i j => Gv i j x)
    let scale := fun (r : ℝ) (x : E4) => r • x
    let Cᵣ := fun (r : ℝ) i x => r • C i (scale r x)
    let Gᵣ := fun (r : ℝ) i j x => r ^ 2 • Gv i j (scale r x)
    let Fᵣ := fun r => nativeMatrixCurvature (Cᵣ r) (fun j i => derivativeRow (Cᵣ r i) j)
    let energyᵣ := fun r x => coordinateTwoSquare (fun i j => Gᵣ r i j x)
    let asd := fun (H : Fin 4 → Fin 4 → Matrix2) =>
      ∀ p : Fin 6, H (pairFirst p) (pairSecond p) +
        H (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0
    0 < R → 0 < a → a < b →
    (∀ i, ContDiffOn ℝ ∞ (C i) punctured) →
    (∀ x ∈ punctured,
      (∀ i j, matrixRead (Gv i j x) = G i j x ∧ Gv i j x = -Gv j i x) ∧
      asd (fun i j => G i j x)) →
    IntegrableOn energyG punctured (volume : Measure E4) →
    (∀ r : ℝ, 0 < r → r * b < R →
      IsOpen annulus ∧ MapsTo (scale r) annulus punctured ∧
      (∀ i, ContDiffOn ℝ ∞ (Cᵣ r i) annulus) ∧
      (∀ x ∈ annulus,
        (∀ i j, matrixRead (Gᵣ r i j x) = Fᵣ r i j x ∧
          Gᵣ r i j x = -Gᵣ r j i x) ∧ asd (fun i j => Fᵣ r i j x)) ∧
      (∀ Q : Set E4, MeasurableSet Q → Q ⊆ annulus →
        IntegrableOn (energyᵣ r) Q (volume : Measure E4) ∧
        (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) =
          ∫ y in (scale r '' Q), energyG y ∂(volume : Measure E4))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ * b ≤ R ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ∀ Q : Set E4, MeasurableSet Q → Q ⊆ annulus →
          0 ≤ (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) ∧
          (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) < ε


private theorem matrix_read_smul (r : ℝ) (v : V) :
    matrixRead (r • v) = r • matrixRead v := by
  ext i j
  rfl

private theorem derivative_row_scale (f : E4 → Matrix2) (r : ℝ) (x : E4)
    (h : DifferentiableAt ℝ f (r • x)) (j : Fin 4) :
    derivativeRow (fun z => r • f (r • z)) j x = r ^ 2 • derivativeRow f j (r • x) := by
  let D : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
  have hD : HasFDerivAt (fun z : E4 => r • z) D x := D.hasFDerivAt
  have hPull : HasFDerivAt (fun z : E4 => r • f (r • z))
      (r • (fderiv ℝ f (r • x)).comp D) x :=
    (h.hasFDerivAt.comp x hD).const_smul r
  rw [derivativeRow, hPull.fderiv]
  simp only [derivativeRow, _root_.smul_apply, ContinuousLinearMap.comp_apply, D,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two]

private theorem native_curvature_scale (C : Fin 4 → E4 → Matrix2) (r : ℝ) (x : E4)
    (h : ∀ i, DifferentiableAt ℝ (C i) (r • x)) (i j : Fin 4) :
    nativeMatrixCurvature (fun k z => r • C k (r • z))
        (fun l k => derivativeRow (fun z => r • C k (r • z)) l) i j x =
      r ^ 2 • nativeMatrixCurvature C (fun l k => derivativeRow (C k) l) i j (r • x) := by
  simp only [nativeMatrixCurvature, derivative_row_scale (C j) r x (h j) i,
    derivative_row_scale (C i) r x (h i) j, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_two, smul_add, smul_sub]

private theorem coordinate_two_square_scale (r : ℝ) (H : Fin 4 → Fin 4 → V) :
    coordinateTwoSquare (fun i j => r ^ 2 • H i j) = r ^ 4 * coordinateTwoSquare H := by
  have hTerm (i j : Fin 4) : ‖r ^ 2 • H i j‖ ^ 2 = r ^ 4 * ‖H i j‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    ring
  simp only [coordinateTwoSquare, hTerm, ← Finset.mul_sum]
  ring

private theorem coordinate_two_square_nonneg (H : Fin 4 → Fin 4 → V) :
    0 ≤ coordinateTwoSquare H := by
  unfold coordinateTwoSquare
  positivity

private theorem isOpen_punctured_norm_lt (s : ℝ) :
    IsOpen {x : E4 | x ≠ 0 ∧ ‖x‖ < s} := by
  exact isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)

private theorem small_punctured_norm_integral {f : E4 → ℝ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hf : IntegrableOn f {x : E4 | x ≠ 0 ∧ ‖x‖ < R} (volume : Measure E4)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
      (∫ x in {x : E4 | x ≠ 0 ∧ ‖x‖ < s}, f x ∂(volume : Measure E4)) < ε := by
  let radius (n : ℕ) := R / ((n : ℝ) + 1)
  let D (n : ℕ) := {x : E4 | x ≠ 0 ∧ ‖x‖ < radius n}
  have hRadiusPos (n : ℕ) : 0 < radius n := by
    dsimp [radius]
    positivity
  have hRadiusAnti : Antitone radius := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hRadiusZero : Tendsto radius atTop (𝓝 0) := by
    simpa only [radius, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := R)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hRadiusZeroIndex : radius 0 = R := by simp [radius]
  have hDmeas (n : ℕ) : MeasurableSet (D n) := (isOpen_punctured_norm_lt (radius n)).measurableSet
  have hDanti : Antitone D := by
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans_le (hRadiusAnti hmn)⟩
  have hDzero : IntegrableOn f (D 0) (volume : Measure E4) := by
    simpa only [D, hRadiusZeroIndex] using hf
  have hEmpty : (⋂ n, D n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hMem n : x ∈ D n := Set.mem_iInter.mp hx n
    have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr (hMem 0).1
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hRadiusZero).2 _ hxPos).exists
    exact (not_lt_of_ge hn.le) (hMem n).2
  have hLimit := tendsto_setIntegral_of_antitone hDmeas hDanti ⟨0, hDzero⟩
  rw [hEmpty, setIntegral_empty] at hLimit
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hLimit).2 _ hε).exists
  exact ⟨radius n, hRadiusPos n, hRadiusZeroIndex ▸ hRadiusAnti (Nat.zero_le n), hn⟩

theorem the_actual_punctured_asd_rescales_its_same_small_annulus :
    ExpectedActualPuncturedASDRescalesItsSameSmallAnnulus := by
  intro R a b C Gv punctured annulus G energyG scale Cᵣ Gᵣ Fᵣ energyᵣ asd
    hR ha hab hSmooth hNative hEnergy
  have hb : 0 < b := ha.trans hab
  have hPunctured : IsOpen punctured := isOpen_punctured_norm_lt R
  have hAnnulus : IsOpen annulus :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hMap (r : ℝ) (hr : 0 < r) (hrb : r * b < R) : MapsTo (scale r) annulus punctured := by
    intro x hx
    have hxPos : 0 < ‖x‖ := ha.trans hx.1
    have hxNorm : ‖scale r x‖ = r * ‖x‖ := by simp [scale, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    refine ⟨norm_pos_iff.mp ?_, ?_⟩
    · rw [hxNorm]
      exact mul_pos hr hxPos
    · rw [hxNorm]
      exact (mul_lt_mul_of_pos_left hx.2 hr).trans hrb
  have hNonneg (x : E4) : 0 ≤ energyG x :=
    coordinate_two_square_nonneg (fun i j => Gv i j x)
  have hQuartic (r : ℝ) (x : E4) : energyᵣ r x = r ^ 4 * energyG (scale r x) :=
    coordinate_two_square_scale r (fun i j => Gv i j (scale r x))
  have hMass (r : ℝ) (hr : 0 < r) (hrb : r * b < R)
      (Q : Set E4) (hQ : MeasurableSet Q) (hSub : Q ⊆ annulus) :
      IntegrableOn (energyᵣ r) Q (volume : Measure E4) ∧
        (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) =
          ∫ y in (scale r '' Q), energyG y ∂(volume : Measure E4) := by
    let f := punctured.indicator energyG
    have hf : Integrable f (volume : Measure E4) :=
      (integrable_indicator_iff hPunctured.measurableSet).2 hEnergy
    let g (x : E4) := r ^ 4 * f (scale r x)
    obtain ⟨hParentIntegrable, hParentMass⟩ :=
      OriginalPositivePlateauFitsTheActualInnerGoodBall.the_actual_affine_quartic_mass_uses_its_own_image
        f 0 r hr hf
    have hg : Integrable g (volume : Measure E4) := by
      simpa only [g, scale, zero_add] using hParentIntegrable
    have hMass : (∫ x in Q, g x) = ∫ y in scale r '' Q, f y := by
      simpa only [g, scale, zero_add] using hParentMass Q hQ
    have hAgree : EqOn (energyᵣ r) g Q := by
      intro x hx
      rw [hQuartic]
      change _ = r ^ 4 * punctured.indicator energyG (scale r x)
      rw [Set.indicator_of_mem (hMap r hr hrb (hSub hx))]
    have hImage : scale r '' Q ⊆ punctured := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMap r hr hrb (hSub hx)
    have hEmb : MeasurableEmbedding (scale r) :=
      (Homeomorph.smulOfNeZero r hr.ne' : E4 ≃ₜ E4).measurableEmbedding
    have hImageMeas : MeasurableSet (scale r '' Q) := hEmb.measurableSet_image.mpr hQ
    exact ⟨hg.integrableOn.congr_fun hAgree.symm hQ,
      (setIntegral_congr_fun hQ hAgree).trans (hMass.trans
        (setIntegral_congr_fun hImageMeas fun y hy => Set.indicator_of_mem (hImage hy) _))⟩
  constructor
  · intro r hr hrb
    refine ⟨hAnnulus, hMap r hr hrb, ?_, ?_, hMass r hr hrb⟩
    · intro i
      have hScale : ContDiff ℝ ∞ (scale r) := by
        exact (r • ContinuousLinearMap.id ℝ E4).contDiff
      exact ((hSmooth i).comp hScale.contDiffOn (hMap r hr hrb)).const_smul r
    · intro x hx
      have hTarget : scale r x ∈ punctured := hMap r hr hrb hx
      have hDiff (i : Fin 4) : DifferentiableAt ℝ (C i) (r • x) :=
        ((hSmooth i).contDiffAt (hPunctured.mem_nhds hTarget)).differentiableAt (by simp)
      have hCurv (i j : Fin 4) : Fᵣ r i j x = r ^ 2 • G i j (scale r x) :=
        native_curvature_scale C r x hDiff i j
      obtain ⟨hRead, hASD⟩ := hNative _ hTarget
      constructor
      · intro i j
        refine ⟨?_, ?_⟩
        · change matrixRead (r ^ 2 • Gv i j (scale r x)) = Fᵣ r i j x
          rw [matrix_read_smul, (hRead i j).1, hCurv]
        · change r ^ 2 • Gv i j (scale r x) = -(r ^ 2 • Gv j i (scale r x))
          rw [← smul_neg, (hRead i j).2]
      · intro p
        change Fᵣ r (pairFirst p) (pairSecond p) x +
          Fᵣ r (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0
        rw [hCurv, hCurv, ← smul_add, hASD p, smul_zero]
  · intro ε hε
    obtain ⟨s, hs, hsR, hsMass⟩ := small_punctured_norm_integral hR hε hEnergy
    refine ⟨s / b, div_pos hs hb, ?_, ?_⟩
    · rwa [div_mul_cancel₀ s hb.ne']
    · intro r hr hrδ Q hQ hSub
      have hrSmall : r * b < s := (lt_div_iff₀ hb).mp hrδ
      have hrR := hrSmall.trans_le hsR
      have hImageSmall : scale r '' Q ⊆ {y : E4 | y ≠ 0 ∧ ‖y‖ < s} := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨(hMap r hr hrR (hSub hx)).1, ?_⟩
        have hxNorm : ‖scale r x‖ = r * ‖x‖ := by
          simp [scale, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        rw [hxNorm]
        exact (mul_lt_mul_of_pos_left (hSub hx).2 hr).trans hrSmall
      have hSmallIntegrable : IntegrableOn energyG {y : E4 | y ≠ 0 ∧ ‖y‖ < s}
          (volume : Measure E4) :=
        hEnergy.mono_set fun _ hy => ⟨hy.1, hy.2.trans_le hsR⟩
      have hBound := setIntegral_mono_set hSmallIntegrable
        (Eventually.of_forall hNonneg) (Eventually.of_forall hImageSmall)
      have hEmb : MeasurableEmbedding (scale r) :=
        (Homeomorph.smulOfNeZero r hr.ne' : E4 ≃ₜ E4).measurableEmbedding
      rw [(hMass r hr hrR Q hQ hSub).2]
      exact ⟨setIntegral_nonneg (hEmb.measurableSet_image.mpr hQ) (fun x _ => hNonneg x),
        hBound.trans_lt hsMass⟩

end KnotHolonomy.ProofExecution20261113.OriginalPuncturedASDRescalesItsActualSmallAnnulus

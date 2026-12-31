import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath
import KnotHolonomy.Dots.Development.ManifoldConnections.Pullback
import Mathlib.Tactic.NoncommRing

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

open Set Filter Topology MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Elementwise ContDiff unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

namespace KnotHolonomy.ProofExecution20261113.OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem actual_endpoint_fderiv
    (B : E → MatrixTimePath) (hB : ∀ x s, B x s ∈ su2)
    {x : E} {dB : E →L[ℝ] MatrixTimePath} (hd : HasFDerivAt B dB x) :
    HasFDerivAt (fun y => (nonflatMatrixHolonomy (B y) (hB y) : Matrix2))
      ((actualSignedEndpointDuhamel (B x) (hB x)).comp dB) x := by
  let Y : E → Matrix2 := fun y => nonflatMatrixHolonomy (B y) (hB y)
  let L := actualSignedEndpointDuhamel (B x) (hB x)
  let M := ‖dB‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hBerr := hasFDerivAt_iff_isLittleO_nhds_zero.mp hd
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hSmall : ∀ᶠ v : E in 𝓝 0, ‖v‖ < ε / (128 * M^2) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (by simpa only [mem_ofPred_eq, norm_zero] using (div_pos hε (by positivity) :
        0 < ε / (128 * M^2)))
  filter_upwards [Asymptotics.isLittleO_iff.mp hBerr (by norm_num : 0 < (1 : ℝ)),
    Asymptotics.isLittleO_iff.mp hBerr (show 0 < ε/16 by positivity), hSmall]
    with v hv₁ hvε hvs
  let δ := B (x+v) - B x
  have hEq : B x + δ = B (x+v) := by dsimp [δ]; abel
  have hδ : ‖δ‖ ≤ M * ‖v‖ := by
    change ‖δ - dB v‖ ≤ 1 * ‖v‖ at hv₁
    calc
      ‖δ‖ = ‖(δ - dB v) + dB v‖ := by rw [sub_add_cancel]
      _ ≤ ‖δ - dB v‖ + ‖dB v‖ := norm_add_le ..
      _ ≤ 1 * ‖v‖ + ‖dB‖ * ‖v‖ := add_le_add hv₁ (dB.le_opNorm v)
      _ = M * ‖v‖ := by dsimp [M]; ring
  have hr : ‖Y (x+v) - Y x - L δ‖ ≤ 64 * ‖δ‖^2 := by
    have hLieδ : ∀ t, (B x + δ) t ∈ su2 := by
      rw [hEq]
      exact hB (x+v)
    have h := the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder
      (B x) δ (hB x) hLieδ
    simpa only [hEq, Y, L] using h
  have hk : 64 * M^2 * ‖v‖ ≤ ε/2 := by
    have h := (lt_div_iff₀ (show 0 < 128*M^2 by positivity)).mp hvs
    nlinarith only [h]
  change ‖Y (x+v) - Y x - L (dB v)‖ ≤ ε * ‖v‖
  have hsplit : Y (x+v) - Y x - L (dB v) =
      (Y (x+v) - Y x - L δ) + L (δ - dB v) := by rw [map_sub L δ (dB v)]; abel
  rw [hsplit]
  calc
    _ ≤ ‖Y (x+v) - Y x - L δ‖ + ‖L (δ-dB v)‖ := norm_add_le ..
    _ ≤ 64 * ‖δ‖^2 + 8 * ‖δ - dB v‖ :=
      add_le_add hr (actualSignedDuhamel_norm_apply_le _ _ _)
    _ ≤ (64 * M^2 * ‖v‖) * ‖v‖ + 8 * ((ε/16) * ‖v‖) := by
      apply add_le_add
      · calc
          _ ≤ 64 * (M * ‖v‖)^2 := by gcongr
          _ = _ := by ring
      · exact mul_le_mul_of_nonneg_left hvε (by norm_num)
    _ ≤ (ε/2)*‖v‖ + 8 * ((ε/16) * ‖v‖) :=
      add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg v)) le_rfl
    _ = _ := by ring

private def dt : ℝ × E := (1, 0)
private def dv (v : E) : ℝ × E := (0, v)

private abbrev TubeForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℝ × E) → (ℝ × E) →L[ℝ] Matrix2

/-- Actual velocity on the closed loop clock; outside the open parameter domain
only the unused zero extension is defined. -/
private def coefficientOn (V : Set E) (A : TubeForm E)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ V)) (x : E) : MatrixTimePath := by
  classical
  exact if hx : x ∈ V then ⟨fun s => A (s, x) dt,
    ((hA.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun _ => ⟨mem_univ _,hx⟩)).clm_apply
      continuous_const)⟩ else 0

@[simp] private theorem coefficientOn_read (V : Set E) (A : TubeForm E)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ V)) {x : E} (hx : x ∈ V) (s : I) :
    coefficientOn V A hA x s = A (s,x) dt := by
  simp [coefficientOn, hx]

private theorem coefficientOn_su2 (V : Set E) (A : TubeForm E)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ V))
    (hLie : ∀ p ∈ univ ×ˢ V, ∀ u, A p u ∈ su2) :
    ∀ x s, coefficientOn V A hA x s ∈ su2 := by
  intro x s
  by_cases hx : x ∈ V
  · rw [coefficientOn_read V A hA hx]
    exact hLie (s,x) ⟨mem_univ _, hx⟩ _
  · simp [coefficientOn, hx]

private theorem coefficientOn_hasFDerivAt (V : Set E) (hV : IsOpen V) (A : TubeForm E)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ V)) {x : E} (hx : x ∈ V) :
    ∃ D : E →L[ℝ] MatrixTimePath, HasFDerivAt (coefficientOn V A hA) D x ∧
      ∀ v s, D v s = (fderiv ℝ A (s,x) (dv v)) dt := by
  let W := (univ : Set ℝ) ×ˢ V
  have hW : IsOpen W := isOpen_univ.prod hV
  let inc : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let eval : ((ℝ × E) →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    ContinuousLinearMap.apply ℝ Matrix2 (dt : ℝ × E)
  let J := fun p : ℝ × E => (eval.comp (fderiv ℝ A p)).comp inc
  have hAs : ContDiffOn ℝ ∞ (fderiv ℝ A) W := hA.fderiv_of_isOpen hW (by simp)
  have hJ : ContinuousOn J W :=
    (contDiffOn_const.clm_comp hAs |>.clm_comp contDiffOn_const).continuousOn
  classical
  let L : E → C(I, E →L[ℝ] Matrix2) := fun y =>
    if hy : y ∈ V then ⟨fun s => J (s,y), hJ.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun _ => ⟨mem_univ _,hy⟩)⟩ else 0
  have hL (y : E) (hy : y ∈ V) (s : I) : L y s = J (s,y) := by simp [L, hy]
  have hLc : ContinuousOn L V := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have hg : ContinuousOn (fun p : E × I => J ((p.2 : ℝ),p.1)) (V ×ˢ univ) :=
      hJ.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousOn
        (fun p hp => ⟨mem_univ _,hp.1⟩)
    exact hg.congr fun p hp => hL p.1 hp.1 p.2
  have hs (y : E) (hy : y ∈ V) (s : I) :
      HasFDerivAt (fun z => coefficientOn V A hA z s) (L y s) y := by
    have hd := (hA (s,y) ⟨mem_univ _,hy⟩).contDiffAt
      (hW.mem_nhds ⟨mem_univ _,hy⟩)
    have hi : HasFDerivAt (fun z : E => ((s : ℝ),z)) inc y :=
      hasFDerivAt_prodMk_right (s : ℝ) y
    rw [hL y hy s]
    apply (eval.hasFDerivAt.comp y ((hd.differentiableAt (by simp)).hasFDerivAt.comp y hi)).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hy] with z hz
    exact coefficientOn_read V A hA hz s
  refine ⟨continuousTimeDerivative (L x), hasFDerivAt_continuousTimeFamily
    _ L hV hs hx (hLc.continuousAt (hV.mem_nhds hx)), ?_⟩
  intro v s
  rw [continuousTimeDerivative_apply, hL x hx]
  rfl

/-- Both endpoint connection terms cancel literally for the same normalized
unitary transport of the pulled form. No control of a bare spatial derivative
of the loop velocity appears on the right. -/
private theorem tube_endpoint_core
    (V : Set E) (hV : IsOpen V) (A : TubeForm E)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ V))
    (hLie : ∀ p ∈ univ ×ˢ V, ∀ u, A p u ∈ su2)
    (x : E) (hx : x ∈ V) (v : E) :
    let B := coefficientOn V A hA
    let hB := coefficientOn_su2 V A hA hLie
    let Y := fun y => (nonflatMatrixHolonomy (B y) (hB y) : Matrix2)
    let U := nonflatMatrixTransport (B x) (hB x)
    let k := fun s => matrixFormCurvature A (s,x) (1,0) (0,v)
    let D := fderiv ℝ Y x v + A (1,x) (0,v) * Y x - Y x * A (0,x) (0,v)
    DifferentiableAt ℝ Y x ∧
      D = Y x * (∫ s in (0:ℝ)..1, (U s)ᴴ * k s * U s) ∧
      ‖D‖ ≤ 8 * (∫ s in (0:ℝ)..1, ‖k s‖) := by
  intro B hB Y U k D
  obtain ⟨L,hL,hLread⟩ := coefficientOn_hasFDerivAt V hV A hA hx
  have hd := actual_endpoint_fderiv B hB hL
  let T := Icc (0 : ℝ) 1
  let a : ℝ → Matrix2 := fun s => A (s,x) dt
  let C : ℝ → Matrix2 := fun s => A (s,x) (dv v)
  let dC : ℝ → Matrix2 := fun s => (fderiv ℝ A (s,x) dt) (dv v)
  let b : ℝ → Matrix2 := fun s => (fderiv ℝ A (s,x) (dv v)) dt
  let Z : ℝ → Matrix2 := fun s => (U s)ᴴ * C s * U s
  let h : ℝ → Matrix2 := fun s => (U s)ᴴ * k s * U s
  let j : ℝ → Matrix2 := fun s => (U s)ᴴ * b s * U s
  have hW : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hcA (s : ℝ) : ContDiffAt ℝ ∞ A (s,x) :=
    (hA _ ⟨mem_univ _,hx⟩).contDiffAt (hW.mem_nhds ⟨mem_univ _,hx⟩)
  have hs (s : ℝ) : HasFDerivAt (fun t : ℝ => (t,x)) (ContinuousLinearMap.inl ℝ ℝ E) s :=
    hasFDerivAt_prodMk_left s x
  have hC (s : ℝ) : HasDerivAt C (dC s) s := by
    have hEval := (ContinuousLinearMap.apply ℝ Matrix2 (dv v)).hasFDerivAt (x := A (s,x))
    have hds := ((hcA s).differentiableAt (by simp)).hasFDerivAt.comp s (hs s)
    exact (hEval.comp s hds).hasDerivAt
  have hU (s : ℝ) (hT : s ∈ T) : HasDerivWithinAt U (-(a s * U s)) T s := by
    have h₀ := nonflatMatrixTransport_hasDerivWithinAt (B x) (hB x) hT
    let s₀ : I := ⟨s,hT⟩
    have heq : matrixTimeExtend (B x) s = a s := by
      change matrixTimeExtend (B x) (s₀ : ℝ) = a s
      rw [matrixTimeExtend_coe]
      exact coefficientOn_read V A hA hx s₀
    simpa only [heq] using h₀
  have hZ (s : ℝ) (hT : s ∈ T) : HasDerivWithinAt Z (h s + j s) T s := by
    have ha : (a s)ᴴ = -a s := (hLie _ ⟨mem_univ _,hx⟩ dt).1
    have hUd : HasDerivWithinAt (fun t => (U t)ᴴ) ((U s)ᴴ * a s) T s := by
      simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, ha, mul_neg, neg_neg]
        using matrix_hasDerivWithinAt_conjTranspose (hU s hT)
    have he := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_mul hUd (hC s).hasDerivWithinAt) (hU s hT)
    apply he.congr_deriv
    have hk : k s = dC s - b s + (a s * C s - C s * a s) := rfl
    simp only [h,j,hk]
    noncomm_ring
  have hdA : ContinuousOn (fderiv ℝ A) ((univ : Set ℝ) ×ˢ V) :=
    (hA.fderiv_of_isOpen hW (m := ∞) (by simp)).continuousOn
  have hemb : Continuous (fun s : ℝ => (s,x)) := continuous_id.prodMk continuous_const
  have hm : MapsTo (fun s : ℝ => (s,x)) (univ : Set ℝ) ((univ : Set ℝ) ×ˢ V) :=
    fun _ _ => ⟨mem_univ _, hx⟩
  have hDc := continuousOn_univ.mp (hdA.comp hemb.continuousOn hm)
  have hAc := continuousOn_univ.mp (hA.continuousOn.comp hemb.continuousOn hm)
  have hbc : Continuous b := (hDc.clm_apply continuous_const).clm_apply continuous_const
  have hkc : Continuous k := by
    dsimp only [k, matrixFormCurvature]
    exact (((hDc.clm_apply continuous_const).clm_apply continuous_const).sub hbc).add
      ((((hAc.clm_apply continuous_const).matrix_mul
        (hAc.clm_apply continuous_const))).sub
        ((hAc.clm_apply continuous_const).matrix_mul (hAc.clm_apply continuous_const)))
  have hUc : ContinuousOn U T := fun s ht => (hU s ht).continuousWithinAt
  have hUadj : ContinuousOn (fun s => (U s)ᴴ) T := fun s ht =>
    (matrix_hasDerivWithinAt_conjTranspose (hU s ht)).continuousWithinAt
  have hc (f : ℝ → Matrix2) (hf : Continuous f) :
      ContinuousOn (fun s => (U s)ᴴ * f s * U s) T := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuousOn_iff_continuous_domRestrict.mp hUadj).matrix_mul
      (hf.comp continuous_subtype_val)).matrix_mul
        (continuousOn_iff_continuous_domRestrict.mp hUc)
  have hi : IntervalIntegrable h volume 0 1 :=
    (hc k hkc).intervalIntegrable_of_Icc zero_le_one
  have hj : IntervalIntegrable j volume 0 1 :=
    (hc b hbc).intervalIntegrable_of_Icc zero_le_one
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs => (hZ s hs).continuousWithinAt)
    (fun s hs => (hZ s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hi.add hj)
  change (∫ s in (0:ℝ)..1, h s + j s) = Z 1 - Z 0 at hInt
  rw [intervalIntegral.integral_add hi hj] at hInt
  have hRel : (∫ s in (0:ℝ)..1, h s) = Z 1 - Z 0 - ∫ s in (0:ℝ)..1, j s := by
    rw [← hInt, add_sub_cancel_right]
  have hDu : fderiv ℝ Y x v = -(U 1 * ∫ s in (0:ℝ)..1, j s) := by
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, actualSignedEndpointDuhamel_apply,
      matrixTimePrimitive_apply]
    change -(U 1 * _) = _
    congr 1
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have ht : s ∈ T := by
      change s ∈ uIcc (0 : ℝ) 1 at hs
      change s ∈ Icc (0 : ℝ) 1
      rwa [uIcc_of_le zero_le_one] at hs
    let s₀ : I := ⟨s,ht⟩
    change matrixTimeExtend _ (s₀ : ℝ) = _
    rw [matrixTimeExtend_coe, actualOrderedInsertion_apply, hLread]
    rfl
  have h0 : U 0 = 1 := nonflatMatrixTransport_initial _ _
  have hUnit (s : ℝ) (ht : s ∈ T) : U s * (U s)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      ((Matrix.mem_specialUnitaryGroup_iff.mp
        (nonflatMatrixTransport_mem_SU2 (B x) (hB x) ht)).1)
  have hY : Y x = U 1 := rfl
  have h1T : (1 : ℝ) ∈ T := by simp [T]
  have hEq : D = Y x * (∫ s in (0:ℝ)..1, h s) := by
    have hEnd : U 1 * Z 1 = C 1 * U 1 := by
      simp only [Z, ← mul_assoc, hUnit 1 h1T, one_mul]
    have hStart : Z 0 = C 0 := by simp [Z,h0]
    change fderiv ℝ Y x v + C 1 * Y x - Y x * C 0 = _
    rw [hDu, hY, hRel, mul_sub, mul_sub, hEnd, hStart]
    abel
  refine ⟨hd.differentiableAt, hEq, ?_⟩
  rw [hEq,hY]
  have hUone (s : ℝ) (ht : s ∈ T) : ‖U s‖ ≤ 1 :=
    actual_su2_norm_le_one ⟨U s, nonflatMatrixTransport_mem_SU2 (B x) (hB x) ht⟩
  have hhp (s : ℝ) (ht : s ∈ T) : ‖h s‖ ≤ 4 * ‖k s‖ := by
    calc
      _ ≤ 2 * (2 * ‖(U s)ᴴ‖ * ‖k s‖) * ‖U s‖ :=
        (actual_mul_norm_le_two _ _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (actual_mul_norm_le_two _ _) (by norm_num))
            (norm_nonneg _))
      _ ≤ 2 * (2 * 1 * ‖k s‖) * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((actual_adjoint_norm_le _).trans (hUone s ht)) (by norm_num))
              (norm_nonneg _)) (by norm_num))
          (hUone s ht) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hIle : ‖∫ s in (0:ℝ)..1, h s‖ ≤ 4 * ∫ s in (0:ℝ)..1, ‖k s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one
        ((hc k hkc).norm.intervalIntegrable_of_Icc zero_le_one)
        ((continuous_const.mul hkc.norm).intervalIntegrable 0 1) hhp)
  calc
    _ ≤ 2 * ‖U 1‖ * ‖∫ s in (0:ℝ)..1, h s‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (4 * ∫ s in (0:ℝ)..1, ‖k s‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hUone 1 h1T) (by norm_num)) hIle
        (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- One actual unscaled velocity family and its exact curvature variation on
the entire open geometry domain. No choice may depend on the direction. -/
theorem the_same_tube_endpoint_has_its_actual_covariant_curvature_integral :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : Set X), IsOpen V → ∀ (A : (ℝ × X) → (ℝ × X) →L[ℝ] Matrix2),
    ContDiffOn ℝ ∞ A (univ ×ˢ V) →
    (∀ p ∈ univ ×ˢ V, ∀ u, A p u ∈ su2) →
    ∃ (B : X → MatrixTimePath) (hB : ∀ x s, B x s ∈ su2),
      (∀ (x : X) (s : I), x ∈ V → B x s = A (s,x) (1,0)) ∧
      ∀ (x : X), x ∈ V → ∀ (v : X),
        let Y := fun y => (nonflatMatrixHolonomy (B y) (hB y) : Matrix2)
        let U := nonflatMatrixTransport (B x) (hB x)
        let k := fun s => matrixFormCurvature A (s,x) (1,0) (0,v)
        let D := fderiv ℝ Y x v + A (1,x) (0,v) * Y x - Y x * A (0,x) (0,v)
        DifferentiableAt ℝ Y x ∧
          D = Y x * (∫ s in (0:ℝ)..1, (U s)ᴴ * k s * U s) ∧
          ‖D‖ ≤ 8 * (∫ s in (0:ℝ)..1, ‖k s‖) := by
  intro X _ _ V hV A hA hLie
  exact ⟨coefficientOn V A hA, coefficientOn_su2 V A hA hLie,
    fun _ s hx => coefficientOn_read V A hA hx s, tube_endpoint_core V hV A hA hLie⟩

end KnotHolonomy.ProofExecution20261113.OriginalTubeHolonomyHasItsActualCovariantCurvatureInsertion

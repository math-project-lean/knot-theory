import KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
open Set Filter Function MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors (SU2Model)
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2 mem_su2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead curvatureRow the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit

open private inverse_sqrt_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private frobenius_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private exact_pair_trace_split adjoint_coefficient_swap from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
open private pairedWedge pairedWedge_eq_sum tracePair tracePair_symmetric tracePair_value trace_comp_matrix
    trace_comp_coefficients from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private matrix_eq from
  KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev Row := Fin 4 → Fin 4 → V
private abbrev C4 := Fin 4 → ℝ

/-- The same ordered matrix coefficient used by the actual B2842 nonabelian Stokes,
with both the sign of the 13 term and the normalization retained. -/
def orderedNativeLogWedgeDensity (F : Row) : ℝ :=
  (2 * (Matrix.trace
    (matrixRead (F 0 1) * matrixRead (F 2 3) -
      matrixRead (F 0 2) * matrixRead (F 1 3) +
      matrixRead (F 0 3) * matrixRead (F 1 2))).re) / (8 * Real.pi ^ 2)

def actualOrderedMetricFrame (G Q : Mat4) : Prop :=
  Qᵀ * (G * Q) = 1 ∧ 0 < Q.det

def metricFrameCurvatureRow (Q : Mat4) (F : Row) (i j : Fin 4) : V :=
  ∑ a : Fin 4, ∑ b : Fin 4, (Q a i * Q b j) • F a b

def originalHodgeSlots (F : Row) (l : Fin 6) : V :=
  F (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)

/-- Genuine pointwise Hodge projector in each positively oriented metric ON coframe.
There is no use of the energy minus a Chern term in this definition. -/
def actualMetricPlusProjection (Q : Mat4) (F : Row) (l : Fin 6) : V :=
  (1 / 2 : ℝ) • (originalHodgeSlots (metricFrameCurvatureRow Q F) l +
    originalHodgeSlots (metricFrameCurvatureRow Q F) (ASDGeometry.complementaryPair l))

def actualMetricFrameWeightedPlusDensity (G Q : Mat4) (F : Row) : ℝ :=
  Real.sqrt G.det * ∑ l : Fin 6, ‖actualMetricPlusProjection Q F l‖ ^ 2

def physicalMetricPlusDensity (g : MetricField) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (x : E4) : ℝ :=
  actualMetricFrameWeightedPlusDensity (g x) (CFC.sqrt (g x))⁻¹
    (curvatureRow (fun i => A i x) (fun i j => J i j x))

private theorem physical_curvature_is_antisymmetric (A : Fin 4 → V)
    (J : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    curvatureRow A J j i = -curvatureRow A J i j := by
  obtain ⟨hinj,hsub,hadd,hbr,_⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have hz : matrixRead (0 : V) = 0 := by
    simpa only [sub_self] using hsub (0 : V) 0
  apply hinj
  rw [show -curvatureRow A J i j = 0 - curvatureRow A J i j by simp]
  simp only [hsub, hz, curvatureRow, hadd, hbr]
  abel

private def evalRows (F : Row) (u v : C4) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4, (u i * v j) • F i j

private theorem diagonal_eval_rows_is_zero (F : Row) (hF : ∀ i j, F j i = -F i j) (u : C4) :
    evalRows F u u = 0 := by
  have hs : evalRows F u u = -evalRows F u u := by
    unfold evalRows
    calc
      (∑ i : Fin 4, ∑ j : Fin 4, (u i * u j) • F i j) =
          ∑ j : Fin 4, ∑ i : Fin 4, (u i * u j) • F i j := Finset.sum_comm
      _ = -(∑ j : Fin 4, ∑ i : Fin 4, (u j * u i) • F j i) := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hF j i, smul_neg, mul_comm (u i)]
  have h : (2 : ℝ) • evalRows F u u = 0 := by
    calc
      _ = evalRows F u u + evalRows F u u := two_smul ℝ (evalRows F u u)
      _ = -evalRows F u u + evalRows F u u := congrArg (fun z : V => z + evalRows F u u) hs
      _ = 0 := neg_add_cancel (evalRows F u u)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- A finite-dimensional, pointwise alternating two-form in the original coordinate
basis. There is no smoothness or inverse chart assumption on a pointwise coframe. -/
private def rowAlternatingMap (F : Row) (hF : ∀ i j, F j i = -F i j) :
    C4 [⋀^Fin 2]→ₗ[ℝ] V where
  toFun v := evalRows F (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;>
      simp [evalRows, Function.update_apply, add_mul, mul_add, add_smul,
        Finset.sum_add_distrib]
  map_update_smul' v i r x := by
    fin_cases i <;>
      simp [evalRows, Function.update_apply, mul_assoc, mul_left_comm,
        mul_comm, smul_smul, Finset.smul_sum]
  map_eq_zero_of_eq' v i j hij hne := by
    change evalRows F (v 0) (v 1) = 0
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0 = v 1 at hij
      rw [hij]
      exact diagonal_eval_rows_is_zero F hF (v 1)
    · change v 1 = v 0 at hij
      rw [hij]
      exact diagonal_eval_rows_is_zero F hF (v 0)
    · exact (hne rfl).elim

private def standardCoordBasis : Module.Basis (Fin 4) ℝ C4 := Pi.basisFun ℝ (Fin 4)

private theorem eval_standard_rows (F : Row) (i j : Fin 4) :
    evalRows F (standardCoordBasis i) (standardCoordBasis j) = F i j := by
  classical
  simp [evalRows, standardCoordBasis, Pi.basisFun_apply, Pi.single_apply,
    ite_mul, mul_ite, ite_smul, Finset.sum_ite_eq']

private theorem projection_is_self_dual (Q : Mat4) (F : Row) (l : Fin 6) :
    actualMetricPlusProjection Q F (ASDGeometry.complementaryPair l) =
      actualMetricPlusProjection Q F l := by
  have hI (i : Fin 6) : ASDGeometry.complementaryPair (ASDGeometry.complementaryPair i) = i := by
    fin_cases i <;> rfl
  unfold actualMetricPlusProjection
  rw [hI,add_comm]

private theorem tracePair_is_the_actual_model_matrix_product (a b : V) :
    tracePair a b = (Matrix.trace (matrixRead a * matrixRead b)).re := by
  let b0 := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  rw [tracePair_value, trace_comp_matrix b0]
  change (Matrix.trace (LinearMap.toMatrix b0 b0
      (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap *
      LinearMap.toMatrix b0 b0 (ASDAdjoint.AdjointFiber.toEnd SU2Model b).toLinearMap)).re =
    (Matrix.trace (ASDAdjoint.modelMatrix a * ASDAdjoint.modelMatrix b)).re
  rw [← matrix_eq a, ← matrix_eq b]

private theorem model_read_is_the_actual_frobenius_coefficient (a : V) (i j : Fin 2) :
    matrixRead a i j = (EuclideanSpace.basisFun (Fin 2) ℂ).repr
      (ASDAdjoint.AdjointFiber.toEnd SU2Model a (EuclideanSpace.basisFun (Fin 2) ℂ j)) i := by
  rfl

private theorem model_read_frobenius (a : V) :
    (∑ i : Fin 2, ∑ j : Fin 2, ‖matrixRead a i j‖ ^ 2) = 2 * ‖a‖ ^ 2 := by
  simp only [model_read_is_the_actual_frobenius_coefficient]
  exact frobenius_sum (EuclideanSpace.basisFun (Fin 2) ℂ) a

private theorem weighted_volume_of_any_positive_metric_frame (G Q : Mat4)
    (hG : G.PosDef) (h : actualOrderedMetricFrame G Q) :
    Real.sqrt G.det * Q.det = 1 := by
  have he : Q.det * (G.det * Q.det) = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det h.1
  have hsq : (Real.sqrt G.det * Q.det) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hG.det_pos.le]
    linarith only [show G.det * Q.det ^ 2 = Q.det * (G.det * Q.det) by ring,he]
  have hf : (Real.sqrt G.det * Q.det - 1) * (Real.sqrt G.det * Q.det + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hf with hz | hz
  · linarith
  · have ha : 0 < Real.sqrt G.det * Q.det + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) h.2.le) zero_lt_one
    exact False.elim ((ne_of_gt ha) hz)

private theorem inverse_sqrt_is_a_positive_metric_frame (G : Mat4) (hG : G.PosDef) :
    actualOrderedMetricFrame G (CFC.sqrt G)⁻¹ := by
  let s := CFC.sqrt G
  let Q := s⁻¹
  have hsq : s * s = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hu : IsUnit s := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hd : IsUnit s.det := (Matrix.isUnit_iff_isUnit_det s).1 hu
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hs' : sᵀ = s := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hQ : Qᵀ = Q := by simp [Q, Matrix.transpose_nonsing_inv, hs']
  have hr : Q * s = 1 := Matrix.nonsing_inv_mul s hd
  have hl : s * Q = 1 := Matrix.mul_nonsing_inv s hd
  have hv : Real.sqrt G.det * Q.det = 1 := (inverse_sqrt_gram G hG).2
  have hspos : 0 < Real.sqrt G.det := by
    by_contra hn
    have he : Real.sqrt G.det = 0 := le_antisymm (le_of_not_gt hn) (Real.sqrt_nonneg _)
    simp [he] at hv
  change Qᵀ * (G * Q) = 1 ∧ 0 < Q.det
  refine ⟨?_, ?_⟩
  · rw [hQ, ← hsq, Matrix.mul_assoc s s Q, hl, Matrix.mul_one, hr]
  · by_contra hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hspos.le (le_of_not_gt hn)
    rw [hv] at hbad
    exact (not_le_of_gt zero_lt_one) hbad

private theorem raw_metric_square_reads_the_same_six_coefficients (G Q : Mat4) (F : Row)
    (hQ : actualOrderedMetricFrame G Q) (hF : ∀ i j, F j i = -F i j) :
    metricTwoSquare G⁻¹ F =
      ∑ l : Fin 6, ‖originalHodgeSlots (metricFrameCurvatureRow Q F) l‖ ^ 2 := by
  have h :=
    OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy.ordered_four_rows_eq_twice_metricTwoSquare
      G Q F hQ.1
  change (∑ i : Fin 4, ∑ j : Fin 4, ‖metricFrameCurvatureRow Q F i j‖ ^ 2) =
    2 * metricTwoSquare G⁻¹ F at h
  have hs (i j : Fin 4) : metricFrameCurvatureRow Q F j i = -metricFrameCurvatureRow Q F i j := by
    unfold metricFrameCurvatureRow
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hF a b, smul_neg, mul_comm (Q b j)]
  have hd (i : Fin 4) : metricFrameCurvatureRow Q F i i = 0 := by
    change evalRows F (fun k => Q k i) (fun k => Q k i) = 0
    exact diagonal_eval_rows_is_zero F hF _
  simp only [Fin.sum_univ_four, hd, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  rw [hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 3 1,hs 2 3] at h
  simp only [norm_neg] at h
  simp only [Fin.sum_univ_six]
  let z := metricFrameCurvatureRow Q F
  change metricTwoSquare G⁻¹ F =
    ‖z 0 1‖ ^ 2 + ‖z 0 2‖ ^ 2 + ‖z 0 3‖ ^ 2 + ‖z 2 3‖ ^ 2 + ‖z 3 1‖ ^ 2 + ‖z 1 2‖ ^ 2
  linarith only [h]

private theorem actual_wedge_reads_the_ordered_native_density
    (f : C4 [⋀^Fin 2]→ₗ[ℝ] V) (v : Fin 4 → C4) (F : Row)
    (h : ∀ i j, f ![v i,v j] = F i j) :
    pairedWedge tracePair tracePair_symmetric f v =
      (8 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F := by
  change 2 * (tracePair (f ![v 0,v 1]) (f ![v 2,v 3]) -
    tracePair (f ![v 0,v 2]) (f ![v 1,v 3]) +
    tracePair (f ![v 0,v 3]) (f ![v 1,v 2])) = _
  simp only [h,tracePair_is_the_actual_model_matrix_product,orderedNativeLogWedgeDensity,
    Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem weighted_curvature_square_transforms_by_actual_det (F : Row)
    (hF : ∀ i j, F j i = -F i j) (Q : Mat4) :
    orderedNativeLogWedgeDensity (metricFrameCurvatureRow Q F) =
      Q.det * orderedNativeLogWedgeDensity F := by
  let f := rowAlternatingMap F hF
  let W := pairedWedge tracePair tracePair_symmetric f
  let v : Fin 4 → C4 := fun i k => Q k i
  let b := standardCoordBasis
  have H (i j : Fin 4) :
      f ![v i,v j] = metricFrameCurvatureRow Q F i j := by rfl
  have Hb (i j : Fin 4) : f ![b i,b j] = F i j := eval_standard_rows F i j
  have hD : b.toMatrix v = Q := by ext i j; rfl
  have hW : W v = W b * Q.det := by
    have q := congrArg (fun y : C4 [⋀^Fin 4]→ₗ[ℝ] ℝ => y v) (W.eq_smul_basis_det b)
    simpa only [AlternatingMap.smul_apply,smul_eq_mul,b.det_apply,hD] using q
  change pairedWedge tracePair tracePair_symmetric f v =
    pairedWedge tracePair tracePair_symmetric f b * Q.det at hW
  rw [actual_wedge_reads_the_ordered_native_density f v _ H,
    actual_wedge_reads_the_ordered_native_density f b _ Hb] at hW
  apply mul_left_cancel₀ (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0)
  calc
    _ = ((8 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F) * Q.det := hW
    _ = _ := by ring

private theorem ordered_matrix_read_is_negative_adjoint (a : V) (i j : Fin 2) :
    matrixRead a j i = -starRingEnd ℂ (matrixRead a i j) := by
  simp only [model_read_is_the_actual_frobenius_coefficient]
  exact adjoint_coefficient_swap (EuclideanSpace.basisFun (Fin 2) ℂ) a i j

private theorem ordinary_six_slots_have_the_real_hodge_split (Q : Mat4) (F : Row)
    (hF : ∀ i j, F j i = -F i j) :
    (∑ l : Fin 6, ‖originalHodgeSlots (metricFrameCurvatureRow Q F) l‖ ^ 2) =
      (4 * Real.pi ^ 2) * orderedNativeLogWedgeDensity (metricFrameCurvatureRow Q F) +
      2 * ∑ l : Fin 6, ‖actualMetricPlusProjection Q F l‖ ^ 2 := by
  let X := originalHodgeSlots (metricFrameCurvatureRow Q F)
  let Z := actualMetricPlusProjection Q F
  let M : Fin 6 → Fin 2 → Fin 2 → ℂ := fun l => matrixRead (X l)
  let H : Fin 6 → Fin 2 → Fin 2 → ℂ := fun l => matrixRead (Z l)
  have hp (l : Fin 6) (i j : Fin 2) : H l i j =
      (1 / 2 : ℝ) • (M l i j + M (ASDGeometry.complementaryPair l) i j) := by
    let o := EuclideanSpace.basisFun (Fin 2) ℂ
    let f := ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
    let cR := o.repr.toLinearEquiv.restrictScalars ℝ
    let coeffMap : V →ₗ[ℝ] ℂ :=
      { toFun := fun a => cR (f a (o j)) i
        map_add' := by
          intro a b
          simp only [map_add,_root_.add_apply,WithLp.ofLp_add,Pi.add_apply]
        map_smul' := by
          intro c a
          simp only [map_smul,_root_.smul_apply,WithLp.ofLp_smul,Pi.smul_apply,RingHom.id_apply] }
    change coeffMap ((1/2 : ℝ) • (X l + X (ASDGeometry.complementaryPair l))) =
      (1/2 : ℝ) • (coeffMap (X l) + coeffMap (X (ASDGeometry.complementaryPair l)))
    rw [map_smul,map_add]
  have ht := exact_pair_trace_split M H hp
    (fun l i j => ordered_matrix_read_is_negative_adjoint (X l) i j)
  have hm (k : Fin 6 → V) :
      (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖matrixRead (k l) i j‖ ^ 2) =
        2 * ∑ l : Fin 6, ‖k l‖ ^ 2 := by
    simp only [model_read_frobenius, Finset.mul_sum]
  have hf : (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
      (M l i j * M (ASDGeometry.complementaryPair l) j i).re) =
      (8 * Real.pi ^ 2) * orderedNativeLogWedgeDensity (metricFrameCurvatureRow Q F) := by
    let f := rowAlternatingMap F hF
    let v : Fin 4 → C4 := fun i k => Q k i
    have H0 (i j : Fin 4) :
        f ![v i,v j] = metricFrameCurvatureRow Q F i j := by rfl
    have hx (l : Fin 6) :
        f ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] = X l :=
      H0 _ _
    rw [← actual_wedge_reads_the_ordered_native_density f v _ H0,
      pairedWedge_eq_sum tracePair tracePair_symmetric f v]
    apply Finset.sum_congr rfl
    intro l _
    rw [hx l,hx (ASDGeometry.complementaryPair l),tracePair_is_the_actual_model_matrix_product]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, M]
  change _ = (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖matrixRead (X l) i j‖ ^ 2) -
      2 * (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖matrixRead (Z l) i j‖ ^ 2) at ht
  rw [hf,hm X,hm Z] at ht
  linarith only [ht]


private theorem weighted_split_on_any_positive_frame (G Q : Mat4) (F : Row)
    (hG : G.PosDef) (hQ : actualOrderedMetricFrame G Q) (hF : ∀ i j, F j i = -F i j) :
    Real.sqrt G.det * (Real.sqrt (metricTwoSquare G⁻¹ F)) ^ 2 =
      (4 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F +
      2 * actualMetricFrameWeightedPlusDensity G Q F := by
  have hm := raw_metric_square_reads_the_same_six_coefficients G Q F hQ hF
  have hn : 0 ≤ metricTwoSquare G⁻¹ F := by rw [hm]; positivity
  rw [Real.sq_sqrt hn, hm, ordinary_six_slots_have_the_real_hodge_split Q F hF,
    weighted_curvature_square_transforms_by_actual_det F hF]
  unfold actualMetricFrameWeightedPlusDensity
  have hv := weighted_volume_of_any_positive_metric_frame G Q hG hQ
  calc
    _ = (Real.sqrt G.det * Q.det) * ((4 * Real.pi ^ 2) *
          orderedNativeLogWedgeDensity F) +
        2 * (Real.sqrt G.det * ∑ l : Fin 6, ‖actualMetricPlusProjection Q F l‖ ^ 2) := by ring
    _ = _ := by rw [hv,one_mul]

/-- The physical densities of one original order-bearing native weak curvature, before
any annular integrability or ASD restriction is used. The sign is the actual ordered
chart sign, not a separate reorientation of one read. Every positive metric frame has
the same weighted plus density defined by the explicit self-dual projection. -/
def ExpectedOriginalNativeLogShellMetricPointwiseSplit : Prop :=
  ∀ (g : MetricField) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (x : E4), (g x).PosDef →
    let F := curvatureRow (fun i => A i x) (fun i j => J i j x)
    actualOrderedMetricFrame (g x) (CFC.sqrt (g x))⁻¹ ∧
      0 ≤ physicalMetricPlusDensity g A J x ∧
      nativeObservedEnergyDensity g A J x =
        (4 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F + 2 * physicalMetricPlusDensity g A J x ∧
      (∀ Q : Mat4, actualOrderedMetricFrame (g x) Q →
        actualMetricFrameWeightedPlusDensity (g x) Q F = physicalMetricPlusDensity g A J x ∧
        ∀ l : Fin 6, actualMetricPlusProjection Q F (ASDGeometry.complementaryPair l) =
          actualMetricPlusProjection Q F l) ∧
      (physicalMetricPlusDensity g A J x = 0 ↔
        ∀ l : Fin 6, actualMetricPlusProjection (CFC.sqrt (g x))⁻¹ F l = 0)

theorem the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split :
    ExpectedOriginalNativeLogShellMetricPointwiseSplit := by
  intro g A J x hG
  let F := curvatureRow (fun i => A i x) (fun i j => J i j x)
  let C := (CFC.sqrt (g x))⁻¹
  have hF (i j : Fin 4) : F j i = -F i j := physical_curvature_is_antisymmetric _ _ i j
  have hC : actualOrderedMetricFrame (g x) C := inverse_sqrt_is_a_positive_metric_frame (g x) hG
  have hc : nativeObservedEnergyDensity g A J x =
      (4 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F + 2 * physicalMetricPlusDensity g A J x :=
    weighted_split_on_any_positive_frame (g x) C F hG hC hF
  have hvol : 0 < Real.sqrt (g x).det := Real.sqrt_pos.2 hG.det_pos
  refine ⟨hC, ?_, hc, ?_, ?_⟩
  · unfold physicalMetricPlusDensity actualMetricFrameWeightedPlusDensity
    positivity
  · intro Q hQ
    refine ⟨?_, fun l => projection_is_self_dual Q F l⟩
    have q := weighted_split_on_any_positive_frame (g x) Q F hG hQ hF
    change nativeObservedEnergyDensity g A J x =
      (4 * Real.pi ^ 2) * orderedNativeLogWedgeDensity F +
        2 * actualMetricFrameWeightedPlusDensity (g x) Q F at q
    linarith only [q,hc]
  · change Real.sqrt (g x).det * (∑ l : Fin 6, ‖actualMetricPlusProjection C F l‖ ^ 2) = 0 ↔ _
    rw [mul_eq_zero]
    constructor
    · intro h l
      have hs : (∑ j : Fin 6, ‖actualMetricPlusProjection C F j‖ ^ 2) = 0 :=
        h.resolve_left (ne_of_gt hvol)
      have hn : ‖actualMetricPlusProjection C F l‖ ^ 2 ≤ 0 :=
        hs ▸ Finset.single_le_sum (fun (j : Fin 6) _ => sq_nonneg ‖actualMetricPlusProjection C F j‖)
          (Finset.mem_univ l)
      have hz : ‖actualMetricPlusProjection C F l‖ = 0 := by nlinarith [norm_nonneg (actualMetricPlusProjection C F l)]
      exact norm_eq_zero.mp hz
    · intro h
      right
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [h j, norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]

end KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit

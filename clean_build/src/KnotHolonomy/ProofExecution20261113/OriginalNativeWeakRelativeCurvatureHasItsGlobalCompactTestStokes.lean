import KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
import KnotHolonomy.ProofExecution20261113.LocalMetricFrame
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeWeakRelativeCurvatureHasItsGlobalCompactTestStokes
universe u
local notation "E4" => Model 4
local notation "I4" => 𝓘(ℝ, E4)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "R4" => 𝓡 4
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private metricOrientationSign_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private actual_full_vector_signed_kappa_has_L1_limit from
  KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open private smooth_kappa_agrees from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private inverse_sqrt_gram evaluated_top_form_basis_det from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private actual_two_slot_linear_bilinear actual_two_slot_linear_bilinear_apply
  actualRelativePolynomialForm actualRelativePairPolynomial alternate_two_end_values
  genuine_alternating_relative_polynomial_reads_all_actual_vectors
  nativeIntrinsicFiberMatrixLinear nativeIntrinsicFiberMatrixLinear_apply
  intrinsic_relative_trace_does_not_depend_on_rank_two_basis readIntrinsicRelativePolynomial
  putIntrinsicFiberIntoOrderedMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open private original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs from
  KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open private integralAbsFixedFiniteNativeWeights normalized_lateral_on_same_native_metric_rows
  native_unit_metric_frame_has_own_sq_norm_one from
  KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open private nativeModelFiberBasis from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private actualFrame from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

section SamePhysicalCarrier
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private def actualWeakPairFiberMatrixRows
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (q : P) :
    (E4 →L[ℝ] Mat2) × (E4 [⋀^Fin 2]→L[ℝ] Mat2) × (E4 [⋀^Fin 2]→L[ℝ] Mat2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  let U := actualFrame E q q
  let o := (nativeModelFiberBasis.map U.symm).toBasis
  let mat := nativeIntrinsicFiberMatrixLinear o
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) (ASDAdjoint.Fiber E q) := a q
  let B : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) (ASDAdjoint.Fiber E q) := b q
  exact ⟨mat.comp (continuousMultilinearCurryFin1 ℝ E4 (ASDAdjoint.Fiber E q) (A-B)),
    mat.compContinuousAlternatingMap (Fa q), mat.compContinuousAlternatingMap (Fb q)⟩

private theorem twoSlotMatrixReadIsSkew (F : E4 [⋀^Fin 2]→L[ℝ] Mat2) (v w : E4) :
    actual_two_slot_linear_bilinear F v w = -actual_two_slot_linear_bilinear F w v := by
  let J : E4 →L[ℝ] E4 →L[ℝ] Mat2 := actual_two_slot_linear_bilinear F
  change J v w = -J w v
  change actual_two_slot_linear_bilinear F v w = -actual_two_slot_linear_bilinear F w v
  rw [actual_two_slot_linear_bilinear_apply,actual_two_slot_linear_bilinear_apply]
  exact alternate_two_end_values F v w

/-- The original weak relative polynomial as an actual alternating three-form in the
native tangent. No frame choice remains in its pointwise tensor evaluation. -/
def originalWeakNativeRelativeThreeForm
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (q : P) :
    TangentSpace R4 q [⋀^Fin 3]→L[ℝ] ℝ := by
  let e : Fin 4 → E4 := fun i => EuclideanSpace.single i 1
  let rows := actualWeakPairFiberMatrixRows S a b Fa Fb q
  let J := actual_two_slot_linear_bilinear rows.2.1
  let L := actual_two_slot_linear_bilinear rows.2.2
  let W := actualRelativePolynomialForm (fun i => rows.1 (e i))
    (fun i j => J (e i) (e j)) (fun i j => L (e i) (e j))
    (fun i j => twoSlotMatrixReadIsSkew rows.2.1 (e i) (e j))
    (fun i j => twoSlotMatrixReadIsSkew rows.2.2 (e i) (e j))
  exact nativeRelativeRealNormalization.compContinuousAlternatingMap W

/-- Actual exterior product on the original tangent, read in the original
oriented physical volume, not in an unidentified chart Lebesgue measure. -/
def originalWeakNativeTestLateralDensity
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (φ : P → ℝ) (q : P) : ℝ :=
  (ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := E4) (F := ℝ) (n := 3)
    ((mvfderiv R4 φ q).smulRight (originalWeakNativeRelativeThreeForm S a b Fa Fb q)))
    (ASDGeometry.tangentFrame G q) / ASDGeometry.volumeCoefficient G S.metricData.metric q

def originalWeakNativeSignedCurvatureDifference
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (q : P) : ℝ :=
  ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa q -
  ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb q

theorem the_weak_relative_three_form_reads_the_same_actual_native_polynomial
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (q : P)
    (v : Fin 3 → TangentSpace R4 q) :
    originalWeakNativeRelativeThreeForm S a b Fa Fb q v =
      originalWeakNativeRankTransgression S a b Fa Fb q v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let E := S.bundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := ASDAdjoint.fiberFiniteDimensional E
  letI := ASDAdjoint.fiberCompleteSpace E
  let o := (nativeModelFiberBasis.map (actualFrame E q q).symm).toBasis
  let rows := actualWeakPairFiberMatrixRows S a b Fa Fb q
  let J := actual_two_slot_linear_bilinear rows.2.1
  let L := actual_two_slot_linear_bilinear rows.2.2
  let e : Fin 4 → E4 := fun i => EuclideanSpace.single i 1
  have hP (w : E4) : rows.1 w = putIntrinsicFiberIntoOrderedMatrix o
      (a q (fun _ => w) - b q (fun _ => w)) := by
    change nativeIntrinsicFiberMatrixLinear o
      ((continuousMultilinearCurryFin1 ℝ E4 (ASDAdjoint.Fiber E q)) (a q - b q) w) = _
    rw [continuousMultilinearCurryFin1_apply]
    have he : Fin.snoc (0 : Fin 0 → E4) w = (fun _ : Fin 1 => w) := by
      funext j
      fin_cases j
      simp
    rw [he]
    rfl
  have hJ (u w : E4) : J u w = putIntrinsicFiberIntoOrderedMatrix o (Fa q ![u,w]) := by
    dsimp only [J]
    rw [actual_two_slot_linear_bilinear_apply]
    rfl
  have hL (u w : E4) : L u w = putIntrinsicFiberIntoOrderedMatrix o (Fb q ![u,w]) := by
    dsimp only [L]
    rw [actual_two_slot_linear_bilinear_apply]
    rfl
  change nativeRelativeRealNormalization
    (actualRelativePolynomialForm (fun i => rows.1 (e i))
      (fun i j => J (e i) (e j)) (fun i j => L (e i) (e j)) _ _ v) = _
  rw [genuine_alternating_relative_polynomial_reads_all_actual_vectors]
  simp_rw [hP,hJ,hL]
  let V (i : Fin 4) : E4 := v (if i=0 then 0 else if i=1 then 1 else 2)
  let δ (i : Fin 4) := a q (fun _ => V i) - b q (fun _ => V i)
  let Jv (i j : Fin 4) := Fa q ![V i,V j]
  let Lv (i j : Fin 4) := Fb q ![V i,V j]
  change nativeRelativeRealNormalization (actualRelativePairPolynomial
    (putIntrinsicFiberIntoOrderedMatrix o ∘ δ)
    (fun i j => putIntrinsicFiberIntoOrderedMatrix o (Jv i j))
    (fun i j => putIntrinsicFiberIntoOrderedMatrix o (Lv i j)) 0 1 2) = _
  rw [intrinsic_relative_trace_does_not_depend_on_rank_two_basis o δ Jv Lv 0 1 2]
  rw [original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs]
  unfold originalWeakNativeRankTransgression
  have hs (w : E4) : (fun _ : Fin 1 => w) = ![w] := by
    funext i
    fin_cases i <;> rfl
  norm_num [δ,Jv,Lv,V,hs,E] <;> rfl

private theorem weak_test_top_form_read_on_original_orthonormal_frame
    (q : P) (D : TangentSpace R4 q [⋀^Fin 4]→L[ℝ] ℝ) :
    D (ASDGeometry.tangentFrame G q) / ASDGeometry.volumeCoefficient G S.metricData.metric q =
      metricOrientationSign G q * D (CovariantSobolev.metricFrame S.metricData.metric q) := by
  let g := S.metricData.metric
  let w := ASDGeometry.tangentFrame G q
  let U := CovariantSobolev.metricFrame g q
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (ASDGeometry.tangentCoordinates G q).symm.toLinearEquiv
  let Bm := CovariantSobolev.metricGram g q
  let Q := (CFC.sqrt Bm)⁻¹
  let σ := metricOrientationSign G q
  let V := ASDGeometry.volumeCoefficient G g q
  have hB (j : Fin 4) : b j = w j := rfl
  have hU (j : Fin 4) : U j = ∑ i : Fin 4, Q i j • b i := by
    simp only [hB,U,CovariantSobolev.metricFrame,Q,Bm,w]
    rfl
  have hmat : b.toMatrix U = Q := by
    ext i j
    rw [Basis.toMatrix_apply,hU]
    simp [map_sum, map_smul, Finsupp.single_apply]
  have hdet : b.det U = Q.det := by
    rw [Basis.det_apply,hmat]
  have hQ : Real.sqrt Bm.det * Q.det = 1 :=
    (inverse_sqrt_gram Bm (CFCMetricReadout.metricGram_posDef g q)).2
  have hV : V * b.det U = σ := by
    rw [hdet]
    change (σ * Real.sqrt Bm.det) * Q.det = σ
    rw [mul_assoc,hQ,mul_one]
  have hσ : σ * σ = 1 := by
    unfold σ metricOrientationSign
    split <;> norm_num
  have hV₀ : V ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hV
    rw [← hV,zero_mul] at hσ
    exact zero_ne_one hσ
  have hEval : D U = D w * b.det U := by
    rw [evaluated_top_form_basis_det b D U, show (b : Fin 4 → TangentSpace R4 q) = w from funext hB]
  apply (div_eq_iff hV₀).2
  change D w = (σ * D U) * V
  rw [hEval]
  calc
    D w = D w * (σ*σ) := by rw [hσ,mul_one]
    _ = D w * (σ*(V * b.det U)) := by rw [hV]
    _ = (σ * (D w * b.det U)) * V := by ring

theorem original_weak_test_lateral_reads_its_same_native_metric_slots
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (φ : P → ℝ) (q : P) :
    originalWeakNativeTestLateralDensity S a b Fa Fb φ q =
      metricOrientationSign G q * ∑ i : Fin 4,
        ((-1 : ℝ)^i.val * mvfderiv R4 φ q (CovariantSobolev.metricFrame S.metricData.metric q i)) *
        originalWeakNativeMetricTripleRead S a b Fa Fb (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) q := by
  let U : Fin 4 → E4 := CovariantSobolev.metricFrame S.metricData.metric q
  let T : E4 [⋀^Fin 3]→L[ℝ] ℝ := originalWeakNativeRelativeThreeForm S a b Fa Fb q
  let Df : E4 →L[ℝ] ℝ := mvfderiv R4 φ q
  let D := ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := E4) (F := ℝ) (n := 3)
    (Df.smulRight T)
  change D (ASDGeometry.tangentFrame G q) / ASDGeometry.volumeCoefficient G S.metricData.metric q = _
  refine (weak_test_top_form_read_on_original_orthonormal_frame S q D).trans ?_
  change metricOrientationSign G q * D U = _
  have hD := ContinuousAlternatingMap.alternatizeUncurryFin_apply (𝕜 := ℝ) (E := E4)
    (F := ℝ) (n := 3) (Df.smulRight T) U
  change D U = _ at hD
  rw [hD]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht : i.removeNth U = ![U (i.succAbove 0),U (i.succAbove 1),U (i.succAbove 2)] := by
    funext j
    fin_cases j <;> rfl
  rw [ht,ContinuousLinearMap.smulRight_apply]
  change ((-1 : ℤ)^i.val) • (Df (U i) * T ![U (i.succAbove 0),U (i.succAbove 1),U (i.succAbove 2)]) = _
  rw [show T _ = originalWeakNativeMetricTripleRead S a b Fa Fb
    (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) q from
      the_weak_relative_three_form_reads_the_same_actual_native_polynomial S a b Fa Fb q _]
  rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc] <;> rfl

theorem original_weak_test_density_is_the_same_anchored_tube_integrand
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle) (φ : P → ℝ) (q : P) :
    φ q * originalWeakNativeSignedCurvatureDifference S Fa Fb q +
      originalWeakNativeTestLateralDensity S a b Fa Fb φ q =
        originalWeakSameNativeTubeDensity S a b Fa Fb φ q := by
  rw [original_weak_test_lateral_reads_its_same_native_metric_slots]
  rfl

private theorem native_metric_test_derivative_locally_bounded
    (φ : P → ℝ) (hφ : ContMDiff R4 IR ∞ φ) (c : P) :
    ∃ U : Set P, IsOpen U ∧ c ∈ U ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ U, ∀ i : Fin 4,
        |mvfderiv R4 φ q (CovariantSobolev.metricFrame S.metricData.metric q i)| ≤ M := by
  let g := S.metricData.metric
  let E := LocalMetricFrame.frameField g c
  let C := (extChartAt R4 c).source
  let dφ := mvfderiv R4 φ
  let B : P → ℝ := fun q => ∑ j : Fin 4, |dφ q (E j q)|
  have hC : IsOpen C := isOpen_extChartAt_source c
  have hc : c ∈ C := mem_extChartAt_source c
  have hBc : ContinuousOn B C := by
    apply continuousOn_finsetSum
    intro j _
    exact (LocalTangentCalculus.local_mvfderiv_apply_contMDiffOn C hC φ hφ.contMDiffOn
      (E j) (LocalMetricFrame.frameField_contMDiffOn g c j)).continuousOn.abs
  let U := C ∩ B ⁻¹' Iio (B c + 1)
  have hU : IsOpen U := hBc.isOpen_inter_preimage hC isOpen_Iio
  have hcU : c ∈ U := by
    refine ⟨hc,?_⟩
    change B c < B c + 1
    exact lt_add_of_pos_right _ zero_lt_one
  refine ⟨U,hU,hcU,B c+1,add_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _)) zero_le_one,?_⟩
  intro q hq i
  have hqC : q ∈ C := hq.1
  let v := CovariantSobolev.metricFrame g q i
  have hcoeff (j : Fin 4) : |g.tensor q v (E j q)| ≤ 1 := by
    let x := (PhysicalTangentMetric.PhysicalTangent.toNative g q).symm v
    let y := (PhysicalTangentMetric.PhysicalTangent.toNative g q).symm (E j q)
    have hxn : ‖x‖ ^ 2 = 1 := by
      rw [PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
      exact native_unit_metric_frame_has_own_sq_norm_one S q i
    have hyn : ‖y‖ ^ 2 = 1 := by
      rw [PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
      exact (LocalMetricFrame.frameField_pair g c q hqC j j).trans (if_pos rfl)
    have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    have hy : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
    have h := abs_real_inner_le_norm x y
    change |g.tensor q v (E j q)| ≤ ‖x‖ * ‖y‖ at h
    simpa only [hx,hy,one_mul] using h
  change |dφ q v| ≤ B c+1
  have he := congrArg (dφ q) (LocalMetricFrame.frameField_expansion g c q hqC v)
  calc
    |dφ q v| = |∑ j : Fin 4, g.tensor q v (E j q) * dφ q (E j q)| := by
      congr 1
      simpa only [map_sum,map_smul,smul_eq_mul] using he
    _ ≤ ∑ j : Fin 4, |g.tensor q v (E j q) * dφ q (E j q)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j : Fin 4 => g.tensor q v (E j q) * dφ q (E j q)))
    _ ≤ B q := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hcoeff j) (abs_nonneg (dφ q (E j q)))
    _ ≤ B c+1 := (show B q < B c+1 from hq.2).le

private theorem native_test_germ_zero_off_support (φ : P → ℝ) {q : P}
    (hq : q ∉ tsupport φ) : φ q = 0 ∧ mvfderiv R4 φ q = 0 := by
  have hh : φ =ᶠ[𝓝 q] (fun _ : P => (0 : ℝ)) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with z hz
    exact notMem_support.mp (fun hz' => hz (subset_closure hz'))
  refine ⟨hh.self_of_nhds,?_⟩
  change mfderiv R4 IR φ q = _
  rw [hh.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_zero]

theorem every_original_smooth_compact_test_has_true_metric_bounds
    (φ : P → ℝ) (hφ : ContMDiff R4 IR ∞ φ) (hK : HasCompactSupport φ) :
    ∃ Mφ Md : ℝ, 0 ≤ Mφ ∧ 0 ≤ Md ∧
      (∀ q, |φ q| ≤ Mφ) ∧ ∀ (q : P) (i : Fin 4),
        |mvfderiv R4 φ q (CovariantSobolev.metricFrame S.metricData.metric q i)| ≤ Md := by
  classical
  let K₀ := tsupport φ
  have hK₀ : IsCompact K₀ := hK
  have hL (p : P) := native_metric_test_derivative_locally_bounded S φ hφ p
  choose U hU hpU M hM hB using hL
  have hcover : K₀ ⊆ ⋃ p : P, U p := fun p _ => mem_iUnion.mpr ⟨p,hpU p⟩
  obtain ⟨F,hF⟩ := hK₀.elim_finite_subcover U hU hcover
  obtain ⟨B,hBφ⟩ := hK₀.bddAbove_image (hφ.continuous.abs.continuousOn)
  refine ⟨max B 0, ∑ p ∈ F, M p, le_max_right _ _, Finset.sum_nonneg (fun p _ => hM p),?_,?_⟩
  · intro q
    by_cases hq : q ∈ K₀
    · exact (hBφ ⟨q,hq,rfl⟩).trans (le_max_left _ _)
    · rw [(native_test_germ_zero_off_support S φ hq).1,abs_zero]
      exact le_max_right _ _
  · intro q i
    by_cases hq : q ∈ K₀
    · obtain ⟨p,hp⟩ := mem_iUnion.mp (hF hq)
      obtain ⟨hpF,hpUq⟩ := mem_iUnion.mp hp
      exact (hB p q hpUq i).trans (Finset.single_le_sum (fun p _ => hM p) hpF)
    · rw [(native_test_germ_zero_off_support S φ hq).2,ContinuousLinearMap.zero_apply,abs_zero]
      exact Finset.sum_nonneg (fun p _ => hM p)

private theorem native_integral_converges_of_integral_abs_sub_tendsto_zero
    {J : ℕ → P → ℝ} {L : P → ℝ} (hJ : ∀ n, Integrable (J n) S.measure)
    (hL : Integrable L S.measure)
    (h : Tendsto (fun n => ∫ q, |J n q - L q| ∂S.measure) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, J n q ∂S.measure) atTop (𝓝 (∫ q, L q ∂S.measure)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) 
  intro n
  change ‖(∫ q, J n q ∂S.measure) - (∫ q, L q ∂S.measure)‖ ≤ ∫ q, |J n q - L q| ∂S.measure
  rw [← integral_sub (hJ n) hL]
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using
    (norm_integral_le_integral_norm (μ := S.measure) (J n - L))

private theorem native_weak_compact_test_is_same_stage_limit
    (hν : 0 < ν) (hS : S.GeometryConditions) (hσ : Measurable (metricOrientationSign G))
    (a b : ASDAdjoint.CovariantTensor S.bundle 1) (Fa Fb : ASDClosedGraph.TwoForm S.bundle)
    (A B : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (F H : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hF : ∀ n, ASDClosedGraph.CurvatureRepresents S.bundle (A n).val.val (F n))
    (hH : ∀ n, ASDClosedGraph.CurvatureRepresents S.bundle (B n).val.val (H n))
    (iFn : ∀ n, MemLp (readOriginalFullCurvature S (F n)) 2 S.measure)
    (iHn : ∀ n, MemLp (readOriginalFullCurvature S (H n)) 2 S.measure)
    (iFa : MemLp (readOriginalFullCurvature S Fa) 2 S.measure)
    (iFb : MemLp (readOriginalFullCurvature S Fb) 2 S.measure)
    (lF : Tendsto (fun n => eLpNorm (readOriginalFullCurvature S (F n) -
      readOriginalFullCurvature S Fa) 2 S.measure) atTop (𝓝 0))
    (lH : Tendsto (fun n => eLpNorm (readOriginalFullCurvature S (H n) -
      readOriginalFullCurvature S Fb) 2 S.measure) atTop (𝓝 0))
    (hα : ∀ i j k : Fin 4,
      let Tn := fun n => originalSmoothNativeMetricTripleRead S (A n) (B n) i j k
      let T := originalWeakNativeMetricTripleRead S a b Fa Fb i j k
      (∀ n, Integrable (Tn n) S.measure) ∧ Integrable T S.measure ∧
      Tendsto (fun n => eLpNorm (Tn n - T) 1 S.measure) atTop (𝓝 0))
    (φ : P → ℝ) (hφ : ContMDiff R4 IR ∞ φ) (hK : HasCompactSupport φ) :
    let Iₙ := fun n q => φ q * nativeSignedCurvatureDifference S (A n) (B n) q
    let Lₙ := fun n => nativeRelativeDerivativeDensity S (A n) (B n) φ
    let I := fun q => φ q * originalWeakNativeSignedCurvatureDifference S Fa Fb q
    let L := originalWeakNativeTestLateralDensity S a b Fa Fb φ
    Integrable I S.measure ∧ Integrable L S.measure ∧
    Tendsto (fun n => ∫ q, |Iₙ n q - I q| ∂S.measure) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, |Lₙ n q - L q| ∂S.measure) atTop (𝓝 0) ∧
    (∫ q, I q ∂S.measure) = -(∫ q, L q ∂S.measure) := by
  classical
  let Iₙ := fun n q => φ q * nativeSignedCurvatureDifference S (A n) (B n) q
  let Lₙ := fun n => nativeRelativeDerivativeDensity S (A n) (B n) φ
  let I := fun q => φ q * originalWeakNativeSignedCurvatureDifference S Fa Fb q
  let L := originalWeakNativeTestLateralDensity S a b Fa Fb φ
  let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
  obtain ⟨Mφ,Md,hMφ,hMd,hBφ,hBd⟩ := every_original_smooth_compact_test_has_true_metric_bounds S φ hφ hK
  have hSm (n : ℕ) : Integrable (Iₙ n) S.measure ∧ Integrable (Lₙ n) S.measure ∧
      (∫ q, Iₙ n q ∂S.measure) = -(∫ q, Lₙ n q ∂S.measure) :=
    (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
      S hS (A n) (B n) (F n) (H n) (hF n) (hH n)).1 φ hφ hK
  obtain ⟨hIF,hIa,hLF⟩ := actual_full_vector_signed_kappa_has_L1_limit
    S hν hS F Fa hσ iFn iFa lF
  obtain ⟨hIH,hIb,hLH⟩ := actual_full_vector_signed_kappa_has_L1_limit
    S hν hS H Fb hσ iHn iFb lH
  let wI (i : Bool) (q : P) : ℝ := if i then -φ q else φ q
  let NI (n : ℕ) (i : Bool) : P → ℝ := if i then κ (H n) else κ (F n)
  let LI (i : Bool) : P → ℝ := if i then κ Fb else κ Fa
  have hi₁ (n : ℕ) (q : P) : Iₙ n q = ∑ i, wI i q * NI n i q := by
    rw [Fintype.sum_bool]
    dsimp [Iₙ,wI,NI,κ,nativeSignedCurvatureDifference]
    rw [←smooth_kappa_agrees S.bundle S.metricData.metric (A n) (F n) (hF n) q,
      ←smooth_kappa_agrees S.bundle S.metricData.metric (B n) (H n) (hH n) q]
    ring
  have hi₀ (q : P) : I q = ∑ i, wI i q * LI i q := by
    rw [Fintype.sum_bool]
    dsimp [I,wI,LI,κ,originalWeakNativeSignedCurvatureDifference]
    ring
  have hwi : ∀ᵐ q ∂S.measure, ∀ i, |wI i q| ≤ Mφ :=
    Eventually.of_forall (fun q i => by cases i <;> simpa [wI] using hBφ q)
  have hNi (n : ℕ) (i : Bool) : Integrable (NI n i) S.measure := by
    cases i
    · exact hIF n
    · exact hIH n
  have hLi (i : Bool) : Integrable (LI i) S.measure := by
    cases i
    · exact hIa
    · exact hIb
  have hCi (i : Bool) : Tendsto (fun n => eLpNorm (NI n i - LI i) 1 S.measure) atTop (𝓝 0) := by
    cases i
    · exact hLF
    · exact hLH
  obtain ⟨_,hI',hIC'⟩ := integralAbsFixedFiniteNativeWeights Mφ hMφ wI hwi NI LI
    hNi hLi hCi (fun n => (hSm n).1.aestronglyMeasurable.congr (Eventually.of_forall (hi₁ n)))
  have hI : Integrable I S.measure := hI'.congr (Eventually.of_forall (fun q => (hi₀ q).symm))
  have hIC : Tendsto (fun n => ∫ q, |Iₙ n q - I q| ∂S.measure) atTop (𝓝 0) :=
    hIC'.congr (fun n => integral_congr_ae (Eventually.of_forall (fun q => by
      change |(∑ i, wI i q * NI n i q) - ∑ i, wI i q * LI i q| = |Iₙ n q - I q|
      rw [hi₁,hi₀])))
  let wL (i : Fin 4) (q : P) : ℝ := metricOrientationSign G q *
    ((-1 : ℝ)^i.val * mvfderiv R4 φ q (CovariantSobolev.metricFrame S.metricData.metric q i))
  let NL (n : ℕ) (i : Fin 4) : P → ℝ := originalSmoothNativeMetricTripleRead S (A n) (B n)
    (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)
  let LL (i : Fin 4) : P → ℝ := originalWeakNativeMetricTripleRead S a b Fa Fb
    (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)
  have hl₁ (n : ℕ) (q : P) : Lₙ n q = ∑ i, wL i q * NL n i q := by
    change nativeRelativeDerivativeDensity S (A n) (B n) φ q = _
    rw [normalized_lateral_on_same_native_metric_rows,Finset.mul_sum]
    simp only [wL,NL,mul_assoc]
  have hl₀ (q : P) : L q = ∑ i, wL i q * LL i q := by
    change originalWeakNativeTestLateralDensity S a b Fa Fb φ q = _
    rw [original_weak_test_lateral_reads_its_same_native_metric_slots,Finset.mul_sum]
    simp only [wL,LL,mul_assoc]
  have hwl : ∀ᵐ q ∂S.measure, ∀ i, |wL i q| ≤ Md := by
    apply Eventually.of_forall
    intro q i
    have hs : |metricOrientationSign G q| = 1 := by
      unfold metricOrientationSign
      split <;> norm_num
    rw [show wL i q = _ from rfl,abs_mul,hs,one_mul,abs_mul,abs_pow]
    norm_num only [abs_neg,abs_one,one_pow,one_mul]
    exact hBd q i
  obtain ⟨_,hL',hLC'⟩ := integralAbsFixedFiniteNativeWeights Md hMd wL hwl NL LL
    (fun n i => (hα (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)).1 n)
    (fun i => (hα (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)).2.1)
    (fun i => (hα (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)).2.2)
    (fun n => (hSm n).2.1.aestronglyMeasurable.congr (Eventually.of_forall (hl₁ n)))
  have hL : Integrable L S.measure := hL'.congr (Eventually.of_forall (fun q => (hl₀ q).symm))
  have hLC : Tendsto (fun n => ∫ q, |Lₙ n q - L q| ∂S.measure) atTop (𝓝 0) :=
    hLC'.congr (fun n => integral_congr_ae (Eventually.of_forall (fun q => by
      change |(∑ i, wL i q * NL n i q) - ∑ i, wL i q * LL i q| = |Lₙ n q - L q|
      rw [hl₁,hl₀])))
  have hleft := native_integral_converges_of_integral_abs_sub_tendsto_zero S (fun n => (hSm n).1) hI hIC
  have hright := (native_integral_converges_of_integral_abs_sub_tendsto_zero S
    (fun n => (hSm n).2.1) hL hLC).neg
  exact ⟨hI,hL,hIC,hLC,tendsto_nhds_unique hleft (hright.congr (fun n => (hSm n).2.2.symm))⟩

end SamePhysicalCarrier

/-- Distributional relative Stokes on the whole original regular complement.
The smooth approximants are fixed once for the original pair before the test is
chosen. Compact support is in the regular complement; the theorem claims no
new evaluation at the singular axis, switched bundle, or arbitrary marked cut. -/
def ExpectedWholeB2841OriginalNativeWeakCompactTestStokes : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Z := Model 4
    (∀ a : P,
      @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    (∀ (q : P) (v : Fin 3 → Tan q), originalWeakNativeRelativeThreeForm S a b Fa Fb q v =
      originalWeakNativeRankTransgression S a b Fa Fb q v) ∧
    ∃ (an bn : ℕ → ActualCore S)
      (A B : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
      (F H : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto (fun n => actualCoreOf S (an n)) atTop (𝓝 x) ∧
      Tendsto (fun n => actualCoreOf S (bn n)) atTop (𝓝 y) ∧
      (∀ n, sameNativeSmoothPrototype S (an n) (A n) (F n) ∧
        sameNativeSmoothPrototype S (bn n) (B n) (H n)) ∧
      (∀ n (q : P), originalWeakNativeRelativeThreeForm S (an n).val.val (bn n).val.val
        (F n) (H n) q = originalGlobalNativeRelativeThreeForm S.bundle (A n) (B n) q) ∧
      ∀ (φ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ →
        let I : P → ℝ := fun q => φ q *
          (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa q -
           ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb q)
        let L : P → ℝ := fun q =>
          (ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := Model 4) (F := ℝ) (n := 3)
            ((mvfderiv (𝓡 4) φ q).smulRight (originalWeakNativeRelativeThreeForm S a b Fa Fb q)))
            (ASDGeometry.tangentFrame G q) / ASDGeometry.volumeCoefficient G S.metricData.metric q
        (∀ q, I q + L q = originalWeakSameNativeTubeDensity S a b Fa Fb φ q) ∧
        Integrable I S.measure ∧ Integrable L S.measure ∧
        Tendsto (fun n => ∫ q, |φ q * nativeSignedCurvatureDifference S (A n) (B n) q - I q|
          ∂S.measure) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ q, |nativeRelativeDerivativeDensity S (A n) (B n) φ q - L q|
          ∂S.measure) atTop (𝓝 0) ∧
        (∫ q, I q ∂S.measure) = -(∫ q, L q ∂S.measure)

theorem the_same_original_native_weak_curvature_pair_has_its_global_compact_test_stokes :
    ExpectedWholeB2841OriginalNativeWeakCompactTestStokes.{u} := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan Z hBorel hFref iFref hx hy a b ha hb
  obtain ⟨an,bn,A,B,F,H,hxCore,hyCore,hCore,_hOne,hCoreInt,hFaInt,hFbInt,hFL,hHL,hPoint,hα⟩ :=
    the_same_original_reference_pair_has_its_strong_native_rank_two_transgression
      S hν hS x y Fref Fa Fb hFref iFref hx hy a b ha hb
  have hσ := metricOrientationSign_measurable G hBorel
  have hF (n : ℕ) : ASDClosedGraph.CurvatureRepresents S.bundle (A n).val.val (F n) := (hCore n).1.2.1
  have hH (n : ℕ) : ASDClosedGraph.CurvatureRepresents S.bundle (B n).val.val (H n) := (hCore n).2.2.1
  refine ⟨the_weak_relative_three_form_reads_the_same_actual_native_polynomial S a b Fa Fb,
    an,bn,A,B,F,H,hxCore,hyCore,hCore,?_,?_⟩
  · intro n q
    ext v
    rw [the_weak_relative_three_form_reads_the_same_actual_native_polynomial]
    exact (hPoint n q v).symm
  · intro φ hφ hK I L
    refine ⟨original_weak_test_density_is_the_same_anchored_tube_integrand S a b Fa Fb φ,?_⟩
    exact native_weak_compact_test_is_same_stage_limit S hν hS hσ a b Fa Fb A B F H hF hH
      (fun n => (hCoreInt n).1) (fun n => (hCoreInt n).2) hFaInt hFbInt hFL hHL
      (fun i j k => ⟨(hα i j k).1,(hα i j k).2.1,(hα i j k).2.2.1⟩) φ hφ hK

end KnotHolonomy.ProofExecution20261113.OriginalNativeWeakRelativeCurvatureHasItsGlobalCompactTestStokes

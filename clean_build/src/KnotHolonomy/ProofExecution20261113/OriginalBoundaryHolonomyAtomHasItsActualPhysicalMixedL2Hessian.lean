import KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
import KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframeRegularity
import KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification

noncomputable section
open Set Topology Metric MeasureTheory unitInterval KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
open scoped Matrix Matrix.Norms.Elementwise ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2825OriginalChronologicalTimeMassBounds

theorem same_actual_segment_coefficient_mass_is_its_true_physical_time_integral :
  ∀ (B : MatrixCoefficientPath) (a h : ℝ), 0 < h →
    actualTimeCoefficientMass (operatorSegment a h B) =
      ∫ s in a..a+h, actualTimeCoefficientNorm B s := by
  intro B a h hh
  unfold actualTimeCoefficientMass
  calc
    (∫ s in (0 : ℝ)..1, actualTimeCoefficientNorm (operatorSegment a h B) s) =
      ∫ s in (0 : ℝ)..1, actualTimeCoefficientNorm B (a + h*s) * h := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
        unfold actualTimeCoefficientNorm
        rw [operatorSegment_apply, norm_smul,Real.norm_eq_abs,abs_of_pos hh]
        have hproj : ((projIcc 0 1 zero_le_one s : I) : ℝ) = s := by
          exact congrArg Subtype.val (projIcc_val zero_le_one (⟨s,hs'⟩ : I))
        rw [hproj, mul_comm]
    _ = h • (∫ s in (0 : ℝ)..1, actualTimeCoefficientNorm B (a+h*s)) := by
      rw [intervalIntegral.integral_mul_const]
      change _ * h = h * _
      ring
    _ = ∫ s in a..a+h, actualTimeCoefficientNorm B s := by
      simpa only [mul_zero,add_zero,mul_one] using
        intervalIntegral.smul_integral_comp_add_mul (f := actualTimeCoefficientNorm B)
          (a := (0 : ℝ)) (b := (1 : ℝ)) h a

private theorem subinterval_mass_le (B : MatrixCoefficientPath) (a h : ℝ)
    (ha : 0 ≤ a) (hh : 0 < h) (he : a+h ≤ 1) :
    actualTimeCoefficientMass (operatorSegment a h B) ≤ actualTimeCoefficientMass B := by
  rw [same_actual_segment_coefficient_mass_is_its_true_physical_time_integral B a h hh]
  exact intervalIntegral.integral_mono_interval ha (le_add_of_nonneg_right hh.le) he
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((actualTimeCoefficientNorm_continuous B).intervalIntegrable 0 1)

private def segmentSeed : MatrixTimePath := ContinuousMap.const I (1 : Matrix2)
private def segmentCommonBound : ℝ := max 1 (16*‖segmentSeed‖)
private def productCommonBound : ℝ := max 1 ‖matrixLeftMultiplication‖
private def chronologicalTimeBound (n : ℕ) : ℝ :=
  (4 * productCommonBound * segmentCommonBound)^n * max 1 ‖(1 : Matrix2)‖

private theorem segment_common_bound_ge_one : 1 ≤ segmentCommonBound := le_max_left _ _
private theorem product_common_bound_ge_one : 1 ≤ productCommonBound := le_max_left _ _
private theorem chronological_time_bound_ge_one (n : ℕ) : 1 ≤ chronologicalTimeBound n := by
  have hP := product_common_bound_ge_one
  have hS := segment_common_bound_ge_one
  have hbase : 1 ≤ 4 * productCommonBound * segmentCommonBound := by
    calc
      1 ≤ (4 : ℝ) := by norm_num
      _ ≤ 4 * productCommonBound := by simpa using mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤4)
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hS
          (mul_nonneg (by norm_num) (zero_le_one.trans hP))
  unfold chronologicalTimeBound
  calc
    1 ≤ (4 * productCommonBound * segmentCommonBound)^n := one_le_pow₀ hbase
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 ‖(1 : Matrix2)‖)
        (pow_nonneg (zero_le_one.trans hbase) n)

private theorem true_segment_endpoint_all_time_mass_bounds
    (B : MatrixCoefficientPath) (a h : ℝ) (ha : 0 ≤ a)
    (hh : 0 < h) (he : a+h ≤ 1) (hB : |h| * ‖B‖ ≤ (1/2 : ℝ)) :
    ‖operatorSegmentEndpoint a h B‖ ≤ segmentCommonBound ∧
      (∀ H : MatrixCoefficientPath, ‖operatorSegmentEndpointDerivative a h B H‖ ≤
        segmentCommonBound * actualTimeCoefficientMass H) ∧
      (∀ H K : MatrixCoefficientPath, ‖segmentDoubleInsertion a h B H K‖ ≤
        segmentCommonBound * actualTimeCoefficientMass H * actualTimeCoefficientMass K) := by
  let C := operatorSegment a h B
  have hC : ‖C‖ ≤ (1/2 : ℝ) := (operatorSegmentLinear_norm_le a h B).trans hB
  obtain ⟨hU,h₁,h₂⟩ := half_small_true_volterra_solution_and_both_insertion_time_mass_bounds C hC
  have hM16 : 16 * ‖segmentSeed‖ ≤ segmentCommonBound := le_max_right _ _
  have hM2 : 2 * ‖segmentSeed‖ ≤ segmentCommonBound := by
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 16) (norm_nonneg segmentSeed)).trans hM16
  have hM4 : 4 * ‖segmentSeed‖ ≤ segmentCommonBound := by
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) (norm_nonneg segmentSeed)).trans hM16
  refine ⟨?_,?_,?_⟩
  · exact ((matrixVolterraSolution C).norm_coe_le_norm (1:I)).trans (hU.trans hM2)
  · intro H
    let J := operatorSegment a h H
    have hMass : actualTimeCoefficientMass J ≤ actualTimeCoefficientMass H :=
      subinterval_mass_le H a h ha hh he
    change ‖(fderiv ℝ matrixVolterraSolution C J) (1 : I)‖ ≤ _
    exact ((fderiv ℝ matrixVolterraSolution C J).norm_coe_le_norm (1:I)).trans
      ((h₁ J).trans (mul_le_mul hM4 hMass
        (actualTimeCoefficientMass_nonnegative J) (zero_le_one.trans segment_common_bound_ge_one)))
  · intro H K
    let J := operatorSegment a h H
    let L := operatorSegment a h K
    have hMJ : actualTimeCoefficientMass J ≤ actualTimeCoefficientMass H :=
      subinterval_mass_le H a h ha hh he
    have hML : actualTimeCoefficientMass L ≤ actualTimeCoefficientMass K :=
      subinterval_mass_le K a h ha hh he
    change ‖(volterraDoubleInsertion C J L) (1 : I)‖ ≤ _
    exact ((volterraDoubleInsertion C J L).norm_coe_le_norm (1:I)).trans
      ((h₂ J L).trans (mul_le_mul
        (mul_le_mul hM16 hMJ (actualTimeCoefficientMass_nonnegative J)
          (zero_le_one.trans segment_common_bound_ge_one)) hML
        (actualTimeCoefficientMass_nonnegative L)
        (mul_nonneg (zero_le_one.trans segment_common_bound_ge_one) (actualTimeCoefficientMass_nonnegative H))))

private theorem product_norm_le_of_bounds {A B : Matrix2} {u v : ℝ} (hu : 0 ≤ u)
    (hA : ‖A‖ ≤ u) (hB : ‖B‖ ≤ v) : ‖A*B‖ ≤ productCommonBound*u*v := by
  have hK : ‖matrixLeftMultiplication‖ ≤ productCommonBound := le_max_right _ _
  have h0 : 0 ≤ productCommonBound := zero_le_one.trans product_common_bound_ge_one
  calc
    ‖A*B‖ ≤ ‖matrixLeftMultiplication A‖*‖B‖ := (matrixLeftMultiplication A).le_opNorm B
    _ ≤ (productCommonBound*u)*v :=
      mul_le_mul (((matrixLeftMultiplication.le_opNorm A).trans
        (mul_le_mul hK hA (norm_nonneg A) h0))) hB (norm_nonneg B) (mul_nonneg h0 hu)

private theorem time_subdivision_bound_aux (B : MatrixCoefficientPath) (h : ℝ) (hh : 0 < h)
    (hB : |h| * ‖B‖ ≤ (1/2 : ℝ)) (n : ℕ) (hn : (n : ℝ)*h ≤ 1) :
    ‖subdivisionEndpoint h B n‖ ≤ chronologicalTimeBound n ∧
    (∀ H : MatrixCoefficientPath, ‖subdivisionEndpointDerivative h B n H‖ ≤
      chronologicalTimeBound n * actualTimeCoefficientMass H) ∧
    (∀ H K : MatrixCoefficientPath, ‖subdivisionDoubleInsertion h B n H K‖ ≤
      chronologicalTimeBound n * actualTimeCoefficientMass H * actualTimeCoefficientMass K) := by
  induction n with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · simpa only [subdivisionEndpoint,chronologicalTimeBound,pow_zero,one_mul] using le_max_right 1 ‖(1:Matrix2)‖
    · intro H
      simp only [subdivisionEndpointDerivative,ContinuousLinearMap.zero_apply,norm_zero]
      exact mul_nonneg (zero_le_one.trans (chronological_time_bound_ge_one 0))
        (actualTimeCoefficientMass_nonnegative H)
    · intro H K
      simp only [subdivisionDoubleInsertion,norm_zero]
      exact mul_nonneg
        (mul_nonneg (zero_le_one.trans (chronological_time_bound_ge_one 0)) (actualTimeCoefficientMass_nonnegative H))
        (actualTimeCoefficientMass_nonnegative K)
  | succ n ih =>
    have hnNew : (n:ℝ)*h+h ≤ 1 := by
      simpa only [Nat.cast_succ,add_mul,one_mul] using hn
    have hnPrev : (n:ℝ)*h ≤ 1 := (le_add_of_nonneg_right hh.le).trans hnNew
    obtain ⟨hU,hD,hJ⟩ := ih hnPrev
    obtain ⟨hE,hDE,hJE⟩ := true_segment_endpoint_all_time_mass_bounds B (n*h) h
      (mul_nonneg (Nat.cast_nonneg n) hh.le) hh hnNew hB
    let Z := productCommonBound * segmentCommonBound * chronologicalTimeBound n
    have hP := zero_le_one.trans product_common_bound_ge_one
    have hS := zero_le_one.trans segment_common_bound_ge_one
    have hN := zero_le_one.trans (chronological_time_bound_ge_one n)
    have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg hP hS) hN
    have hNext : chronologicalTimeBound (n+1) = 4 * Z := by
      change (4 * productCommonBound * segmentCommonBound)^(n+1) * max 1 ‖(1:Matrix2)‖ =
        4 * (productCommonBound * segmentCommonBound *
          ((4 * productCommonBound * segmentCommonBound)^n * max 1 ‖(1:Matrix2)‖))
      rw [pow_succ]
      ring
    refine ⟨?_,?_,?_⟩
    · rw [subdivisionEndpoint,hNext]
      exact (product_norm_le_of_bounds hS hE hU).trans (by change Z ≤ 4*Z; linarith)
    · intro H
      let m := actualTimeCoefficientMass H
      have hM : 0 ≤ m := actualTimeCoefficientMass_nonnegative H
      have hL : ‖operatorSegmentEndpoint (n*h) h B *
          subdivisionEndpointDerivative h B n H‖ ≤ Z * m :=
        (product_norm_le_of_bounds hS hE (hD H)).trans_eq (by dsimp [Z,m]; ring)
      have hR : ‖operatorSegmentEndpointDerivative (n*h) h B H *
          subdivisionEndpoint h B n‖ ≤ Z * m :=
        (product_norm_le_of_bounds (mul_nonneg hS hM) (hDE H) hU).trans_eq (by dsimp [Z,m]; ring)
      change ‖operatorSegmentEndpoint (n*h) h B * subdivisionEndpointDerivative h B n H +
          operatorSegmentEndpointDerivative (n*h) h B H * subdivisionEndpoint h B n‖ ≤ _
      rw [hNext]
      exact (norm_add_le _ _).trans ((add_le_add hL hR).trans (by
        change Z*m + Z*m ≤ (4*Z)*m
        have := mul_nonneg hZ hM
        nlinarith))
    · intro H K
      let M := actualTimeCoefficientMass H
      let N := actualTimeCoefficientMass K
      have hM : 0 ≤ M := actualTimeCoefficientMass_nonnegative H
      have hNN : 0 ≤ N := actualTimeCoefficientMass_nonnegative K
      have hL : ‖operatorSegmentEndpoint (n*h) h B * subdivisionDoubleInsertion h B n H K‖ ≤ Z*M*N :=
        (product_norm_le_of_bounds hS hE (hJ H K)).trans_eq (by dsimp [Z,M,N]; ring)
      have hC₁ : ‖operatorSegmentEndpointDerivative (n*h) h B K *
          subdivisionEndpointDerivative h B n H‖ ≤ Z*M*N :=
        (product_norm_le_of_bounds (mul_nonneg hS hNN) (hDE K) (hD H)).trans_eq (by dsimp [Z,M,N]; ring)
      have hC₂ : ‖operatorSegmentEndpointDerivative (n*h) h B H *
          subdivisionEndpointDerivative h B n K‖ ≤ Z*M*N :=
        (product_norm_le_of_bounds (mul_nonneg hS hM) (hDE H) (hD K)).trans_eq (by dsimp [Z,M,N]; ring)
      have hR : ‖segmentDoubleInsertion (n*h) h B H K * subdivisionEndpoint h B n‖ ≤ Z*M*N :=
        (product_norm_le_of_bounds (mul_nonneg (mul_nonneg hS hM) hNN) (hJE H K) hU).trans_eq
          (by dsimp [Z,M,N]; ring)
      rw [subdivisionDoubleInsertion,hNext]
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add hL hC₁))
        ((norm_add_le _ _).trans (add_le_add hC₂ hR))).trans_eq (by dsimp [M,N]; ring))

theorem same_actual_chronological_first_and_second_insertions_have_time_mass_bounds :
  ∀ n : ℕ, ∃ D : ℝ, 1 ≤ D ∧
    ∀ (B : MatrixCoefficientPath) (h : ℝ), 0 < h → (n : ℝ) * h ≤ 1 →
      |h| * ‖B‖ ≤ (1/2 : ℝ) →
      ‖subdivisionEndpoint h B n‖ ≤ D ∧
      (∀ H : MatrixCoefficientPath,
        ‖subdivisionEndpointDerivative h B n H‖ ≤ D * actualTimeCoefficientMass H) ∧
      (∀ H K : MatrixCoefficientPath, ‖subdivisionDoubleInsertion h B n H K‖ ≤
        D * actualTimeCoefficientMass H * actualTimeCoefficientMass K) := by
  intro n
  exact ⟨chronologicalTimeBound n, chronological_time_bound_ge_one n, fun B h hh hn hB =>
    time_subdivision_bound_aux B h hh hB n hn⟩

end KnotHolonomy.ProofExecution20261113.B2825OriginalChronologicalTimeMassBounds

noncomputable section
open Set Topology Filter Function MeasureTheory Manifold Bundle Matrix unitInterval KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2

open KnotHolonomy.Dots.Development.GaugeGeometry
set_option synthInstance.maxHeartbeats 200000

open private slice_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

abbrev parameterTube := ℝ × ℂ
def physicalOriginalTestMagnitude {K : Representative} (ν : ℕ)
    (H : SmoothConnection K) (p : Complement K) : ℝ :=
  Real.sqrt (testNormSquare ν H p)

def sameOriginalDiskTimeMass (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (i : Fin P.arity) (z : ℂ) : ℝ :=
  if hz : ‖z‖ ≤ 1 then actualTimeCoefficientMass
    (matrixMultiplicationPath (actualOriginalDiskCurve K P H i ⟨z,hz⟩)) else 0

private def nativeTimeRead (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (i : Fin P.arity) (x : parameterTube) : ℝ :=
  if hz : ‖x.2‖ ≤ 1 then actualTimeCoefficientNorm
    (matrixMultiplicationPath (actualOriginalDiskCurve K P H i ⟨x.2,hz⟩)) x.1 else 0

theorem physical_testMagnitude_memLp {K : Representative} (ν : ℕ) (hν : 0 < (ν:ℝ))
    (H : SmoothConnection K) (hH : HasCompactSupport (testNormSquare ν H)) :
    MemLp (physicalOriginalTestMagnitude ν H) 2 (patchedConeMeasure K (ν:ℝ)) := by
  have hSq : Continuous (testNormSquare ν H) := by
    unfold testNormSquare
    exact continuous_finsetSum _ fun i _ =>
      (((H.2.2.continuous).comp (patchedConeFrame_contMDiff K hν.ne' 1 i).continuous).norm.pow 2)
  have hS : Function.support (physicalOriginalTestMagnitude ν H) ⊆ Function.support (testNormSquare ν H) := by
    intro p hp
    simp only [Function.mem_support] at hp ⊢
    intro hz
    exact hp (by simp [physicalOriginalTestMagnitude,hz])
  have hComp : HasCompactSupport (physicalOriginalTestMagnitude ν H) :=
    (show IsCompact (tsupport (testNormSquare ν H)) from hH).of_isClosed_subset
      isClosed_closure (closure_mono hS)
  letI := patchedConeMeasure_isFinite K hν
  exact (Real.continuous_sqrt.comp hSq).memLp_of_hasCompactSupport hComp

private theorem nativeTimeRead_stronglyMeasurable (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (i : Fin P.arity) : StronglyMeasurable (nativeTimeRead K P H i) := by
  obtain ⟨hPa,_,_⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K P
  let S : Set parameterTube := univ ×ˢ {z : ℂ | ‖z‖ ≤ 1}
  have hSm : MeasurableSet S := MeasurableSet.univ.prod (isClosed_le continuous_norm continuous_const).measurableSet
  let e : S → parameterTube := Subtype.val
  have hEmb : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hSm
  let coord (x : S) := (x.val.1,(⟨x.val.2,x.property.2⟩ : UnitDisk))
  have hc : Continuous coord :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let U (tz : ℝ × UnitDisk) := matrixMultiplicationPathCLM (actualOriginalDiskCurve K P H i tz.2)
  have hU : Continuous U := matrixMultiplicationPathCLM.continuous.comp ((hPa H i).comp continuous_snd)
  have hn : Continuous (fun tz : ℝ × UnitDisk => actualTimeCoefficientNorm (U tz) tz.1) := by
    unfold actualTimeCoefficientNorm
    have hT : Continuous (fun tz : ℝ × UnitDisk => projIcc 0 1 zero_le_one tz.1) :=
      continuous_projIcc.comp continuous_fst
    exact (continuous_eval.comp (hU.prodMk hT)).norm
  let u : S → ℝ := fun x => actualTimeCoefficientNorm (U (coord x)) x.val.1
  have hm : Measurable u := (hn.comp hc).measurable
  have heq : nativeTimeRead K P H i = e.extend u (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ S
    · calc
        nativeTimeRead K P H i x = u ⟨x,hx⟩ := dif_pos hx.2
        _ = _ := (hEmb.injective.extend_apply u (fun _ => 0) ⟨x,hx⟩).symm
    · have hx' : ¬ ∃ y : S, e y = x := fun ⟨y,hy⟩ => hx (hy ▸ y.property)
      rw [Function.extend_apply' u (fun _ => 0) x hx']
      exact dif_neg (fun h => hx ⟨mem_univ _,h⟩)
  rw [heq]
  exact (hEmb.measurable_extend hm measurable_const).stronglyMeasurable

private theorem true_tangent_coframe_coeffs_continuous_on_full_disk
    (K : Representative) (P : IntrinsicGenerator K) (ν : ℕ) (hν : (ν:ℝ) ≠ 0)
    (i : Fin P.arity) (j : Fin 3) :
    let S : Set parameterTube := univ ×ˢ Metric.closedBall (0:ℂ) 1
    ContinuousOn (fun x : parameterTube =>
      patchedConeCoframe K (ν:ℝ) 1 (P.tori.q i x) j
        (realCurveTangent (𝓡 3) (P.tori.curve i x.2) x.1)) S := by
  intro S
  let J := 𝓘(ℝ,parameterTube)
  let q := P.tori.q i
  have hQ (x : parameterTube) (hx : x ∈ S) : ContMDiffAt J (𝓡 3) ∞ q x :=
    P.tori.smooth_at i x.1 x.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2)
  have hOn : ContMDiffOn J (𝓡 3) ∞ q S := fun x hx => (hQ x hx).contMDiffWithinAt
  have hUnique : UniqueMDiffOn J S := by
    apply UniqueDiffOn.uniqueMDiffOn
    refine uniqueDiffOn_convex (convex_univ.prod (convex_closedBall (0 : ℂ) 1)) ?_
    refine ⟨(0,0),?_⟩
    rw [show S = (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 from rfl,interior_prod_eq,interior_univ]
    exact ⟨mem_univ _, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
  let lift (x : parameterTube) : TangentBundle J parameterTube :=
    ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1,0)⟩
  have hLift : Continuous lift :=
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const :
       ContMDiff J J.tangent ∞ lift).continuous
  have hTW : ContinuousOn (tangentMapWithin J (𝓡 3) q S ∘ lift) S :=
    (hOn.continuousOn_tangentMapWithin (by simp) hUnique).comp hLift.continuousOn (fun _ hx => hx)
  have hT : ContinuousOn (tangentMap J (𝓡 3) q ∘ lift) S := by
    apply hTW.congr
    intro x hx
    exact (tangentMapWithin_eq_tangentMap (p := lift x) (hUnique x hx)
      ((hQ x hx).mdifferentiableAt (by simp))).symm
  have hco := (patchedConeCoframe_contMDiff K hν 1 j).continuous.comp_continuousOn hT
  apply hco.congr
  intro x hx
  have hz : ‖x.2‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2
  change patchedConeCoframe K (ν:ℝ) 1 (q x) j
    (realCurveTangent (𝓡 3) (P.tori.curve i x.2) x.1) =
      patchedConeCoframe K (ν:ℝ) 1 (q x) j
        (mfderiv J (𝓡 3) q x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1,0)))
  rw [slice_tangent P.tori i x.1 ⟨x.2,hz⟩]

private theorem actual_time_row_point_bounded_by_physical_frame
    (K : Representative) (P : IntrinsicGenerator K) (ν : ℕ) (hν : (ν:ℝ) ≠ 0) (i : Fin P.arity) :
    let Q : Set parameterTube := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (H : SmoothConnection K) (x : parameterTube), x ∈ Q →
      ‖nativeTimeRead K P H i x‖ ≤ M * physicalOriginalTestMagnitude ν H (P.tori.q i x) := by
  intro Q
  let s (x : parameterTube) := ∑ j : Fin 3, |patchedConeCoframe K (ν:ℝ) 1 (P.tori.q i x) j
    (realCurveTangent (𝓡 3) (P.tori.curve i x.2) x.1)|
  have hc : ContinuousOn s Q :=
    continuousOn_finsetSum _ fun j _ => ((true_tangent_coframe_coeffs_continuous_on_full_disk K P ν hν i j).abs.mono
      (fun _ hx => ⟨mem_univ _,hx.2⟩))
  have hComp : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := hComp.exists_bound_of_continuousOn hc
  let C := max 0 B
  let L : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) := matrixLeftMultiplication
  let M := ‖L‖ * C
  have hLn : 0 ≤ ‖L‖ := norm_nonneg L
  refine ⟨M,mul_nonneg hLn (le_max_left _ _),?_⟩
  intro H x hx
  have ht : x.1 ∈ Icc (0:ℝ) 1 := hx.1
  have hz : ‖x.2‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2
  let p := P.tori.q i x
  let u := realCurveTangent (𝓡 3) (P.tori.curve i x.2) x.1
  let a (j : Fin 3) := patchedConeCoframe K (ν:ℝ) 1 p j u
  let v (j : Fin 3) := H.val p (patchedConeFrame K (ν:ℝ) 1 p j)
  have hv (j : Fin 3) : ‖v j‖ ≤ physicalOriginalTestMagnitude ν H p := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j : Fin 3 => ‖v j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hEq : H.val p u = ∑ j, a j • v j := by
    have h := congrArg (fun y => H.val p y) (patchedConeFrame_expansion K hν 1 p u)
    rw [map_sum] at h
    simpa only [map_smul] using h.symm
  have hScore : s x ≤ C := (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  have hu : ‖H.val p u‖ ≤ C * physicalOriginalTestMagnitude ν H p := calc
    _ = ‖∑ j, a j • v j‖ := congrArg norm hEq
    _ ≤ ∑ j, ‖a j • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |a j| * physicalOriginalTestMagnitude ν H p := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = s x * physicalOriginalTestMagnitude ν H p := by
      rw [← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hScore (Real.sqrt_nonneg _)
  have hRead : nativeTimeRead K P H i x = ‖matrixLeftMultiplication (H.val p u)‖ := by
    rw [nativeTimeRead,dif_pos hz]
    unfold actualTimeCoefficientNorm
    rw [show projIcc 0 1 zero_le_one x.1 = (⟨x.1,ht⟩ : I) from projIcc_val zero_le_one (⟨x.1,ht⟩ : I)]
    change ‖matrixLeftMultiplication
      (curveCoefficientPath (𝓡 3) H.val H.2.2 (P.tori.curve i x.2)
        (P.tori.curve_smooth i x.2 hz) ⟨x.1,ht⟩)‖ = _
    rw [curveCoefficientPath_apply]
    rfl
  rw [hRead,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  calc
    ‖matrixLeftMultiplication (H.val p u)‖ ≤ ‖L‖ * ‖H.val p u‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * physicalOriginalTestMagnitude ν H p) := mul_le_mul_of_nonneg_left hu hLn
    _ = M * physicalOriginalTestMagnitude ν H (P.tori.q i x) := by simp only [M,p,mul_assoc]

private theorem unit_time_average_l2 (μ : Measure ℂ) [SFinite μ] (f : ℝ × ℂ → ℝ)
    (hf : StronglyMeasurable f) :
    let τ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
    let out := fun z => ∫ t, f (t,z) ∂τ
    eLpNorm out 2 μ ≤ eLpNorm f 2 (τ.prod μ) := by
  intro τ out
  let : IsProbabilityMeasure τ := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; simp⟩
  have hOut : StronglyMeasurable out := hf.integral_prod_left'
  have hsq {X : Type} [MeasurableSpace X] {η : Measure X} {u : X → ℝ}
      (hu : AEStronglyMeasurable u η) :
      eLpNorm u 2 η ^ (2:ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂η := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hu,← ENNReal.rpow_mul]
    norm_num
  have hrow (z : ℂ) : StronglyMeasurable (fun t => f (t,z)) :=
    hf.comp_measurable measurable_prodMk_right
  have hrowB (z : ℂ) : ‖out z‖ₑ ^ (2:ℝ) ≤ ∫⁻ t, ‖f (t,z)‖ₑ ^ (2:ℝ) ∂τ := by
    have hL : ‖out z‖ₑ ≤ eLpNorm (fun t => f (t,z)) 2 τ := calc
      _ ≤ ∫⁻ t, ‖f (t,z)‖ₑ ∂τ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun t => f (t,z)) 1 τ :=
        (eLpNorm_one_eq_lintegral_enorm (hrow z).aestronglyMeasurable).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [← hsq (η:=τ) (u:=fun t : ℝ => f (t,z)) (hrow z).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow hL (by norm_num : (0:ℝ) ≤ 2)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).1
  rw [hsq hOut.aestronglyMeasurable,hsq hf.aestronglyMeasurable]
  have hpow : Measurable (fun p => ‖f p‖ₑ ^ (2:ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp hf.enorm
  exact (lintegral_mono hrowB).trans_eq (lintegral_prod_symm' _ hpow).symm

theorem each_original_direction_time_mass_is_controlled_by_same_native_physical_L2 :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ν : ℕ), 0 < (ν:ℝ) →
    let μ := patchedConeMeasure K (ν:ℝ)
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)
    ∀ i : Fin P.arity, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ H : SmoothConnection K, HasCompactSupport (testNormSquare ν H) →
        MemLp (sameOriginalDiskTimeMass K P H i) 2 μD ∧
        eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD ≤
          C * eLpNorm (physicalOriginalTestMagnitude ν H) 2 μ := by
  classical
  intro K P ν hν μ μD i
  letI : SFinite μD := inferInstanceAs (SFinite ((volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)))
  let τ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let Q := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1
  let q := P.tori.q i
  have hProd : τ.prod μD = (volume : Measure parameterTube).restrict Q :=
    Measure.prod_restrict (Icc (0:ℝ) 1) (Metric.closedBall (0:ℂ) 1)
  obtain ⟨A,hA,hq,hDom⟩ := each_original_full_disk_holonomy_tube_has_actual_physical_volume_domination K P (ν:ℝ) hν.ne' i
  obtain ⟨M,hM,hRead⟩ := actual_time_row_point_bounded_by_physical_frame K P ν hν.ne' i
  let C := ENNReal.ofReal M * ENNReal.ofReal A ^ (1/2:ℝ)
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ENNReal.ofReal_ne_top)
  refine ⟨C,hC,?_⟩
  intro H hH
  let g := physicalOriginalTestMagnitude ν H
  let R := nativeTimeRead K P H i
  have hg : MemLp g 2 μ := physical_testMagnitude_memLp ν hν H hH
  have hg1 : MemLp g 2 (ENNReal.ofReal A • μ) := hg.smul_measure ENNReal.ofReal_ne_top
  have hgMap : MemLp g 2 (Measure.map q ((volume : Measure parameterTube).restrict Q)) := hg1.mono_measure hDom
  have hpull : eLpNorm (g ∘ q) 2 ((volume : Measure parameterTube).restrict Q) ≤
      ENNReal.ofReal A ^ (1/2:ℝ) * eLpNorm g 2 μ := by
    rw [← eLpNorm_map_measure hgMap.aestronglyMeasurable hq]
    calc
      _ ≤ eLpNorm g 2 (ENNReal.ofReal A • μ) := eLpNorm_mono_measure _ hDom
      _ = _ := by
        rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ 0)
          (by norm_num : (2:ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (ENNReal.ofReal A),smul_eq_mul]
        norm_num
  have hR : StronglyMeasurable R := nativeTimeRead_stronglyMeasurable K P H i
  have hpoint : ∀ᵐ x ∂(volume : Measure parameterTube).restrict Q, ‖R x‖ ≤ M * ‖(g ∘ q) x‖ :=
    (ae_restrict_mem (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono (fun x hx => by
      have hnonneg : 0 ≤ (g ∘ q) x := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg hnonneg]
      exact hRead H x hx)
  have hRT : eLpNorm R 2 (τ.prod μD) ≤ C * eLpNorm g 2 μ := by
    rw [hProd]
    calc
      _ ≤ ENNReal.ofReal M * eLpNorm (g ∘ q) 2 ((volume : Measure parameterTube).restrict Q) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hR.aestronglyMeasurable hpoint 2
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal A ^ (1/2:ℝ) * eLpNorm g 2 μ) := by gcongr
      _ = _ := by dsimp [C]; rw [mul_assoc]
  have hEq (z : ℂ) : sameOriginalDiskTimeMass K P H i z = ∫ t, R (t,z) ∂τ := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [sameOriginalDiskTimeMass,dif_pos hz,actualTimeCoefficientMass,
        intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show _ = nativeTimeRead K P H i (t,z)
      rw [nativeTimeRead,dif_pos hz]
    · rw [sameOriginalDiskTimeMass,dif_neg hz]
      have he : (fun t => R (t,z)) = fun _ : ℝ => (0:ℝ) :=
        funext (fun t => dif_neg hz)
      rw [he,integral_zero]
  have heq : sameOriginalDiskTimeMass K P H i = fun z => ∫ t, R (t,z) ∂τ := funext hEq
  have hEst := (unit_time_average_l2 μD R hR).trans hRT
  rw [← heq] at hEst
  have hMeas : AEStronglyMeasurable (sameOriginalDiskTimeMass K P H i) μD := by
    rw [heq]
    exact hR.integral_prod_left'.aestronglyMeasurable
  have hFin : eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD < ⊤ :=
    hEst.trans_lt (ENNReal.mul_lt_top hC hg.eLpNorm_lt_top)
  exact And.intro (show MemLp (sameOriginalDiskTimeMass K P H i) 2 μD from hFin) hEst

end KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2

noncomputable section
open Set Topology Filter Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow KnotHolonomy.ProofExecution20261113.B2825FixedOriginalDiskMixedModel KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification KnotHolonomy.ProofExecution20261113.B2825OriginalChronologicalTimeMassBounds KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2 KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

def actualPhysicalTestL2 {K : Representative} (ν : ℕ) (H : SmoothConnection K) : ℝ :=
  (eLpNorm (physicalOriginalTestMagnitude ν H) 2 (patchedConeMeasure K (ν:ℝ))).toReal

private def totalDirectionalMass (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (z : ℂ) : ℝ :=
  ∑ i : Fin P.arity, sameOriginalDiskTimeMass K P H i z

private theorem sameDirectionalMass_nonneg (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (i : Fin P.arity) (z : ℂ) :
    0 ≤ sameOriginalDiskTimeMass K P H i z := by
  unfold sameOriginalDiskTimeMass
  split
  · exact actualTimeCoefficientMass_nonnegative _
  · exact le_rfl

private theorem totalDirectionalMass_nonneg (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (z : ℂ) : 0 ≤ totalDirectionalMass K P H z :=
  Finset.sum_nonneg fun j _ => sameDirectionalMass_nonneg K P H j z

private theorem one_mass_le_total (K : Representative) (P : IntrinsicGenerator K)
    (H : SmoothConnection K) (z : ℂ) (j : Fin P.arity) :
    sameOriginalDiskTimeMass K P H j z ≤ totalDirectionalMass K P H z :=
  Finset.single_le_sum (fun i _ => sameDirectionalMass_nonneg K P H i z) (Finset.mem_univ j)

private theorem actual_two_direction_operator_coordinates (K : Representative) (P : IntrinsicGenerator K)
    (H W : SmoothConnection K) (z : UnitDisk) (i : Fin P.arity) :
    actualOriginalDiskOperatorDirection K P ![H,W] z i firstCoordinate =
      matrixMultiplicationPath (actualOriginalDiskCurve K P H i z) ∧
    actualOriginalDiskOperatorDirection K P ![H,W] z i secondCoordinate =
      matrixMultiplicationPath (actualOriginalDiskCurve K P W i z) := by
  constructor <;> unfold actualOriginalDiskOperatorDirection <;>
    rw [ContinuousLinearMap.comp_apply,finitePathCombinationCLM_apply,Fin.sum_univ_two] <;>
    simp [firstCoordinate,secondCoordinate]

private theorem actual_affineConnection_at_zero {K : Representative} {m : ℕ}
    (A : SmoothConnection K) (W : Fin m → SmoothConnection K) : affineConnection A W 0 = A := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change affineTangentForm (𝓡 3) A.val (fun i => (W i).val) 0 p u = _
  rw [affineTangentForm_apply]
  simp

private theorem nonnegative_holder_real_lp_two {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hRoot (a : X → ℝ) (ha : MemLp a 2 μ) (hn : ∀ x,0 ≤ a x) :
      Real.sqrt (∫ x, (a x)^2 ∂μ) = (eLpNorm a 2 μ).toReal := by
    have hpow : eLpNorm a 2 μ ^ (2:ℝ) = ∫⁻ x, ‖a x‖ₑ ^ (2:ℝ) ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ha.aestronglyMeasurable,
        ← ENNReal.rpow_mul]
      norm_num
    have hi : (∫ x, (a x)^2 ∂μ) = (∫⁻ x, ‖a x‖ₑ ^ (2:ℝ) ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (a x))
        (ha.aestronglyMeasurable.pow 2)]
      congr 1
      apply lintegral_congr
      intro x
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
      simp only [pow_two,Real.enorm_eq_ofReal (hn x),ENNReal.ofReal_mul (hn x)]
    rw [hi,← hpow,← ENNReal.toReal_rpow, Real.rpow_two, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hA : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf
  have hB : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hg
  have h :=
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hnf) (Filter.Eventually.of_forall hng) hA hB
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,hRoot f hf hnf,hRoot g hg hng] using h

private theorem total_direction_masses_controlled (K : Representative) (P : IntrinsicGenerator K)
    (ν : ℕ) (hν : 0 < (ν:ℝ)) :
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : SmoothConnection K, HasCompactSupport (testNormSquare ν H) →
      MemLp (totalDirectionalMass K P H) 2 μD ∧
      (eLpNorm (totalDirectionalMass K P H) 2 μD).toReal ≤ B * actualPhysicalTestL2 ν H := by
  classical
  intro μD
  let μ := patchedConeMeasure K (ν:ℝ)
  have hp := each_original_direction_time_mass_is_controlled_by_same_native_physical_L2 K P ν hν
  choose C hC hMass using hp
  let B := ∑ i : Fin P.arity, C i
  have hB : B < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hC i
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro H hH
  have hA : ∀ i : Fin P.arity, MemLp (sameOriginalDiskTimeMass K P H i) 2 μD :=
    fun i => (hMass i H hH).1
  have hS : MemLp (totalDirectionalMass K P H) 2 μD :=
    memLp_finsetSum Finset.univ (fun i _ => hA i)
  let G := physicalOriginalTestMagnitude ν H
  have hG : MemLp G 2 μ := physical_testMagnitude_memLp ν hν H hH
  have hE : eLpNorm (totalDirectionalMass K P H) 2 μD ≤ B * eLpNorm G 2 μ := calc
    _ ≤ ∑ i : Fin P.arity, eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD :=
      by
        have heq : (∑ i : Fin P.arity, sameOriginalDiskTimeMass K P H i) =
            totalDirectionalMass K P H := by
          funext z
          simp [totalDirectionalMass,Finset.sum_apply]
        rw [← heq]
        exact eLpNorm_sum_le (μ:=μD) (p:=(2:ℝ≥0∞)) (s:=Finset.univ)
          (f:=fun i : Fin P.arity => sameOriginalDiskTimeMass K P H i) (by norm_num)
    _ ≤ ∑ i : Fin P.arity, C i * eLpNorm G 2 μ := Finset.sum_le_sum fun i _ => (hMass i H hH).2
    _ = _ := by rw [← Finset.sum_mul]
  refine ⟨hS,?_⟩
  have hR := (ENNReal.toReal_le_toReal hS.eLpNorm_lt_top.ne
    (ENNReal.mul_lt_top hB hG.eLpNorm_lt_top).ne).2 hE
  rw [ENNReal.toReal_mul] at hR
  exact hR

private theorem real_scalar_chain_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y → ℝ) (U : Y) (D J : X →L[ℝ] Y) (H L : X) (ρ M P Q R : ℝ)
    (hM : 0 ≤ M) (hρ : |ρ| ≤ M) (h₁ : ‖fderiv ℝ F U‖ ≤ M)
    (h₂ : ‖fderiv ℝ (fderiv ℝ F) U‖ ≤ M)
    (hHL : ‖D H‖ ≤ P) (hLH : ‖D L‖ ≤ Q) (hJ : ‖J L‖ ≤ R) :
    |scalarSecondTest F U D J H ρ L| ≤ M * (M * Q * P + M * R) := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hHL
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hLH
  have hR : 0 ≤ R := (norm_nonneg _).trans hJ
  have ha : ‖(fderiv ℝ (fderiv ℝ F) U) (D L) (D H)‖ ≤ M * Q * P :=
    (((fderiv ℝ (fderiv ℝ F) U) (D L)).le_opNorm (D H)).trans
      (mul_le_mul (((fderiv ℝ (fderiv ℝ F) U).le_opNorm (D L)).trans
        (mul_le_mul h₂ hLH (norm_nonneg _) hM)) hHL (norm_nonneg _) (mul_nonneg hM hQ))
  have hb : ‖(fderiv ℝ F U) (J L)‖ ≤ M * R :=
    ((fderiv ℝ F U).le_opNorm (J L)).trans (mul_le_mul h₁ hJ (norm_nonneg _) hM)
  change |ρ * ((fderiv ℝ (fderiv ℝ F) U) (D L) (D H) + (fderiv ℝ F U) (J L))| ≤ _
  rw [abs_mul,← Real.norm_eq_abs]
  exact mul_le_mul hρ ((norm_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _) hM

theorem the_same_original_physical_boundary_atom_has_its_actual_symmetric_L2_mixed_hessian :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν:ℝ) →
    ∀ (P : WeightedFamily K) (i : ℕ) (V : SmoothGradientOutput ν P)
      (m : ℕ) (A : SmoothConnection K) (W₀ : Fin m → SmoothConnection K)
      (c₀ : Fin m → ℝ) (r : ℝ), 0 ≤ r →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ c ∈ Metric.closedBall c₀ r, ∀ (H W : SmoothConnection K),
          HasCompactSupport (testNormSquare ν H) →
          HasCompactSupport (testNormSquare ν W) →
        let A₀ := affineConnection A W₀ c
        let a : Perturbation := lp.single 1 i (P.weight i)
        let μ := patchedConeMeasure K (ν:ℝ)
        let val := fun u : TwoOriginalDirections =>
          intrinsicValue (P.generator i) (affineConnection A₀ ![H,W] u)
        let pair := fun (S T : SmoothConnection K) (s : ℝ) =>
          ∫ x, tracePairingDensity ν (V.gradient a (affineLine A₀ S s)) T x ∂μ
        let k := fderiv ℝ (fun u => fderiv ℝ val u secondCoordinate) 0 firstCoordinate
        (∀ s : ℝ, pair H W s = fderiv ℝ val (s • firstCoordinate) secondCoordinate) ∧
        (∀ s : ℝ, pair W H s = fderiv ℝ val (s • secondCoordinate) firstCoordinate) ∧
        HasDerivAt (pair H W) k 0 ∧ HasDerivAt (pair W H) k 0 ∧
        |k| ≤ C * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W := by
  classical
  intro K ν hν P i V m A W₀ c₀ r hr
  let Q := P.generator i
  let X₀ := Fin m → ℝ
  let ball := Metric.closedBall c₀ r
  let disk : Set ℂ := Metric.closedBall (0:ℂ) 1
  let μD := (volume : Measure ℂ).restrict disk
  let BQ : Set (X₀ × UnitDisk) := ball ×ˢ univ
  have hDisk : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    have he : {z : ℂ | ‖z‖ ≤ 1} = disk := by
      ext z
      simp [disk,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact isCompact_closedBall _ _
  let : CompactSpace UnitDisk := isCompact_iff_compactSpace.mp hDisk
  have hComp : IsCompact BQ := (isCompact_closedBall c₀ r).prod isCompact_univ
  obtain ⟨_,hρ,hJoint⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K Q
  obtain ⟨_,_,hSize⟩ := hJoint m A W₀
  obtain ⟨M,hM,hMR,_⟩ := hSize c₀ r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M)
  have hn0 : (0:ℝ) < n := (by positivity : 0 ≤ 2*M).trans_lt hn
  let h : ℝ := (n:ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr hn0
  have he : (n:ℝ)*h = 1 := mul_inv_cancel₀ hn0.ne'
  have hHalf (c : X₀) (hc : c ∈ ball) (z : UnitDisk) (j : Fin Q.arity) :
      |h| * ‖actualOriginalDiskOperatorCoefficient K Q A W₀ (c,z) j‖ ≤ (1/2:ℝ) := by
    have hC : ‖actualOriginalDiskOperatorCoefficient K Q A W₀ (c,z) j‖ ≤ M := hMR c hc z j
    rw [abs_of_pos hh]
    change (n:ℝ)⁻¹ * ‖actualOriginalDiskOperatorCoefficient K Q A W₀ (c,z) j‖ ≤ _
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hn0).2 (by linarith)

  obtain ⟨_,_,_,_,_,hModel⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_disk_derivative K Q
  obtain ⟨_,_,_,_,_,hUC,_,_,_,_,_,_,_⟩ := hModel m A W₀ c₀ r hr
  let U := actualOriginalDiskMatrixHolonomy K Q A W₀
  obtain ⟨F,hAgree,hExact⟩ :=
    the_original_integrated_mixed_scalar_row_is_read_on_every_valid_fixed_native_subdivision K Q
  let major (p : X₀ × UnitDisk) :=
    |Q.disk_density.density p.2.val| + ‖fderiv ℝ F.scalar (U p)‖ +
      ‖fderiv ℝ (fderiv ℝ F.scalar) (U p)‖
  have hMaj : ContinuousOn major BQ :=
    ((hρ.comp continuous_snd).continuousOn.abs.add
      ((F.smooth.continuous_fderiv (by simp)).comp_continuousOn hUC).norm).add
      (((F.smooth.fderiv_right (m:=1) (by simp)).continuous_fderiv (by simp)).comp_continuousOn hUC).norm
  obtain ⟨L,hL⟩ := hComp.exists_bound_of_continuousOn hMaj
  let A₁ := max 1 L
  have hA₁ : 0 ≤ A₁ := zero_le_one.trans (le_max_left _ _)
  obtain ⟨D,hD,hChron⟩ := same_actual_chronological_first_and_second_insertions_have_time_mass_bounds n
  have hDpos : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨B,hB,hMass⟩ := total_direction_masses_controlled K Q ν hν
  let C₀ : ℝ := A₁*(A₁*D*D+A₁*D)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let C := C₀*B*B
  refine ⟨C,mul_nonneg (mul_nonneg hC₀ hB) hB,?_⟩
  intro c hc H W hH hW A₀ a μ val pair k
  obtain ⟨hPair,hSwap,hDH,hDW⟩ :=
    the_same_actual_boundary_atom_trace_pairs_differentiate_as_its_original_scalar_mixed_hessian
      K ν hν.ne' P i V A₀ H W hH hW
  refine ⟨hPair,hSwap,hDH,hDW,?_⟩
  let V' : Fin 2 → SmoothConnection K := ![H,W]
  let B' (z : UnitDisk) := actualOriginalDiskOperatorCoefficient K Q A₀ V' (0,z)
  let E' (z : UnitDisk) := actualOriginalDiskOperatorDirection K Q V' z
  let D' (z : UnitDisk) := actualOriginalDiskFirstCLM K Q A₀ V' h n (0,z)
  let U' (z : UnitDisk) := actualOriginalDiskMatrixHolonomy K Q A₀ V' (0,z)
  have hB' (z : UnitDisk) :
      B' z = actualOriginalDiskOperatorCoefficient K Q A W₀ (c,z) := by
    funext j
    simp only [B',actualOriginalDiskOperatorCoefficient,actual_affineConnection_at_zero,A₀]
  have hU' (z : UnitDisk) : U' z = U (c,z) := by
    funext j
    simp only [U',U,actualOriginalDiskMatrixHolonomy,actual_affineConnection_at_zero,A₀]
  have hHalf' (z : UnitDisk) (j : Fin Q.arity) : |h| * ‖B' z j‖ ≤ (1/2:ℝ) := by
    rw [hB' z]
    exact hHalf c hc z j
  have hSmall' (z : UnitDisk) (j : Fin Q.arity) :
      B' z j ∈ coefficientDomain h := (hHalf' z j).trans_lt (by norm_num)
  let row : ℂ → ℝ := fun z =>
    if hz : ‖z‖ ≤ 1 then originalFixedDiskSecondCLM K Q F A₀ V' h n (0,⟨z,hz⟩)
      secondCoordinate firstCoordinate else 0
  have hIntegral : k = ∫ z : ℂ, row z :=
    hExact 2 A₀ V' 0 secondCoordinate firstCoordinate n h hh he hSmall'
  let X := fun z => totalDirectionalMass K Q H z
  let Y := fun z => totalDirectionalMass K Q W z
  obtain ⟨hXL, hXB⟩ := hMass H hH
  obtain ⟨hYL, hYB⟩ := hMass W hW
  have hx (z : ℂ) : 0 ≤ X z := totalDirectionalMass_nonneg K Q H z
  have hy (z : ℂ) : 0 ≤ Y z := totalDirectionalMass_nonneg K Q W z
  have hrow (z : UnitDisk) : ‖row z.val‖ ≤ C₀ * X z.val * Y z.val := by
    let J := jointEndpointSecondTest h n (B' z) (E' z) secondCoordinate
    have hbM : major (c,z) ≤ A₁ :=
      (le_abs_self _).trans ((hL (c,z) ⟨hc,mem_univ _⟩).trans (le_max_right _ _))
    have hρM : |Q.disk_density.density z.val| ≤ A₁ := by
      dsimp [major] at hbM
      linarith [norm_nonneg (fderiv ℝ F.scalar (U (c,z))), norm_nonneg (fderiv ℝ (fderiv ℝ F.scalar) (U (c,z)))]
    have hFM : ‖fderiv ℝ F.scalar (U' z)‖ ≤ A₁ := by
      rw [hU' z]
      dsimp [major] at hbM
      linarith [abs_nonneg (Q.disk_density.density z.val),norm_nonneg (fderiv ℝ (fderiv ℝ F.scalar) (U (c,z)))]
    have hF₂M : ‖fderiv ℝ (fderiv ℝ F.scalar) (U' z)‖ ≤ A₁ := by
      rw [hU' z]
      dsimp [major] at hbM
      linarith [abs_nonneg (Q.disk_density.density z.val),norm_nonneg (fderiv ℝ F.scalar (U (c,z)))]
    have hMassH (j : Fin Q.arity) :
        actualTimeCoefficientMass (E' z j firstCoordinate) = sameOriginalDiskTimeMass K Q H j z.val := by
      rw [show E' z j firstCoordinate = _ from
        (actual_two_direction_operator_coordinates K Q H W z j).1, sameOriginalDiskTimeMass,dif_pos z.property]
    have hMassW (j : Fin Q.arity) :
        actualTimeCoefficientMass (E' z j secondCoordinate) = sameOriginalDiskTimeMass K Q W j z.val := by
      rw [show E' z j secondCoordinate = _ from
        (actual_two_direction_operator_coordinates K Q H W z j).2, sameOriginalDiskTimeMass,dif_pos z.property]
    have hFX : ‖D' z firstCoordinate‖ ≤ D*X z.val := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hDpos (hx z.val))).2
      intro j
      change ‖subdivisionEndpointDerivative h (B' z j) n (E' z j firstCoordinate)‖ ≤ _
      have hC := (hChron (B' z j) h hh he.le (hHalf' z j)).2.1 (E' z j firstCoordinate)
      rw [hMassH j] at hC
      exact hC.trans (mul_le_mul_of_nonneg_left (one_mass_le_total K Q H z.val j) hDpos)
    have hFY : ‖D' z secondCoordinate‖ ≤ D*Y z.val := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hDpos (hy z.val))).2
      intro j
      change ‖subdivisionEndpointDerivative h (B' z j) n (E' z j secondCoordinate)‖ ≤ _
      have hC := (hChron (B' z j) h hh he.le (hHalf' z j)).2.1 (E' z j secondCoordinate)
      rw [hMassW j] at hC
      exact hC.trans (mul_le_mul_of_nonneg_left (one_mass_le_total K Q W z.val j) hDpos)
    have hFJ : ‖J firstCoordinate‖ ≤ D*Y z.val*X z.val := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hDpos (hy z.val)) (hx z.val))).2
      intro j
      rw [show J firstCoordinate j = _ from jointEndpointSecondTest_apply h n (B' z) (E' z)
        (hSmall' z) secondCoordinate firstCoordinate j]
      have hC := (hChron (B' z j) h hh he.le (hHalf' z j)).2.2
        (E' z j secondCoordinate) (E' z j firstCoordinate)
      rw [hMassW j,hMassH j] at hC
      exact hC.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (one_mass_le_total K Q W z.val j) hDpos)
        (one_mass_le_total K Q H z.val j) (sameDirectionalMass_nonneg K Q H j z.val)
        (mul_nonneg hDpos (hy z.val)))
    rw [show row z.val = _ from dif_pos z.property,Real.norm_eq_abs]
    exact (real_scalar_chain_bound F.scalar (U' z) (D' z) J secondCoordinate firstCoordinate
      (Q.disk_density.density z.val) A₁ _ _ _ hA₁ hρM hFM hF₂M hFY hFX hFJ).trans_eq <| by
      dsimp [C₀]
      ring
  have hrowDisk : ∀ᵐ z ∂μD, ‖row z‖ ≤ C₀ * (X z * Y z) :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz => by
      have hz' : ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
      simpa only [mul_assoc] using hrow ⟨z,hz'⟩
  have hEqInt : (∫ z : ℂ, row z) = ∫ z, row z ∂μD := by
    have heq : disk.indicator row = row := by
      funext z
      by_cases hz : z ∈ disk
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz]
        symm
        apply dif_neg
        simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,heq]
  rw [hIntegral,hEqInt,← Real.norm_eq_abs]
  have hProd : Integrable (fun z => C₀*(X z*Y z)) μD := (hXL.integrable_mul hYL).const_mul C₀
  calc
    _ ≤ ∫ z, C₀*(X z*Y z) ∂μD := norm_integral_le_of_norm_le hProd hrowDisk
    _ = C₀*(∫ z, X z*Y z ∂μD) := integral_const_mul _ _
    _ ≤ C₀*((eLpNorm X 2 μD).toReal * (eLpNorm Y 2 μD).toReal) :=
      mul_le_mul_of_nonneg_left (nonnegative_holder_real_lp_two μD X Y hXL hYL hx hy) hC₀
    _ ≤ C₀*((B*actualPhysicalTestL2 ν H)*(B*actualPhysicalTestL2 ν W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hXB hYB ENNReal.toReal_nonneg
        (mul_nonneg hB ENNReal.toReal_nonneg)) hC₀
    _ = _ := by dsimp [C]; ring

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

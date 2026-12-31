import KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry
import KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit
import KnotHolonomy.ProofExecution20261113.SpatialCubeNormalizedPrimitiveHasItsActualUniformBound
import KnotHolonomy.ProofExecution20261113.SpatialWeakScalarGradientsHaveTheirActualSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart
import KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore

noncomputable section

open Set Filter MeasureTheory Matrix Manifold
open scoped BigOperators ContDiff Manifold InnerProductSpace ENNReal NNReal _root_.Topology Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Geometry KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket actualAd)
open KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
  (IntrinsicOneFormCoefficients)
open KnotHolonomy.ProofExecution20261113.OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges
  (E₃ capBasis capBall capVolume CapL2 CapL4 ActualCapWeakRow
    actualCapChart actualCapChart_smooth actualCapConnection actualCapCurvature actualRoundCurvatureMass actualSouthPole
    HasActualLocalNativeFourDimensionalGaugeRead the_same_small_physical_curvature_on_the_fixed_native_sphere_has_its_two_inherited_local_gauges)
open KnotHolonomy.ProofExecution20261113.B2818ActualNativeCapOverlapGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

open private originalOverlap_subset_own_chart actualNativeNorthOverlap_closure_compact actualSouth_row_second_terms actualNorthToSouth_measurable actualSouthRead_memLp_naturalOnNorth actualNativeSouthOverlap_closure_compact actualOriginalBand_finite_cover_oscillation OriginalIntegrableWeakSpatialRowOn actualIntegralWeakRow_commutes_with_fixed_real_CLM actualIntegralWeakRow_sub_same_test actualWeakSpatialRow_ae_congr_same_chart actualMatrixProduct_L2_pair_to_L1 actualNativeRechartFirst_is_aemeasurable_on_own_north actualSouthMatrixDirectionalRead actualSouthMatrixDirectionalRead_memLp actualNativeRechartSecond_is_aemeasurable_on_north actualSouthMatrixCovectorHessian_memLp from KnotHolonomy.ProofExecution20261113.B2818NativeAlignedOverlapAnalyticCore
open private ae_pullback from
  KnotHolonomy.ProofExecution20261113.SpatialWeakGradientsPullBackThroughTheirActualSmoothChart
open private entryReCLM entryImCLM entryCLM entryCLM_apply
  su2_norm_le_one norm_matrix_mul_le mulBoundConst mulBoundConst_pos from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
open private su2_inv_eq_star su2_inv_mul_cancel_left su2_mul_inv_self from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge



/-- A named version of the actual selected B2811 cap witnesses. The promised
connection and both derivatives remain on their original volume/cap. -/
structure B2818OriginalCapRead (C : ℝ) (p : S3) (B : IntrinsicOneFormCoefficients) where
  U : E₃ → SU2
  b : Fin 3 → CapL2 V
  db : Fin 3 → Fin 3 → CapL2 V
  b₄ : Fin 3 → CapL4 V
  GU : Fin 3 → CapL2 Matrix2
  HU : Fin 3 → Fin 3 → CapL2 Matrix2
  Umeasurable : Measurable U
  Uintegrable : MemLp (fun x => (U x : Matrix2)) 2 capVolume
  actualFirst : ∀ i, ActualCapWeakRow (fun x => (U x : Matrix2)) (GU i) i
  actualSecond : ∀ i j, ActualCapWeakRow (GU j) (HU i j) i
  actualTransformedFirst : ∀ i j, ActualCapWeakRow (b j) (db i j) i
  sameFourthRepresentatives : ∀ i, (fun x => b₄ i x) =ᵐ[capVolume] fun x => b i x
  originalSignedRows : ∀ᵐ x ∂capVolume, ∀ i,
    GU i x = (U x : Matrix2) * matrixRead (actualCapConnection p B i x) -
      matrixRead (b i x) * (U x : Matrix2)
  originalCurvatureRows : ∀ᵐ x ∂capVolume, ∀ i j,
    db i j x - db j i x + bracket (b i x) (b j x) =
      actualAd (U x) (actualCapCurvature p B i j x)
  actualMass2 : (∑ i : Fin 3, ‖b i‖ ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, ‖db i j‖ ^ 2) ≤
    C ^ 2 * (actualRoundCurvatureMass B).toReal
  actualMass4 : (∑ i : Fin 3, ‖b₄ i‖ ^ 4) ≤
    C ^ 4 * (actualRoundCurvatureMass B).toReal ^ 2

def actualNorthEquatorPoint : E₃ := (2/5:ℝ) • capBasis 0

/-- The same chosen local gauges have their genuine relative unitary representative.
These derivative rows refer to the north coordinates of the same overlap, not the
artificial times or an ambient E4 overlap. -/
def HasItsActualAlignedCapOverlap (K C : ℝ) (B : IntrinsicOneFormCoefficients)
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B) : Prop :=
  let O := originalOverlapDomain north
  let μ := overlapVolume north
  let E := (actualRoundCurvatureMass B).toReal
  ∃ (dH₄ : Fin 3 → Lp Matrix2 4 μ) (dH₂ : Fin 3 → Fin 3 → Lp Matrix2 2 μ)
      (H : E₃ → SU2) (h₀ : SU2),
    (∀ i, (⇑(dH₄ i)) =ᵐ[μ]
      actualRelativeCapFirstRow N.U S.U (fun j x => N.b j x) (fun j x => S.b j x) i) ∧
    (∀ i j, (⇑(dH₂ i j)) =ᵐ[μ]
      actualRelativeCapSecondRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
        (fun k l x => N.db k l x)
        (fun k l x => matrixRead (actualSouth_row_second_terms (fun a z => S.b a z) (fun a b z => S.db a b z) k l x))
        i j) ∧
    (∀ i, OriginalWeakSpatialRowOn O (fun x => (H x : Matrix2)) (⇑(dH₄ i)) i) ∧
    (∀ i j, OriginalWeakSpatialRowOn O (⇑(dH₄ j)) (⇑(dH₂ i j)) i) ∧
    Measurable H ∧
    (H =ᵐ[μ] actualRelativeCapUnitary N.U S.U) ∧
    ContinuousOn H (originalBandDomain north) ∧
    actualNorthEquatorPoint ∈ originalBandDomain north ∧ h₀ = H actualNorthEquatorPoint ∧
    (∑ i : Fin 3, ‖dH₄ i‖ ^ 4) ≤ K ^ 4 * E^2 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ‖dH₂ i j‖ ^ 2) ≤ K^2 * (Real.sqrt E+E)^2 ∧
    (∀ x ∈ originalBandDomain north,
      ‖(↑(H x * h₀⁻¹ : SU2) : Matrix2) - 1‖ ≤ K * (Real.sqrt E+E))

def ExactWholeB2818SameOriginalCapsSupplyTheirActualAlignedOverlap : Prop :=
  ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 < K ∧
    ∀ B : IntrinsicOneFormCoefficients,
      (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) →
      actualRoundCurvatureMass B < ENNReal.ofReal (ε^2) →
      ∃ (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B),
        HasItsActualAlignedCapOverlap K C B N S



private theorem actualOriginalSouthSignedGaugeRow_is_its_current_north_row
    {C : ℝ} {B : IntrinsicOneFormCoefficients} (S : B2818OriginalCapRead C south B)
    (x : E₃) (hx : x ∈ originalOverlapDomain north) (i : Fin 3)
    (hS : ∀ k,
      S.GU k (northToSouth x) =
        (S.U (northToSouth x) : Matrix2) * matrixRead (actualCapConnection south B k (northToSouth x)) -
        matrixRead (S.b k (northToSouth x)) * (S.U (northToSouth x) : Matrix2)) :
    actualSouthMatrixDirectionalRead (fun k z => S.GU k z) i x =
      (S.U (northToSouth x) : Matrix2) * matrixRead (actualCapConnection north B i x) -
      actualSouthMatrixRowOnNorth (fun k z => S.b k z) i x * (S.U (northToSouth x) : Matrix2) := by
  obtain ⟨L,_,hRead,_,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  rw [originalCapConnection_transports_through_actual_transition B x hx i]
  unfold actualSouthMatrixDirectionalRead actualSouthMatrixRowOnNorth actualRechartFirst
  simp only [←hRead,map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hS j,smul_sub,smul_mul_assoc,mul_smul_comm]
  simp only [hRead]

/-- The actual same two local gauges have their original weak transition
derivative with the common original connection canceled. Every gauge and
space here is supplied by the two fixed B2811 reads, not newly chosen. -/
theorem actualSameB2811CapGauges_have_their_signed_relative_first_row
    {C : ℝ} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B) :
    ∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north)
      (fun x => (actualRelativeCapUnitary N.U S.U x : Matrix2))
      (actualRelativeCapFirstRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x) i) i := by
  let O := originalOverlapDomain north
  let P := originalOverlapDomain south
  let μ := overlapVolume north
  let ν := overlapVolume south
  have ho : IsOpen O := originalOverlapDomain_open north
  have hp : IsOpen P := originalOverlapDomain_open south
  have hNsub := originalOverlap_subset_own_chart (Or.inl rfl)
  have hSsub := originalOverlap_subset_own_chart (Or.inr rfl)
  have hμ : μ ≤ capVolume := Measure.restrict_mono_set _ hNsub
  have hν : ν ≤ capVolume := Measure.restrict_mono_set _ hSsub
  have hNrow k : OriginalWeakSpatialRowOn O (fun x => (N.U x : Matrix2)) (⇑(N.GU k)) k :=
    actual_B2811_weak_row_restricts_to_same_physical_subchart ho hNsub (N.actualFirst k)
  have hSrow k : OriginalWeakSpatialRowOn P (fun x => (S.U x : Matrix2)) (⇑(S.GU k)) k :=
    actual_B2811_weak_row_restricts_to_same_physical_subchart hp hSsub (S.actualFirst k)
  have hU : MemLp (fun x => (N.U x : Matrix2)) 2 μ := N.Uintegrable.mono_measure hμ
  have hGUN k : MemLp (⇑(N.GU k)) 2 μ := (Lp.memLp (N.GU k)).mono_measure hμ
  have hW0 : MemLp (fun x => (S.U x : Matrix2)) 2 ν := S.Uintegrable.mono_measure hν
  have hGW0 k : MemLp (⇑(S.GU k)) 2 ν := (Lp.memLp (S.GU k)).mono_measure hν
  have hSMeas : Measurable (fun x => (S.U x : Matrix2)) :=
    continuous_subtype_val.measurable.comp S.Umeasurable
  have hSgu k : Measurable (⇑(S.GU k)) := (Lp.stronglyMeasurable (S.GU k)).measurable
  let W (x : E₃) := (S.U (northToSouth x) : Matrix2)
  let DW := actualSouthMatrixDirectionalRead (fun k x => S.GU k x)
  have hW : MemLp W 2 μ := actualSouthRead_memLp_naturalOnNorth hSMeas 2 (by decide) hW0
  have hDW k : MemLp (DW k) 2 μ :=
    actualSouthMatrixDirectionalRead_memLp 2 (by decide) hSgu hGW0 k
  have hTransport := actualSouthReadOfNativeMatrixWeakJet_has_its_original_north_gradient
    hSMeas hW0 hSgu hGW0 hSrow
  obtain ⟨_,starR,_,_,hStar,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  intro i
  have hStarWeak : OriginalWeakSpatialRowOn O (starR ∘ W) (starR ∘ DW i) i :=
    (actualIntegralWeakRow_commutes_with_fixed_real_CLM starR
      ⟨hW.mono_exponent (by norm_num),(hDW i).mono_exponent (by norm_num),hTransport i⟩).2.2
  have hh := actualNativeE3_weak_matrix_product_keeps_its_ordered_rows ho
    actualNativeNorthOverlap_closure_compact i hU hGUN
      (starR.comp_memLp' hW) (starR.comp_memLp' (hDW i)) hNrow hStarWeak
  apply actualWeakSpatialRow_ae_congr_same_chart _ _ hh
  · exact Eventually.of_forall fun x => by
      change (N.U x : Matrix2) * starR (W x) = ((N.U x * (S.U (northToSouth x))⁻¹ : SU2) : Matrix2)
      rw [hStar,←su2_inv_eq_star (S.U (northToSouth x))]
      rfl
  · have hNorth := ae_mono hμ N.originalSignedRows
    have hSouth0 := ae_mono hν S.originalSignedRows
    have hSouth := ae_pullback actualNorthToSouth_measurable.aemeasurable actual_overlap_chart_map_dominated_by_same_southern_volume hSouth0
    filter_upwards [hNorth,hSouth,ae_restrict_mem ho.measurableSet (μ:=originalLebesgue)] with x hN hS hx
    change N.GU i x * starR (W x) + (N.U x : Matrix2) * starR (DW i x) = _
    simp only [hStar]
    exact actual_B2811_common_cap_connection_cancels_in_relative_row B x i N.U S.U
      (fun k z => N.b k z) (fun k z => S.b k z) (N.GU i x) (DW i x) (hN i)
      (actualOriginalSouthSignedGaugeRow_is_its_current_north_row S x hx i hS)



private def actualB2811AdjointMatrixReadCLM : V →L[ℝ] Matrix2 :=
  Classical.choose
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection

private theorem actualB2811AdjointMatrixReadCLM_apply (v : V) :
    actualB2811AdjointMatrixReadCLM v = matrixRead v :=
  (Classical.choose_spec
    (Classical.choose_spec
      OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection)).1 v

private theorem actualSouthMatrixDirectionalRead_is_original_adjoint_read
    (a : Fin 3 → E₃ → V) (j : Fin 3) :
    actualSouthMatrixDirectionalRead (fun l z => matrixRead (a l z)) j = actualSouthMatrixRowOnNorth a j := by
  funext x
  unfold actualSouthMatrixDirectionalRead actualSouthMatrixRowOnNorth actualRechartFirst
  simp only [←actualB2811AdjointMatrixReadCLM_apply,map_sum,map_smul]

private theorem actualSouthMatrixCovectorHessian_is_original_adjoint_read
    (a : Fin 3 → E₃ → V) (D : Fin 3 → Fin 3 → E₃ → V) (i j : Fin 3) :
    actualSouthMatrixCovectorHessian (fun l z => matrixRead (a l z))
        (fun k l z => matrixRead (D k l z)) i j =
      fun x => matrixRead (actualSouth_row_second_terms a D i j x) := by
  funext x
  unfold actualSouthMatrixCovectorHessian actualSouth_row_second_terms actualRechartFirst actualRechartSecond
  simp only [←actualB2811AdjointMatrixReadCLM_apply,map_sum,map_add,map_smul,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
  rfl

private theorem actualNativeMatrixProduct_memLp_one_factor_bounded
    {p : ℝ≥0∞} {ν : Measure E₃} {f g : E₃ → Matrix2}
    (hf : MemLp f p ν) (hg : AEStronglyMeasurable g ν) (M : ℝ) (_hM : 0 ≤ M)
    (hBound : ∀ᵐ x ∂ν, ‖g x‖ ≤ M) :
    MemLp (f*g) p ν ∧ MemLp (g*f) p ν := by
  constructor
  · exact hf.of_le_mul (c:=mulBoundConst*M) (hf.aestronglyMeasurable.mul hg) (by
      filter_upwards [hBound] with x hx
      calc
        ‖f x*g x‖ ≤ mulBoundConst * ‖f x‖ * ‖g x‖ := norm_matrix_mul_le _ _
        _ ≤ mulBoundConst * ‖f x‖ * M := mul_le_mul_of_nonneg_left hx (mul_nonneg mulBoundConst_pos.le (norm_nonneg _))
        _ = _ := by ring)
  · exact hf.of_le_mul (c:=mulBoundConst*M) (hg.mul hf.aestronglyMeasurable) (by
      filter_upwards [hBound] with x hx
      exact (norm_matrix_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx mulBoundConst_pos.le) (norm_nonneg _)))

private theorem actualSameB2811RelativeGaugeMatrix_is_measurable
    {C : ℝ} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B) :
    Measurable (fun x => (actualRelativeCapUnitary N.U S.U x : Matrix2)) := by
  obtain ⟨_,starR,_,_,hStar,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have nM : Measurable (fun x => (N.U x : Matrix2)) :=
    continuous_subtype_val.measurable.comp N.Umeasurable
  have sM : Measurable (fun x => (S.U (northToSouth x) : Matrix2)) :=
    continuous_subtype_val.measurable.comp (S.Umeasurable.comp actualNorthToSouth_measurable)
  have hEq : (fun x => (actualRelativeCapUnitary N.U S.U x : Matrix2)) =
      (fun x => (N.U x : Matrix2) * starR (S.U (northToSouth x) : Matrix2)) := by
    funext x
    rw [hStar,← su2_inv_eq_star (S.U (northToSouth x))]
    rfl
  rw [hEq]
  exact nM.mul (starR.continuous.measurable.comp sM)

/-- Same actual signed relative weak second derivatives for the B2811 pair.
The matrix Hessian term is the honest rechart of the very same south
transformed connection. The original north/south covector rows are not
replaced by curvature, and no artificial times are identified. -/
theorem actualSameB2811CapGauges_have_their_signed_relative_second_row
    {C : ℝ} {B : IntrinsicOneFormCoefficients}
    (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B) :
    ∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north)
      (actualRelativeCapFirstRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x) j)
      (actualRelativeCapSecondRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
        (fun k l x => N.db k l x)
        (fun k l x => matrixRead (actualSouth_row_second_terms (fun u z => S.b u z) (fun u v z => S.db u v z) k l x))
        i j) i := by
  let O := originalOverlapDomain north
  let P := originalOverlapDomain south
  let μ := overlapVolume north
  let ν := overlapVolume south
  have ho : IsOpen O := originalOverlapDomain_open north
  have hp : IsOpen P := originalOverlapDomain_open south
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeSouthOverlap_closure_compact.measure_lt_top⟩
  let n (k : Fin 3) (x : E₃) := matrixRead (N.b k x)
  let dn (i j : Fin 3) (x : E₃) := matrixRead (N.db i j x)
  let s₀ (k : Fin 3) (x : E₃) := matrixRead (S.b k x)
  let ds₀ (i j : Fin 3) (x : E₃) := matrixRead (S.db i j x)
  let s := actualSouthMatrixDirectionalRead s₀
  let ds := actualSouthMatrixCovectorHessian s₀ ds₀
  have hNsub := originalOverlap_subset_own_chart (Or.inl rfl)
  have hSsub := originalOverlap_subset_own_chart (Or.inr rfl)
  have hμ : μ ≤ capVolume := Measure.restrict_mono_set originalLebesgue hNsub
  have hν : ν ≤ capVolume := Measure.restrict_mono_set originalLebesgue hSsub
  let L := actualB2811AdjointMatrixReadCLM
  have nL k : MemLp (n k) 2 μ := by
    simpa only [L,n,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      L.comp_memLp' ((Lp.memLp (N.b k)).mono_measure hμ)
  have dnL i j : MemLp (dn i j) 2 μ := by
    simpa only [L,dn,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      L.comp_memLp' ((Lp.memLp (N.db i j)).mono_measure hμ)
  have sL₀ k : MemLp (s₀ k) 2 ν := by
    simpa only [L,s₀,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      L.comp_memLp' ((Lp.memLp (S.b k)).mono_measure hν)
  have dsL₀ i j : MemLp (ds₀ i j) 2 ν := by
    simpa only [L,ds₀,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      L.comp_memLp' ((Lp.memLp (S.db i j)).mono_measure hν)
  have sM k : Measurable (s₀ k) := by
    simpa only [s₀,L,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      (L.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (S.b k))).measurable
  have dsM i j : Measurable (ds₀ i j) := by
    simpa only [ds₀,L,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      (L.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (S.db i j))).measurable
  have nW i j : OriginalWeakSpatialRowOn O (n j) (dn i j) i := by
    have h0 := actual_B2811_weak_row_restricts_to_same_physical_subchart ho hNsub (N.actualTransformedFirst i j)
    have ha := ((Lp.memLp (N.b j)).mono_measure hμ).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hd := ((Lp.memLp (N.db i j)).mono_measure hμ).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [L,n,dn,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM L ⟨ha,hd,h0⟩).2.2
  have sW₀ i j : OriginalWeakSpatialRowOn P (s₀ j) (ds₀ i j) i := by
    have h0 := actual_B2811_weak_row_restricts_to_same_physical_subchart hp hSsub (S.actualTransformedFirst i j)
    have ha := ((Lp.memLp (S.b j)).mono_measure hν).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hd := ((Lp.memLp (S.db i j)).mono_measure hν).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [L,s₀,ds₀,Function.comp_def,actualB2811AdjointMatrixReadCLM_apply] using
      (actualIntegralWeakRow_commutes_with_fixed_real_CLM L ⟨ha,hd,h0⟩).2.2
  have sL k : MemLp (s k) 2 μ := actualSouthMatrixDirectionalRead_memLp 2 (by decide) sM sL₀ k
  have dsL i j : MemLp (ds i j) 2 μ := actualSouthMatrixCovectorHessian_memLp sM dsM sL₀ dsL₀ i j
  have sW i j : OriginalWeakSpatialRowOn O (s j) (ds i j) i :=
    actualSouthMatrixCovector_has_its_true_weak_north_hessian sM dsM sL₀ dsL₀ sW₀ i j
  let H (x : E₃) := (actualRelativeCapUnitary N.U S.U x : Matrix2)
  let q := actualRelativeCapFirstRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
  have hHM : AEStronglyMeasurable H μ := (actualSameB2811RelativeGaugeMatrix_is_measurable N S).aestronglyMeasurable
  have hu : ∀ᵐ x ∂μ, ‖H x‖ ≤ 1 := Eventually.of_forall fun x => su2_norm_le_one _
  have hH : MemLp H 2 μ := MemLp.of_bound hHM 1 hu
  have hq (i : Fin 3) : q i = H*s i-n i*H := by
    funext x
    unfold q actualRelativeCapFirstRow
    have he := congrFun (actualSouthMatrixDirectionalRead_is_original_adjoint_read (fun k z => S.b k z) i) x
    change (H x * _ - n i x * H x) = H x * s i x - n i x * H x
    rw [show s i x = actualSouthMatrixRowOnNorth (fun k z => S.b k z) i x from he]
  have qL i : MemLp (q i) 2 μ := by
    rw [hq]
    exact ((actualNativeMatrixProduct_memLp_one_factor_bounded (sL i) hHM 1 zero_le_one hu).2).sub
      (actualNativeMatrixProduct_memLp_one_factor_bounded (nL i) hHM 1 zero_le_one hu).1
  have qW i : OriginalWeakSpatialRowOn O H (q i) i :=
    actualSameB2811CapGauges_have_their_signed_relative_first_row N S i
  intro i j
  have left := actualNativeE3_weak_matrix_product_keeps_its_ordered_rows ho actualNativeNorthOverlap_closure_compact
    i hH qL (sL j) (dsL i j) qW (sW i j)
  have right := actualNativeE3_weak_matrix_product_keeps_its_ordered_rows ho actualNativeNorthOverlap_closure_compact
    i (nL j) (fun k => dnL k j) hH (qL i) (fun k => nW k j) (qW i)
  have left' : OriginalIntegrableWeakSpatialRowOn O (H*s j) (q i*s j+H*ds i j) i :=
    ⟨actualMatrixProduct_L2_pair_to_L1 hH (sL j),
      (actualMatrixProduct_L2_pair_to_L1 (qL i) (sL j)).add (actualMatrixProduct_L2_pair_to_L1 hH (dsL i j)),left⟩
  have right' : OriginalIntegrableWeakSpatialRowOn O (n j*H) (dn i j*H+n j*q i) i :=
    ⟨actualMatrixProduct_L2_pair_to_L1 (nL j) hH,
      (actualMatrixProduct_L2_pair_to_L1 (dnL i j) hH).add (actualMatrixProduct_L2_pair_to_L1 (nL j) (qL i)),right⟩
  have hqEq : ((H*s j)-(n j*H)) = q j := (hq j).symm
  refine actualWeakSpatialRow_ae_congr_same_chart (Eventually.of_forall fun x => congrFun hqEq x) ?_
    (actualIntegralWeakRow_sub_same_test left' right').2.2
  exact Eventually.of_forall fun x => by
    have hs := congrFun (actualSouthMatrixDirectionalRead_is_original_adjoint_read (fun k z => S.b k z) j) x
    have hd := congrFun (actualSouthMatrixCovectorHessian_is_original_adjoint_read
      (fun k z => S.b k z) (fun k l z => S.db k l z) i j) x
    change q i x * s j x + H x * ds i j x - (dn i j x * H x+n j x*q i x) = _
    unfold actualRelativeCapSecondRow
    rw [show s j x = _ from hs,show ds i j x = _ from hd]
    dsimp [H,q,n,dn]
    abel

private theorem original_B2811_named_cap_witness
    (C : ℝ) (p : S3) (B : IntrinsicOneFormCoefficients)
    (h : HasActualLocalNativeFourDimensionalGaugeRead C p B) :
    Nonempty (B2818OriginalCapRead C p B) := by
  obtain ⟨U,b,db,b₄,GU,HU,hU,hUb,hGU,hHU,hdb,hb₄,hSigned,hCurv,h2,h4⟩ := h
  exact ⟨⟨U,b,db,b₄,GU,HU,hU,hUb,hGU,hHU,hdb,hb₄,hSigned,hCurv,h2,h4⟩⟩

private theorem actual_B2811_inputs_for_the_same_native_overlap :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ B : IntrinsicOneFormCoefficients,
        (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (B i)) →
        actualRoundCurvatureMass B < ENNReal.ofReal (ε ^ 2) →
        Nonempty (B2818OriginalCapRead C north B × B2818OriginalCapRead C south B) := by
  obtain ⟨_,ε,C,hε,hC,hChoose⟩ :=
    the_same_small_physical_curvature_on_the_fixed_native_sphere_has_its_two_inherited_local_gauges
  refine ⟨ε,C,hε,hC,?_⟩
  intro B hB hSmall
  obtain ⟨N,S⟩ := hChoose B hB hSmall
  obtain ⟨NN⟩ := original_B2811_named_cap_witness C north B N
  obtain ⟨SS⟩ := original_B2811_named_cap_witness C south B S
  exact ⟨(NN,SS)⟩

theorem actualNorthEquatorPoint_in_its_fixed_physical_band :
    actualNorthEquatorPoint ∈ originalBandDomain north := by
  rw [originalClosedBand_has_its_actual_north_radial_bounds]
  change (28/225:ℝ) ≤ ‖actualNorthEquatorPoint‖^2 ∧ ‖actualNorthEquatorPoint‖^2 ≤ (36/175:ℝ)
  norm_num [actualNorthEquatorPoint,capBasis,EuclideanSpace.basisFun_apply,norm_smul]


local instance b2818LpTwoFact : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance b2818LpFourFact : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩



private theorem actualNativeLp_norm_of_pointwise_domination
    {T U : Type} [NormedAddCommGroup T] [NormedAddCommGroup U]
    {ν : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E₃ → T} {g : E₃ → U}
    (hf : MemLp f p ν) (hg : MemLp g p ν) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ c * ‖g x‖) :
    ‖hf.toLp f‖ ≤ c * ‖hg.toLp g‖ := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable h p
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) he
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht

private theorem actualNativeLp_restrict_norm_le
    {T : Type} [NormedAddCommGroup T] {ν μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hν : ν ≤ μ) (f : Lp T p μ) :
    ‖((Lp.memLp f).mono_measure hν).toLp (⇑f)‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ hν)

private theorem actualNativeLp_add_norm_le
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : E₃ → T} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    ‖(hf.add hg).toLp (f+g)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
  have he : (hf.add hg).toLp (f+g) = hf.toLp f + hg.toLp g := by
    apply Lp.ext
    filter_upwards [(hf.add hg).coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,Lp.coeFn_add (hf.toLp f) (hg.toLp g)]
      with x h₀ h₁ h₂ h₃
    rw [h₀,h₃,Pi.add_apply,Pi.add_apply,h₁,h₂]
  rw [he]
  exact norm_add_le _ _

private theorem actualNativeLp_sub_norm_le
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : E₃ → T} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    ‖(hf.sub hg).toLp (f-g)‖ ≤ ‖hf.toLp f‖ + ‖hg.toLp g‖ := by
  have he : (hf.sub hg).toLp (f-g) = hf.toLp f - hg.toLp g := by
    apply Lp.ext
    filter_upwards [(hf.sub hg).coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,Lp.coeFn_sub (hf.toLp f) (hg.toLp g)]
      with x h₀ h₁ h₂ h₃
    rw [h₀,h₃,Pi.sub_apply,Pi.sub_apply,h₁,h₂]
  rw [he]
  exact norm_sub_le _ _

private theorem actualNativeLp_finsetSum_norm_le
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type} [Countable ι] (s : Finset ι) (f : ι → E₃ → T) (hf : ∀ i, MemLp (f i) p μ)
    (hS : MemLp (∑ i ∈ s, f i) p μ) :
    ‖hS.toLp (∑ i ∈ s, f i)‖ ≤ ∑ i ∈ s, ‖(hf i).toLp (f i)‖ := by
  have he : hS.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) := by
    apply Lp.ext
    filter_upwards [hS.coeFn_toLp,Lp.coeFn_finsetSum s (fun i => (hf i).toLp (f i)),
      ae_all_iff.2 (fun i => (hf i).coeFn_toLp)] with x hx hs hrep
    rw [hx,hs]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hrep i).symm
  rw [he]
  exact norm_sum_le _ _

private theorem actualBoundedSU2_products_have_its_native_Lp_norm
    {ν : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : E₃ → Matrix2}
    (hf : MemLp f p ν) (hg : AEStronglyMeasurable g ν)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1) :
    let incl := actualNativeMatrixProduct_memLp_one_factor_bounded hf hg 1 zero_le_one h
    ‖incl.1.toLp (f*g)‖ ≤ mulBoundConst*‖hf.toLp f‖ ∧
    ‖incl.2.toLp (g*f)‖ ≤ mulBoundConst*‖hf.toLp f‖ := by
  intro incl
  constructor
  · apply actualNativeLp_norm_of_pointwise_domination incl.1 hf mulBoundConst_pos.le
    filter_upwards [h] with x hx
    exact (norm_matrix_mul_le _ _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (mul_nonneg mulBoundConst_pos.le (norm_nonneg _)))
  · apply actualNativeLp_norm_of_pointwise_domination incl.2 hf mulBoundConst_pos.le
    filter_upwards [h] with x hx
    exact (norm_matrix_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx mulBoundConst_pos.le) (norm_nonneg _))

private theorem actualMatrix_L4_products_have_their_true_L2_bound
    {ν : Measure E₃} {f g : E₃ → Matrix2}
    (hf : MemLp f 4 ν) (hg : MemLp g 4 ν) :
    ∃ hp : MemLp (f*g) 2 ν,
      ‖hp.toLp (f*g)‖ ≤ mulBoundConst * ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  let : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
    change ((4:ℝ≥0) : ℝ≥0∞)⁻¹ + ((4:ℝ≥0) : ℝ≥0∞)⁻¹ = ((2:ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num),← ENNReal.coe_inv (by norm_num),← ENNReal.coe_add]
    norm_num⟩
  let v (x : E₃) := ‖f x‖*‖g x‖
  have hV : MemLp v 2 ν := hf.norm.mul hg.norm
  have hDom : ∀ᵐ x ∂ν, ‖(f*g) x‖ ≤ mulBoundConst * ‖v x‖ :=
    Eventually.of_forall fun x => by
      change ‖f x*g x‖ ≤ mulBoundConst * ‖‖f x‖*‖g x‖‖
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc]
      exact norm_matrix_mul_le _ _
  have hG := hV.of_le_mul (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) hDom
  refine ⟨hG,?_⟩
  have hE : eLpNorm v 2 ν ≤ eLpNorm f 4 ν * eLpNorm g 4 ν := by
    have e := eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2) hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
    simpa only [smul_eq_mul,Pi.mul_def,v,eLpNorm_norm _ hf.aestronglyMeasurable,eLpNorm_norm _ hg.aestronglyMeasurable] using e
  have hto : ‖hV.toLp v‖ ≤ ‖hf.toLp f‖*‖hg.toLp g‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hE
  exact (actualNativeLp_norm_of_pointwise_domination hG hV mulBoundConst_pos.le hDom).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hto mulBoundConst_pos.le)



private def actualEntryRealNormControl : ℝ :=
  1 + ∑ a : Fin 2, ∑ b : Fin 2, (‖entryReCLM a b‖+‖entryImCLM a b‖)

private theorem actualEntryRealNormControl_pos : 0 < actualEntryRealNormControl := by
  unfold actualEntryRealNormControl
  positivity

private theorem actualEntryRealNormControl_bounds_both (a b : Fin 2) :
    ‖entryReCLM a b‖ ≤ actualEntryRealNormControl ∧ ‖entryImCLM a b‖ ≤ actualEntryRealNormControl := by
  have h₁ := Finset.single_le_sum (f:=fun b : Fin 2 => ‖entryReCLM a b‖+‖entryImCLM a b‖)
    (fun _ _ => by positivity) (Finset.mem_univ b)
  have h₂ := Finset.single_le_sum (f:=fun a : Fin 2 => ∑ b : Fin 2, (‖entryReCLM a b‖+‖entryImCLM a b‖))
    (fun _ _ => by positivity) (Finset.mem_univ a)
  have h12 : ‖entryReCLM a b‖ + ‖entryImCLM a b‖ ≤
      ∑ x : Fin 2, ∑ y : Fin 2, (‖entryReCLM x y‖+‖entryImCLM x y‖) := h₁.trans h₂
  unfold actualEntryRealNormControl
  exact ⟨by linarith only [h12,(entryImCLM a b).opNorm_nonneg],
    by linarith only [h12,(entryReCLM a b).opNorm_nonneg]⟩

private theorem actualMatrixSobolev_entries_reconstruct_its_local_continuous_read
    (a : E₃) (ha : a ∈ originalOverlapDomain north) :
    ∃ (t K : ℝ), 0 < t ∧ 0 < K ∧ Metric.ball a t ⊆ originalOverlapDomain north ∧
      ∀ (f : Lp Matrix2 2 (overlapVolume north))
        (D : Fin 3 → Lp Matrix2 2 (overlapVolume north))
        (Q : Fin 3 → Fin 3 → Lp Matrix2 2 (overlapVolume north)),
        (∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑f) (⇑(D i)) i) →
        (∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑(D j)) (⇑(Q i j)) i) →
        ∃ g : E₃ → Matrix2, Measurable g ∧ ContinuousOn g (Metric.ball a t) ∧
          (g =ᵐ[originalLebesgue.restrict (Metric.ball a t)] ⇑f) ∧
          ∀ x ∈ Metric.ball a t, ∀ y ∈ Metric.ball a t,
            ‖g x-g y‖ ≤ K*((∑ i : Fin 3, ‖D i‖)+(∑ i : Fin 3, ‖Q i i‖)) := by
  obtain ⟨t,K,ht,hK,hSub,hScal⟩ := actualWeakNativeH2_has_its_continuous_coefficient_on_each_physical_cube a ha
  let W := Metric.ball a t
  let μ := overlapVolume north
  let ν := originalLebesgue.restrict W
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  let B := actualEntryRealNormControl
  have hB : 0 < B := actualEntryRealNormControl_pos
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨t,2*K*B,ht,by positivity,hSub,?_⟩
  intro f D Q hD hQ
  let val := (∑ i : Fin 3, ‖D i‖)+(∑ i : Fin 3, ‖Q i i‖)
  have read (L : Matrix2 →L[ℝ] ℝ) (hL : ‖L‖ ≤ B) :
      ∃ g : E₃ → ℝ, Measurable g ∧ ContinuousOn g W ∧
        (g =ᵐ[ν] L ∘ ⇑f) ∧ ∀ x ∈ W, ∀ y ∈ W, ‖g x-g y‖ ≤ (K*B)*val := by
    let p (v : Lp Matrix2 2 μ) : Lp ℝ 2 μ := (L.comp_memLp' (Lp.memLp v)).toLp (L ∘ ⇑v)
    have pRep (v : Lp Matrix2 2 μ) : (⇑(p v)) =ᵐ[μ] L ∘ ⇑v := MemLp.coeFn_toLp _
    have pNorm (v : Lp Matrix2 2 μ) : ‖p v‖ ≤ B*‖v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [pRep v] with x hx
      change ‖p v x‖ ≤ B*‖v x‖
      rw [hx]
      exact (L.le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have Dp i : OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑(p f)) (⇑(p (D i))) i :=
      actualWeakSpatialRow_ae_congr_same_chart (pRep f).symm (pRep (D i)).symm
        ((actualIntegralWeakRow_commutes_with_fixed_real_CLM L
          ⟨(Lp.memLp f).mono_exponent (by norm_num),(Lp.memLp (D i)).mono_exponent (by norm_num),hD i⟩).2.2)
    have Qp i j : OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑(p (D j))) (⇑(p (Q i j))) i :=
      actualWeakSpatialRow_ae_congr_same_chart (pRep (D j)).symm (pRep (Q i j)).symm
        ((actualIntegralWeakRow_commutes_with_fixed_real_CLM L
          ⟨(Lp.memLp (D j)).mono_exponent (by norm_num),(Lp.memLp (Q i j)).mono_exponent (by norm_num),hQ i j⟩).2.2)
    obtain ⟨g,hm,hc,he,ho⟩ := hScal (p f) (fun i => p (D i)) (fun i j => p (Q i j)) Dp Qp
    have hν : ν ≤ μ := Measure.restrict_mono_set originalLebesgue hSub
    refine ⟨g,hm,hc,he.trans (ae_mono hν (pRep f)),?_⟩
    intro x hx y hy
    have hSumD : (∑ i : Fin 3, ‖p (D i)‖) ≤ B * (∑ i : Fin 3, ‖D i‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => pNorm (D i))
    have hSumQ : (∑ i : Fin 3, ‖p (Q i i)‖) ≤ B * (∑ i : Fin 3, ‖Q i i‖) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => pNorm (Q i i))
    calc
      ‖g x - g y‖ ≤ K * ((∑ i : Fin 3, ‖p (D i)‖) + (∑ i : Fin 3, ‖p (Q i i)‖)) := ho x hx y hy
      _ ≤ K * (B * (∑ i : Fin 3, ‖D i‖) + B * (∑ i : Fin 3, ‖Q i i‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hSumD hSumQ) hK.le
      _ = (K * B) * val := by dsimp [val]; ring
  choose R hRm hRc hRae hRo using fun i j : Fin 2 =>
    read (entryReCLM i j) (actualEntryRealNormControl_bounds_both i j).1
  choose I hIm hIc hIae hIo using fun i j : Fin 2 =>
    read (entryImCLM i j) (actualEntryRealNormControl_bounds_both i j).2
  let g (x : E₃) (i j : Fin 2) : ℂ := (R i j x : ℂ)+ Complex.I * (I i j x : ℂ)
  have rg (x : E₃) (i j : Fin 2) : (g x i j).re = R i j x := by simp [g,Complex.mul_re]
  have ig (x : E₃) (i j : Fin 2) : (g x i j).im = I i j x := by simp [g,Complex.mul_im]
  have hgm : Measurable g := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (Complex.continuous_ofReal.measurable.comp (hRm i j)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hIm i j)))
  have hgc : ContinuousOn g W := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (Complex.continuous_ofReal.comp_continuousOn (hRc i j)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hIc i j)))
  refine ⟨g,hgm,hgc,?_,?_⟩
  · filter_upwards [ae_all_iff.2 (fun i : Fin 2 => ae_all_iff.2 (hRae i)),
      ae_all_iff.2 (fun i : Fin 2 => ae_all_iff.2 (hIae i))] with x hr hi
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · rw [rg]
      exact hr i j
    · rw [ig]
      exact hi i j
  · intro x hx y hy
    apply (Matrix.norm_le_iff (by positivity : 0 ≤ 2*K*B*val)).2
    intro i j
    change ‖g x i j-g y i j‖ ≤ _
    calc
      _ ≤ ‖(g x i j-g y i j).re‖ + ‖(g x i j-g y i j).im‖ := Complex.norm_le_abs_re_add_abs_im _
      _ = ‖R i j x-R i j y‖+‖I i j x-I i j y‖ := by rw [Complex.sub_re,Complex.sub_im,rg,rg,ig,ig]
      _ ≤ (K*B)*val+(K*B)*val := add_le_add (hRo i j x hx y hy) (hIo i j x hx y hy)
      _ = _ := by ring

private theorem actualContinuousOn_ae_closed_has_every_original_local_value
    {T : Type} [TopologicalSpace T] {A : Set E₃} {K : Set T} {g : E₃ → T}
    (hA : IsOpen A) (hK : IsClosed K) (hg : ContinuousOn g A)
    (hae : ∀ᵐ x ∂(originalLebesgue.restrict A), g x ∈ K) :
    MapsTo g A K := by
  intro x hx
  by_contra hOut
  let U := A ∩ g ⁻¹' Kᶜ
  have hU : IsOpen U := hg.isOpen_inter_preimage hA hK.isOpen_compl
  have hxU : x ∈ U := ⟨hx,hOut⟩
  obtain ⟨r,hr,hBU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hBA : Metric.ball x r ⊆ A := hBU.trans Set.inter_subset_left
  have hN : (originalLebesgue.restrict A) (Metric.ball x r) = 0 := by
    have he := ae_iff.1 hae
    apply le_antisymm _ bot_le
    calc
      _ ≤ (originalLebesgue.restrict A) {y | g y ∉ K} :=
        measure_mono (fun y hy => (hBU hy).2)
      _ = 0 := he
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,Set.inter_eq_left.2 hBA] at hN
  exact (Metric.measure_ball_pos originalLebesgue x hr).ne' hN



private theorem actualRealThreeSlotMass_bounds_its_individual_powers
    (x z : Fin 3 → ℝ) (y : Fin 3 → Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i j, 0 ≤ y i j) (hz : ∀ i, 0 ≤ z i)
    {η : ℝ} (hη : 0 ≤ η)
    (h2 : ((∑ i : Fin 3, (x i) ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, (y i j) ^ 2)) ≤ η ^ 2)
    (h4 : (∑ i : Fin 3, (z i) ^ 4) ≤ η ^ 4) :
    (∀ i, x i ≤ η) ∧ (∀ i j, y i j ≤ η) ∧ (∀ i, z i ≤ η) := by
  have xSum : 0 ≤ (∑ i : Fin 3, (x i) ^ 2) := Finset.sum_nonneg fun i _ => pow_nonneg (hx i) 2
  have ySum (i : Fin 3) : 0 ≤ (∑ j : Fin 3, (y i j) ^ 2) :=
    Finset.sum_nonneg fun j _ => pow_nonneg (hy i j) 2
  have yAll : 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, (y i j) ^ 2) :=
    Finset.sum_nonneg fun i _ => ySum i
  refine ⟨?_,?_,?_⟩
  · intro i
    apply (sq_le_sq₀ (hx i) hη).1
    have hOne : (x i)^2 ≤ ∑ k : Fin 3, (x k)^2 :=
      Finset.single_le_sum (f := fun k : Fin 3 => (x k)^2)
        (fun k _ => pow_nonneg (hx k) 2) (Finset.mem_univ i)
    exact hOne.trans ((le_add_of_nonneg_right yAll).trans h2)
  · intro i j
    apply (sq_le_sq₀ (hy i j) hη).1
    have hOne : (y i j)^2 ≤ ∑ k : Fin 3, (y i k)^2 :=
      Finset.single_le_sum (f := fun k : Fin 3 => (y i k)^2)
        (fun k _ => pow_nonneg (hy i k) 2) (Finset.mem_univ j)
    have hRow : (∑ k : Fin 3, (y i k)^2) ≤ ∑ l : Fin 3, ∑ k : Fin 3, (y l k)^2 :=
      Finset.single_le_sum (f := fun l : Fin 3 => ∑ k : Fin 3, (y l k)^2)
        (fun k _ => ySum k) (Finset.mem_univ i)
    exact hOne.trans (hRow.trans ((le_add_of_nonneg_left xSum).trans h2))
  · intro i
    apply (pow_le_pow_iff_left₀ (hz i) hη (by norm_num : 4 ≠ 0)).1
    have hOne : (z i)^4 ≤ ∑ k : Fin 3, (z k)^4 :=
      Finset.single_le_sum (f := fun k : Fin 3 => (z k)^4)
        (fun k _ => pow_nonneg (hz k) 4) (Finset.mem_univ i)
    exact hOne.trans h4

private theorem actualB2811_cap_mass_controls_each_real_physical_slot
    {C : ℝ} (hC : 0 ≤ C) {p : S3} {B : IntrinsicOneFormCoefficients}
    (G : B2818OriginalCapRead C p B) :
    let e := (actualRoundCurvatureMass B).toReal
    let η := C * Real.sqrt e
    (∀ i, ‖G.b i‖ ≤ η) ∧ (∀ i j, ‖G.db i j‖ ≤ η) ∧ (∀ i, ‖G.b₄ i‖ ≤ η) := by
  intro e η
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hη : 0 ≤ η := mul_nonneg hC (Real.sqrt_nonneg e)
  have hEtaSq : η ^ 2 = C ^ 2 * e := by
    simp only [η,mul_pow,Real.sq_sqrt he]
  have hEtaFour : η ^ 4 = C ^ 4 * e ^ 2 := by
    calc
      _ = (η ^ 2) ^ 2 := by ring
      _ = _ := by rw [hEtaSq]; ring
  exact actualRealThreeSlotMass_bounds_its_individual_powers (fun i => ‖G.b i‖)
    (fun i => ‖G.b₄ i‖) (fun i j => ‖G.db i j‖)
    (fun i => norm_nonneg (G.b i)) (fun i j => norm_nonneg (G.db i j))
    (fun i => norm_nonneg (G.b₄ i)) hη
    (hEtaSq.symm ▸ G.actualMass2) (hEtaFour.symm ▸ G.actualMass4)


private theorem actualSameSouthRead_Lp_native_norm_factor
    {T : Type} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (p : ℕ) (hp : p=2 ∨ p=4) [Fact (1 ≤ (p:ℝ≥0∞))]
    {f : E₃ → T} (hfM : Measurable f) (hf : MemLp f p (overlapVolume south)) :
    let h₀ := actualSouthRead_memLp_naturalOnNorth hfM p (by rcases hp with rfl | rfl <;> decide) hf
    ‖h₀.toLp (f ∘ northToSouth)‖ ≤ 12*‖hf.toLp f‖ := by
  intro h₀
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> decide
  have he : ‖h₀.toLp (f ∘ northToSouth)‖ ^ p ≤ 125*‖hf.toLp f‖^p :=
    actualSouthRead_Lp_moment_on_original_north_bound hfM p hp0 hf
  have h12 : (125:ℝ) ≤ 12^p := by rcases hp with rfl | rfl <;> norm_num
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ 12*‖hf.toLp f‖) hp0).1
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right h12 (by positivity))

private theorem actualMatrixRead_Lp_norm_by_its_fixed_original_real_read
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure E₃} {f : E₃ → V} (hf : MemLp f p ν) :
    ∃ H : MemLp (fun x => matrixRead (f x)) p ν,
      ‖H.toLp (fun x => matrixRead (f x))‖ ≤ ‖actualB2811AdjointMatrixReadCLM‖ * ‖hf.toLp f‖ := by
  let L := actualB2811AdjointMatrixReadCLM
  have hM : MemLp (fun x => matrixRead (f x)) p ν := by
    have hEq : (fun x => matrixRead (f x)) = L ∘ f :=
      funext fun x => (actualB2811AdjointMatrixReadCLM_apply (f x)).symm
    rw [hEq]
    exact L.comp_memLp' hf
  refine ⟨hM, actualNativeLp_norm_of_pointwise_domination hM hf actualB2811AdjointMatrixReadCLM.opNorm_nonneg ?_⟩
  exact Eventually.of_forall fun x => by
    rw [←actualB2811AdjointMatrixReadCLM_apply]
    exact L.le_opNorm _

private theorem actualBoundedRechartScalarMultiplier_Lp_keeps_scaled_norm
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E₃ → T} {a : E₃ → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (hf : MemLp f p (overlapVolume north))
    (ha : AEStronglyMeasurable a (overlapVolume north))
    (hB : ∀ x ∈ originalOverlapDomain north, |a x| ≤ M) :
    ∃ h : MemLp (fun x => a x • f x) p (overlapVolume north),
      ‖h.toLp (fun x => a x • f x)‖ ≤ M * ‖hf.toLp f‖ := by
  have hd : ∀ᵐ x ∂(overlapVolume north), ‖a x • f x‖ ≤ M * ‖f x‖ := by
    filter_upwards [ae_restrict_mem (originalOverlapDomain_open north).measurableSet (μ:=originalLebesgue)] with x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
  have h := hf.of_le_mul (ha.smul hf.aestronglyMeasurable) hd
  exact ⟨h,actualNativeLp_norm_of_pointwise_domination h hf hM hd⟩



private def ActualNormedNativeSlot {T : Type} [NormedAddCommGroup T]
    (μ : Measure E₃) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E₃ → T) (R : ℝ) : Prop :=
  ∃ h : MemLp f p μ, ‖h.toLp f‖ ≤ R

-- Numeral and natural-cast expressions in ENNReal specify the same actual Lp slot.
private theorem actualNativeSlot_congr_exponent
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {f : E₃ → T} {R : ℝ}
    (hpq : p = q) (h : ActualNormedNativeSlot μ p f R) :
    ActualNormedNativeSlot μ q f R := by
  subst q
  exact h

private theorem actualNativeSlot_mono
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : E₃ → T} {R S : ℝ} (h : ActualNormedNativeSlot μ p f R) (hr : R ≤ S) :
    ActualNormedNativeSlot μ p f S := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.trans hr⟩

private theorem actualNativeSlot_add
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : E₃ → T} {R S : ℝ} (hf : ActualNormedNativeSlot μ p f R) (hg : ActualNormedNativeSlot μ p g S) :
    ActualNormedNativeSlot μ p (f+g) (R+S) := by
  obtain ⟨mf,hf⟩ := hf
  obtain ⟨mg,hg⟩ := hg
  exact ⟨mf.add mg,(actualNativeLp_add_norm_le mf mg).trans (add_le_add hf hg)⟩

private theorem actualNativeSlot_sub
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : E₃ → T} {R S : ℝ} (hf : ActualNormedNativeSlot μ p f R) (hg : ActualNormedNativeSlot μ p g S) :
    ActualNormedNativeSlot μ p (f-g) (R+S) := by
  obtain ⟨mf,hf⟩ := hf
  obtain ⟨mg,hg⟩ := hg
  exact ⟨mf.sub mg,(actualNativeLp_sub_norm_le mf mg).trans (add_le_add hf hg)⟩

private theorem actualNativeSlot_three_read_sum
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Fin 3 → E₃ → T} {R : ℝ} (h : ∀ i, ActualNormedNativeSlot μ p (f i) R) :
    ActualNormedNativeSlot μ p (∑ i : Fin 3, f i) (3*R) := by
  choose m h using h
  have mSum := memLp_finsetSum' Finset.univ (fun i _ => m i)
  refine ⟨mSum, (actualNativeLp_finsetSum_norm_le Finset.univ f m mSum).trans ?_⟩
  have hh := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => h i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,nsmul_eq_mul] using hh

private theorem actualNativeSlot_transport_real_coeff
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E₃ → T} {a : E₃ → ℝ} {R M : ℝ} (hM : 0 ≤ M)
    (hf : ActualNormedNativeSlot (overlapVolume north) p f R)
    (ha : AEStronglyMeasurable a (overlapVolume north))
    (hB : ∀ x ∈ originalOverlapDomain north, |a x| ≤ M) :
    ActualNormedNativeSlot (overlapVolume north) p (fun x => a x • f x) (M*R) := by
  obtain ⟨hf,hfN⟩ := hf
  obtain ⟨h,hh⟩ := actualBoundedRechartScalarMultiplier_Lp_keeps_scaled_norm M hM hf ha hB
  exact ⟨h,hh.trans (mul_le_mul_of_nonneg_left hfN hM)⟩

private theorem actualSouthSlot_transport_Lp_second_or_fourth
    {T : Type} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (p : ℕ) (hp : p=2 ∨ p=4) [Fact (1 ≤ (p:ℝ≥0∞))] {f : E₃ → T} (hfM : Measurable f)
    {R : ℝ} (hf : ActualNormedNativeSlot (overlapVolume south) p f R) :
    ActualNormedNativeSlot (overlapVolume north) p (f ∘ northToSouth) (12*R) := by
  obtain ⟨m,hm⟩ := hf
  exact ⟨actualSouthRead_memLp_naturalOnNorth hfM p (by rcases hp with rfl | rfl <;> decide) m,
    (actualSameSouthRead_Lp_native_norm_factor p hp hfM m).trans (mul_le_mul_of_nonneg_left hm (by norm_num))⟩

private theorem actualSouthMatrixDirectionalSlot_capBound
    (p : ℕ) (hp : p=2 ∨ p=4) [Fact (1 ≤ (p:ℝ≥0∞))]
    {f : Fin 3 → E₃ → Matrix2} (hm : ∀ j, Measurable (f j))
    {R M : ℝ} (hM : 1 ≤ M)
    (hF : ∀ x ∈ originalOverlapDomain north, ∀ i j, |actualRechartFirst i j x| ≤ M)
    (hf : ∀ j, ActualNormedNativeSlot (overlapVolume south) p (f j) R)
    (i : Fin 3) :
    ActualNormedNativeSlot (overlapVolume north) p (actualSouthMatrixDirectionalRead f i) (36*M*R) := by
  have e : actualSouthMatrixDirectionalRead f i =
      ∑ j : Fin 3, fun x => actualRechartFirst i j x • f j (northToSouth x) := by
    funext x; simp only [actualSouthMatrixDirectionalRead,Finset.sum_apply]
  rw [e]
  have hh := actualNativeSlot_three_read_sum (fun j =>
    actualNativeSlot_transport_real_coeff (show 0 ≤ M by linarith)
      (actualSouthSlot_transport_Lp_second_or_fourth p hp (hm j) (hf j))
      (actualNativeRechartFirst_is_aemeasurable_on_own_north i j).aestronglyMeasurable
      (fun x hx => hF x hx i j))
  exact actualNativeSlot_mono hh (by ring_nf; exact le_rfl)

private theorem actualSouthMatrixHessianSlot_capBound
    {a : Fin 3 → E₃ → Matrix2} {d : Fin 3 → Fin 3 → E₃ → Matrix2}
    (haM : ∀ j, Measurable (a j)) (hdM : ∀ i j, Measurable (d i j))
    {R M : ℝ} (hM : 1 ≤ M)
    (hF : ∀ x ∈ originalOverlapDomain north, ∀ i j, |actualRechartFirst i j x| ≤ M)
    (hQ : ∀ x ∈ originalOverlapDomain north, ∀ i j k, |actualRechartSecond i j k x| ≤ M)
    (ha : ∀ j, ActualNormedNativeSlot (overlapVolume south) 2 (a j) R)
    (hd : ∀ i j, ActualNormedNativeSlot (overlapVolume south) 2 (d i j) R)
    (i j : Fin 3) :
    ActualNormedNativeSlot (overlapVolume north) 2 (actualSouthMatrixCovectorHessian a d i j)
      ((36*M+108*M^2)*R) := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ ((2:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  have hM₀ : 0 ≤ M := by linarith
  let u (l : Fin 3) (x : E₃) := actualRechartSecond i j l x • a l (northToSouth x)
  let w (l : Fin 3) (x : E₃) := actualRechartFirst j l x •
    actualSouthMatrixDirectionalRead (fun k => d k l) i x
  have hA (l : Fin 3) : ActualNormedNativeSlot (overlapVolume north) 2 (u l) (M*(12*R)) :=
    actualNativeSlot_transport_real_coeff hM₀
      (actualSouthSlot_transport_Lp_second_or_fourth 2 (Or.inl rfl) (haM l) (ha l))
      (actualNativeRechartSecond_is_aemeasurable_on_north i j l)
      (fun x hx => hQ x hx i j l)
  have hD (l : Fin 3) : ActualNormedNativeSlot (overlapVolume north) 2 (w l) (M*(36*M*R)) :=
    actualNativeSlot_transport_real_coeff hM₀
      (actualSouthMatrixDirectionalSlot_capBound 2 (Or.inl rfl) (fun k => hdM k l)
        hM hF (fun k => hd k l) i)
      (actualNativeRechartFirst_is_aemeasurable_on_own_north j l).aestronglyMeasurable
      (fun x hx => hF x hx j l)
  have Q := actualNativeSlot_three_read_sum (fun l => actualNativeSlot_add (hA l) (hD l))
  have he : actualSouthMatrixCovectorHessian a d i j = ∑ l : Fin 3, (u l + w l) := by
    funext x
    simp only [u,w,actualSouthMatrixCovectorHessian,Finset.sum_apply,Pi.add_apply,
      actualSouthMatrixDirectionalRead]
  rw [he]
  convert Q using 1; ring



private theorem actualNormedNativeSlot_ae_congr
    {T : Type} [NormedAddCommGroup T] {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : E₃ → T} {R : ℝ} (he : f =ᵐ[μ] g) (h : ActualNormedNativeSlot μ p f R) :
    ActualNormedNativeSlot μ p g R := by
  obtain ⟨mf,hm⟩ := h
  let mg := (memLp_congr_ae he).mp mf
  have hEq : mf.toLp f = mg.toLp g :=
    Lp.ext (mf.coeFn_toLp.trans (he.trans mg.coeFn_toLp.symm))
  exact ⟨mg,hEq ▸ hm⟩

private theorem actualOriginalRead_slot_bound_under_restriction
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure E₃} (hν : ν ≤ capVolume)
    (u : Lp V p capVolume) {R : ℝ} (hR : ‖u‖ ≤ R) :
    ActualNormedNativeSlot ν p (fun x => matrixRead (u x)) (‖actualB2811AdjointMatrixReadCLM‖*R) := by
  obtain ⟨m,hm⟩ := actualMatrixRead_Lp_norm_by_its_fixed_original_real_read ((Lp.memLp u).mono_measure hν)
  have he := (actualNativeLp_restrict_norm_le hν u).trans hR
  exact ⟨m,hm.trans (mul_le_mul_of_nonneg_left he actualB2811AdjointMatrixReadCLM.opNorm_nonneg)⟩

private theorem actualNativeSlot_H_products
    {μ : Measure E₃} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f H : E₃ → Matrix2} {R : ℝ} (hf : ActualNormedNativeSlot μ p f R)
    (hHM : AEStronglyMeasurable H μ) (hH : ∀ᵐ x ∂μ, ‖H x‖ ≤ 1) :
    ActualNormedNativeSlot μ p (f*H) (mulBoundConst*R) ∧
    ActualNormedNativeSlot μ p (H*f) (mulBoundConst*R) := by
  obtain ⟨mf,hm⟩ := hf
  have incl := actualNativeMatrixProduct_memLp_one_factor_bounded mf hHM 1 zero_le_one hH
  have h := actualBoundedSU2_products_have_its_native_Lp_norm mf hHM hH
  exact ⟨⟨incl.1,h.1.trans (mul_le_mul_of_nonneg_left hm mulBoundConst_pos.le)⟩,
    ⟨incl.2,h.2.trans (mul_le_mul_of_nonneg_left hm mulBoundConst_pos.le)⟩⟩

private theorem actualNativeSlot_quartic_pair
    {μ : Measure E₃} {f g : E₃ → Matrix2} {R S : ℝ} (hR : 0 ≤ R)
    (hf : ActualNormedNativeSlot μ 4 f R) (hg : ActualNormedNativeSlot μ 4 g S) :
    ActualNormedNativeSlot μ 2 (f*g) (mulBoundConst*R*S) := by
  obtain ⟨mf,hm⟩ := hf
  obtain ⟨mg,hg⟩ := hg
  obtain ⟨M,hM⟩ := actualMatrix_L4_products_have_their_true_L2_bound mf mg
  refine ⟨M,hM.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm mulBoundConst_pos.le) hg
    (norm_nonneg _) (mul_nonneg mulBoundConst_pos.le hR)

/-- Both actual B2811 H¹/L⁴ mass estimates are retained: the relative first
jet is small in L² and L⁴, and its full ordered second jet is small in L².
The N/S original curvature mass is the same single physical number. -/
private theorem actualSameB2811Pair_quantitative_relative_ordered_rows
    (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : IntrinsicOneFormCoefficients)
      (N : B2818OriginalCapRead C north B) (S : B2818OriginalCapRead C south B),
      let e := (actualRoundCurvatureMass B).toReal
      let μ := overlapVolume north
      let q := actualRelativeCapFirstRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
      let R := actualRelativeCapSecondRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
        (fun k l x => N.db k l x)
        (fun k l x => matrixRead (actualSouth_row_second_terms (fun u z => S.b u z) (fun u v z => S.db u v z) k l x))
      (∀ i, ActualNormedNativeSlot μ 2 (q i) (K*Real.sqrt e)) ∧
      (∀ i, ActualNormedNativeSlot μ 4 (q i) (K*Real.sqrt e)) ∧
      (∀ i j, ActualNormedNativeSlot μ 2 (R i j) (K*(Real.sqrt e+e))) := by
  obtain ⟨M,hM,hΨ,hΨ₂⟩ := the_actual_cap_rechart_has_bounded_first_and_second_ordered_rows
  let A := ‖actualB2811AdjointMatrixReadCLM‖*C
  let L := mulBoundConst
  let b := 36*M*A
  let d := (36*M+108*M^2)*A
  let qC := L*b+L*A
  let K := 1+qC+L*d+L*A+L*qC*b+L*A*qC
  have hM0 : 0 ≤ M := by linarith
  have hA : 0 ≤ A := mul_nonneg actualB2811AdjointMatrixReadCLM.opNorm_nonneg hC.le
  have hL : 0 < L := mulBoundConst_pos
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hqC : 0 ≤ qC := by dsimp [qC]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro B N S e μ q R
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hs : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  let n (k : Fin 3) (x : E₃) := matrixRead (N.b k x)
  let dn (i j : Fin 3) (x : E₃) := matrixRead (N.db i j x)
  let s₀ (k : Fin 3) (x : E₃) := matrixRead (S.b k x)
  let ds₀ (i j : Fin 3) (x : E₃) := matrixRead (S.db i j x)
  let s := actualSouthMatrixDirectionalRead s₀
  let ds := actualSouthMatrixCovectorHessian s₀ ds₀
  let H (x : E₃) := (actualRelativeCapUnitary N.U S.U x : Matrix2)
  have hμ : μ ≤ capVolume := Measure.restrict_mono_set originalLebesgue (originalOverlap_subset_own_chart (Or.inl rfl))
  have hν : overlapVolume south ≤ capVolume := Measure.restrict_mono_set originalLebesgue
    (originalOverlap_subset_own_chart (Or.inr rfl))
  obtain ⟨hN2,hND,hN4⟩ := actualB2811_cap_mass_controls_each_real_physical_slot hC.le N
  obtain ⟨hS2,hSD,hS4⟩ := actualB2811_cap_mass_controls_each_real_physical_slot hC.le S
  have n2 i : ActualNormedNativeSlot μ 2 (n i) (A*Real.sqrt e) := by
    simpa only [A,mul_assoc,n] using actualOriginalRead_slot_bound_under_restriction hμ (N.b i) (hN2 i)
  have nd i j : ActualNormedNativeSlot μ 2 (dn i j) (A*Real.sqrt e) := by
    simpa only [A,mul_assoc,dn] using actualOriginalRead_slot_bound_under_restriction hμ (N.db i j) (hND i j)
  have n4 i : ActualNormedNativeSlot μ 4 (n i) (A*Real.sqrt e) := by
    have h := actualOriginalRead_slot_bound_under_restriction hμ (N.b₄ i) (hN4 i)
    have heq0 : (fun x => N.b₄ i x) =ᵐ[μ] fun x => N.b i x :=
      ae_mono hμ (N.sameFourthRepresentatives i)
    have heq : (fun x => matrixRead (N.b₄ i x)) =ᵐ[μ] n i := by
      filter_upwards [heq0] with x hx
      exact congrArg matrixRead hx
    simpa only [A,mul_assoc] using actualNormedNativeSlot_ae_congr heq h
  have s2₀ i : ActualNormedNativeSlot (overlapVolume south) 2 (s₀ i) (A*Real.sqrt e) := by
    simpa only [A,mul_assoc,s₀] using actualOriginalRead_slot_bound_under_restriction hν (S.b i) (hS2 i)
  have sd₀ i j : ActualNormedNativeSlot (overlapVolume south) 2 (ds₀ i j) (A*Real.sqrt e) := by
    simpa only [A,mul_assoc,ds₀] using actualOriginalRead_slot_bound_under_restriction hν (S.db i j) (hSD i j)
  have s4₀ i : ActualNormedNativeSlot (overlapVolume south) 4 (s₀ i) (A*Real.sqrt e) := by
    have h := actualOriginalRead_slot_bound_under_restriction hν (S.b₄ i) (hS4 i)
    have heq0 : (fun x => S.b₄ i x) =ᵐ[overlapVolume south] fun x => S.b i x :=
      ae_mono hν (S.sameFourthRepresentatives i)
    have heq : (fun x => matrixRead (S.b₄ i x)) =ᵐ[overlapVolume south] s₀ i := by
      filter_upwards [heq0] with x hx
      exact congrArg matrixRead hx
    simpa only [A,mul_assoc] using actualNormedNativeSlot_ae_congr heq h
  have s₀M i : Measurable (s₀ i) := by
    simpa only [s₀,actualB2811AdjointMatrixReadCLM_apply] using
      (actualB2811AdjointMatrixReadCLM.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (S.b i))).measurable
  have ds₀M i j : Measurable (ds₀ i j) := by
    simpa only [ds₀,actualB2811AdjointMatrixReadCLM_apply] using
      (actualB2811AdjointMatrixReadCLM.continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable (S.db i j))).measurable
  let : Fact (1 ≤ ((2:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ ((4:ℕ):ℝ≥0∞)) := ⟨by norm_num⟩
  have s2 i : ActualNormedNativeSlot μ 2 (s i) (b*Real.sqrt e) := by
    have h := actualSouthMatrixDirectionalSlot_capBound 2 (Or.inl rfl) s₀M hM hΨ s2₀ i
    have hn : ((2:ℕ):ℝ≥0∞) = (2:ℝ≥0∞) := by norm_num
    exact (by simpa only [μ,s,b,mul_assoc] using actualNativeSlot_congr_exponent hn h)
  have s4 i : ActualNormedNativeSlot μ 4 (s i) (b*Real.sqrt e) := by
    have h := actualSouthMatrixDirectionalSlot_capBound 4 (Or.inr rfl) s₀M hM hΨ s4₀ i
    have hn : ((4:ℕ):ℝ≥0∞) = (4:ℝ≥0∞) := by norm_num
    exact (by simpa only [μ,s,b,mul_assoc] using actualNativeSlot_congr_exponent hn h)
  have sd i j : ActualNormedNativeSlot μ 2 (ds i j) (d*Real.sqrt e) := by
    simpa only [ds,d,mul_assoc] using
      actualSouthMatrixHessianSlot_capBound s₀M ds₀M hM hΨ hΨ₂ s2₀ sd₀ i j
  have hHM : AEStronglyMeasurable H μ :=
    (actualSameB2811RelativeGaugeMatrix_is_measurable N S).aestronglyMeasurable
  have hH : ∀ᵐ x ∂μ, ‖H x‖ ≤ 1 := Eventually.of_forall fun x => su2_norm_le_one _
  have qEq i : q i = H*s i-n i*H := by
    funext x
    have hs := congrFun (actualSouthMatrixDirectionalRead_is_original_adjoint_read (fun k z => S.b k z) i) x
    change H x * actualSouthMatrixRowOnNorth (fun k z => S.b k z) i x - n i x*H x =
      H x*s i x-n i x*H x
    rw [show s i x = _ from hs]
  have qstep {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin 3)
      (h₁ : ActualNormedNativeSlot μ p (s i) (b*Real.sqrt e))
      (h₂ : ActualNormedNativeSlot μ p (n i) (A*Real.sqrt e)) :
      ActualNormedNativeSlot μ p (q i) (qC*Real.sqrt e) := by
    rw [qEq]
    have h := actualNativeSlot_sub (actualNativeSlot_H_products h₁ hHM hH).2
      (actualNativeSlot_H_products h₂ hHM hH).1
    convert h using 1 <;> dsimp [qC,L] <;> ring
  have q2 i := qstep i (s2 i) (n2 i)
  have q4 i := qstep i (s4 i) (n4 i)
  have hqLeK : qC ≤ K := by
    dsimp only [K]
    nlinarith only [mul_nonneg hL.le hd,mul_nonneg hL.le hA,mul_nonneg (mul_nonneg hL.le hqC) hb,
      mul_nonneg (mul_nonneg hL.le hA) hqC]
  refine ⟨fun i => actualNativeSlot_mono (q2 i) (mul_le_mul_of_nonneg_right hqLeK hs),
    fun i => actualNativeSlot_mono (q4 i) (mul_le_mul_of_nonneg_right hqLeK hs),?_⟩
  intro i j
  have rEq : R i j = q i*s j+H*ds i j-dn i j*H-n j*q i := by
    funext x
    have h1 := congrFun (actualSouthMatrixDirectionalRead_is_original_adjoint_read (fun k z => S.b k z) j) x
    have h2 := congrFun (actualSouthMatrixCovectorHessian_is_original_adjoint_read
      (fun k z => S.b k z) (fun k l z => S.db k l z) i j) x
    change q i x * actualSouthMatrixRowOnNorth (fun k z => S.b k z) j x +
      H x * matrixRead (actualSouth_row_second_terms (fun u z => S.b u z) (fun u v z => S.db u v z) i j x)
      - dn i j x*H x-n j x*q i x = q i x*s j x+H x*ds i j x-dn i j x*H x-n j x*q i x
    rw [show s j x = _ from h1,show ds i j x = _ from h2]
  rw [rEq]
  have h₁ := actualNativeSlot_quartic_pair (mul_nonneg hqC hs) (q4 i) (s4 j)
  have h₂ := (actualNativeSlot_H_products (sd i j) hHM hH).2
  have h₃ := (actualNativeSlot_H_products (nd i j) hHM hH).1
  have h₄ := actualNativeSlot_quartic_pair (mul_nonneg hA hs) (n4 j) (q4 i)
  apply actualNativeSlot_mono (actualNativeSlot_sub (actualNativeSlot_sub (actualNativeSlot_add h₁ h₂) h₃) h₄)
  change L*(qC*Real.sqrt e)*(b*Real.sqrt e)+L*(d*Real.sqrt e)+L*(A*Real.sqrt e)+
    L*(A*Real.sqrt e)*(qC*Real.sqrt e) ≤ K*(Real.sqrt e+e)
  have hK₂ : L*d+L*A ≤ K := by
    dsimp only [K]
    nlinarith only [hqC,mul_nonneg (mul_nonneg hL.le hqC) hb,mul_nonneg (mul_nonneg hL.le hA) hqC]
  have hK₄ : L*qC*b+L*A*qC ≤ K := by
    dsimp only [K]
    nlinarith only [hqC,mul_nonneg hL.le hd,mul_nonneg hL.le hA]
  calc
    _ = (L*d+L*A)*Real.sqrt e+(L*qC*b+L*A*qC)*e := by
      have hsq := Real.sq_sqrt he
      linear_combination (L*qC*b+L*A*qC)*hsq
    _ ≤ K*Real.sqrt e+K*e := add_le_add
      (mul_le_mul_of_nonneg_right hK₂ hs) (mul_le_mul_of_nonneg_right hK₄ he)
    _ = _ := (mul_add _ _ _).symm



private theorem actualSpecialUnitaryCarrier_is_closed :
    IsClosed {G : Matrix2 | G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ} := by
  obtain ⟨_,starR,_,_,hStar,_,_⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hStarC : Continuous (star : Matrix2 → Matrix2) := by
    have he : (star : Matrix2 → Matrix2) = starR := funext fun x => (hStar x).symm
    rw [he]
    exact starR.continuous
  have hE : {G : Matrix2 | G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ} =
      {G : Matrix2 | G * star G = 1} ∩ {G : Matrix2 | G.det = 1} := by
    ext G
    exact Matrix.mem_specialUnitaryGroup_iff.trans (and_congr_left fun _ => Matrix.mem_unitaryGroup_iff)
  have hc (i j : Fin 2) : Continuous (fun G : Matrix2 => G i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hdet : Continuous (Matrix.det : Matrix2 → ℂ) := by
    rw [show (Matrix.det : Matrix2 → ℂ) =
      (fun G : Matrix2 => G 0 0 * G 1 1 - G 0 1 * G 1 0) from funext Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  rw [hE]
  exact (isClosed_eq (continuous_id.mul hStarC) continuous_const).inter
    (isClosed_eq hdet continuous_const)

/-- Glue just the local representatives supported on the true native overlap.
Full-support Haar volume makes the common representatives agree everywhere on
actual open intersections. Outside this union, keep the same original gauge. -/
private theorem actualNativeSU2_local_reads_glue_on_their_true_open_patches
    {ι : Type} [Fintype ι] (A : ι → Set E₃)
    (hA : ∀ i, IsOpen (A i))
    (g : ι → E₃ → Matrix2) (hc : ∀ i, ContinuousOn (g i) (A i))
    (Hraw : E₃ → SU2) (hraw : Measurable (fun x => (Hraw x : Matrix2)))
    (hae : ∀ i, (g i) =ᵐ[originalLebesgue.restrict (A i)] (fun x => (Hraw x : Matrix2))) :
    ∃ H : E₃ → SU2, Measurable H ∧ ContinuousOn H (⋃ i, A i) ∧
      (H =ᵐ[originalLebesgue] Hraw) ∧ ∀ i x, x ∈ A i → (H x : Matrix2) = g i x := by
  classical
  let V := ⋃ i, A i
  have hV : IsOpen V := isOpen_iUnion hA
  have agree (i j : ι) (x : E₃) (hi : x ∈ A i) (hj : x ∈ A j) : g i x = g j x := by
    let W := A i ∩ A j
    have hW : IsOpen W := (hA i).inter (hA j)
    let f (x : E₃) := (g i x,g j x)
    let Δ := {z : Matrix2 × Matrix2 | z.1 = z.2}
    have hΔ : IsClosed Δ := isClosed_eq continuous_fst continuous_snd
    have hF : ContinuousOn f W := ((hc i).mono Set.inter_subset_left).prodMk ((hc j).mono Set.inter_subset_right)
    have hE : ∀ᵐ x ∂(originalLebesgue.restrict W), f x ∈ Δ := by
      have h₁ := ae_mono (Measure.restrict_mono_set originalLebesgue (Set.inter_subset_left : W ⊆ A i)) (hae i)
      have h₂ := ae_mono (Measure.restrict_mono_set originalLebesgue (Set.inter_subset_right : W ⊆ A j)) (hae j)
      filter_upwards [h₁,h₂] with x hx hy
      exact hx.trans hy.symm
    exact actualContinuousOn_ae_closed_has_every_original_local_value hW hΔ hF hE ⟨hi,hj⟩
  have group (i : ι) (x : E₃) (hx : x ∈ A i) : g i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    have hE : ∀ᵐ x ∂(originalLebesgue.restrict (A i)),
        g i x ∈ {G : Matrix2 | G ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ} :=
      (hae i).mono fun x hx => (hx ▸ (Hraw x).property)
    exact actualContinuousOn_ae_closed_has_every_original_local_value (hA i) actualSpecialUnitaryCarrier_is_closed (hc i) hE hx
  have pick (x : E₃) (hx : x ∈ V) : ∃ i, x ∈ A i := Set.mem_iUnion.mp hx
  let mat (x : E₃) : Matrix2 :=
    if hx : x ∈ V then g (Classical.choose (pick x hx)) x else (Hraw x : Matrix2)
  have on (i : ι) (x : E₃) (hx : x ∈ A i) : mat x = g i x := by
    have hVx : x ∈ V := Set.mem_iUnion.2 ⟨i,hx⟩
    rw [show mat x = g (Classical.choose (pick x hVx)) x from dite_eq_left hVx]
    exact agree _ i x (Classical.choose_spec (pick x hVx)) hx
  have hC : ContinuousOn mat V := by
    intro x hx
    obtain ⟨i,hi⟩ := pick x hx
    have hn : A i ∈ 𝓝 x := (hA i).mem_nhds hi
    have ev : mat =ᶠ[𝓝 x] g i := by
      filter_upwards [hn] with y hy
      exact on i y hy
    exact (((hc i x hi).continuousAt hn).congr_of_eventuallyEq ev).continuousWithinAt
  have hM : Measurable mat := by
    let aux := V.piecewise mat (fun _ => (0:Matrix2))
    have hAux : Measurable aux := hC.measurable_piecewise continuousOn_const hV.measurableSet
    have he : V.piecewise aux (fun x => (Hraw x : Matrix2)) = mat := by
      funext x
      by_cases hx : x ∈ V <;> simp [aux,Set.piecewise,mat,hx]
    rw [← he]
    exact hAux.piecewise hV.measurableSet hraw
  have hAE : mat =ᵐ[originalLebesgue] fun x => (Hraw x : Matrix2) := by
    have hLoc (i : ι) : ∀ᵐ x ∂originalLebesgue, x ∈ A i → g i x = (Hraw x : Matrix2) :=
      (ae_restrict_iff' (hA i).measurableSet).mp (hae i)
    filter_upwards [ae_all_iff.2 hLoc] with x hloc
    by_cases hx : x ∈ V
    · obtain ⟨i,hi⟩ := pick x hx
      exact (on i x hi).trans (hloc i hi)
    · rw [show mat x = (Hraw x : Matrix2) from dite_eq_right hx]
  let H (x : E₃) : SU2 := ⟨mat x,by
    by_cases hx : x ∈ V
    · obtain ⟨i,hi⟩ := pick x hx
      rw [on i x hi]
      exact group i x hi
    · rw [show mat x = (Hraw x : Matrix2) from dite_eq_right hx]
      exact (Hraw x).property⟩
  have hHC : ContinuousOn H V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp hC).subtype_mk (fun x => (H x).property)
  exact ⟨H,hM.subtype_mk,hHC,hAE.mono fun x hx => Subtype.ext hx,on⟩



/-- On the actual compact physical north representative of the equatorial
band, the same original SU2 value has one coherent continuous version. The
constant comes from a finite true local cube cover, not from assuming a
global H² embedding on the punctured chart. -/
private theorem actualOriginalBand_has_continuous_SU2_read_and_quantitative_oscillation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Hraw : E₃ → SU2) (_hM : Measurable (fun x => (Hraw x : Matrix2)))
        (f : Lp Matrix2 2 (overlapVolume north))
        (D : Fin 3 → Lp Matrix2 2 (overlapVolume north))
        (Q : Fin 3 → Fin 3 → Lp Matrix2 2 (overlapVolume north)),
        ((⇑f) =ᵐ[overlapVolume north] fun x => (Hraw x : Matrix2)) →
        (∀ i, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑f) (⇑(D i)) i) →
        (∀ i j, OriginalWeakSpatialRowOn (originalOverlapDomain north) (⇑(D j)) (⇑(Q i j)) i) →
        ∃ H : E₃ → SU2, Measurable H ∧ ContinuousOn H (originalBandDomain north) ∧
          (H =ᵐ[overlapVolume north] Hraw) ∧
          ∀ x ∈ originalBandDomain north,
            ‖(H x : Matrix2)-(H actualNorthEquatorPoint : Matrix2)‖ ≤
              K*((∑ i : Fin 3, ‖D i‖)+(∑ i : Fin 3, ‖Q i i‖)) := by
  classical
  let band := originalBandDomain north
  let O := originalOverlapDomain north
  let μ := overlapVolume north
  have hBand : band ⊆ O :=
    fun x hx => originalBand_in_both_native_caps (show actualCapChart north x ∈ originalEquatorialBand from hx)
  have hComp : IsCompact band := originalBandDomain_compact north (Or.inl rfl)
  choose t K ht hK hT hLoc using fun a : band => actualMatrixSobolev_entries_reconstruct_its_local_continuous_read
    a (hBand a.property)
  let U (a : band) := Metric.ball (a:E₃) (t a)
  have hU (a : band) : IsOpen (U a) := Metric.isOpen_ball
  have hCov : band ⊆ ⋃ a : band, U a := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (ht ⟨x,hx⟩)⟩
  obtain ⟨J,hJ⟩ := hComp.elim_finite_subcover U hU hCov
  let I := ↥J
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let T (j : Fin n) := U (e.symm j)
  let C : ℝ := 1+∑ j : Fin n, K (e.symm j)
  have hC : 0 < C := by
    unfold C
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hK (e.symm j)).le)
  have hCb (j : Fin n) : K (e.symm j) ≤ C := by
    have he := Finset.single_le_sum (f:=fun j : Fin n => K (e.symm j))
      (fun k _ => (hK (e.symm k)).le) (Finset.mem_univ j)
    exact he.trans (le_add_of_nonneg_left zero_le_one)
  have hTb (j : Fin n) : T j ⊆ O := hT (e.symm j)
  have cCover : ∀ x ∈ band, ∃ j, x ∈ T j := by
    intro x hx
    have hh := hJ hx
    simp only [Set.mem_iUnion] at hh
    obtain ⟨j,hj,hxj⟩ := hh
    exact ⟨e ⟨j,hj⟩,by simpa only [T,Equiv.symm_apply_apply] using hxj⟩
  refine ⟨1+(n:ℝ)*C,by positivity,?_⟩
  intro Hraw hM f D Q hf hD hQ
  choose g hgM hgC hgAE hgB using fun j : Fin n => hLoc (e.symm j) f D Q hD hQ
  have hgRaw (j : Fin n) :
      g j =ᵐ[originalLebesgue.restrict (T j)] (fun x => (Hraw x : Matrix2)) :=
    (hgAE j).trans (ae_mono (Measure.restrict_mono_set originalLebesgue (hTb j)) hf)
  obtain ⟨H,hMeas,hCon,hAE,hEq⟩ := actualNativeSU2_local_reads_glue_on_their_true_open_patches
    T (fun j => hU (e.symm j)) g hgC Hraw hM hgRaw
  have hBandSub : band ⊆ ⋃ j, T j := fun x hx => Set.mem_iUnion.2 (cCover x hx)
  let P : ℝ := (∑ i : Fin 3, ‖D i‖)+(∑ i : Fin 3, ‖Q i i‖)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let v (x : E₃) : Matrix2 := H x
  have hv : ContinuousOn v band := continuous_subtype_val.comp_continuousOn (hCon.mono hBandSub)
  refine ⟨H,hMeas,hCon.mono hBandSub,ae_restrict_of_ae (s:=O) hAE,?_⟩
  intro x hx
  have hh := actualOriginalBand_finite_cover_oscillation hv
    actualNorthEquatorPoint actualNorthEquatorPoint_in_its_fixed_physical_band T cCover (C*P)
    (mul_nonneg hC.le hP) (by
      intro j u w hu hw huT hwT
      rw [dist_eq_norm]
      change ‖(H u : Matrix2)-(H w : Matrix2)‖ ≤ C*P
      rw [hEq j u huT,hEq j w hwT]
      exact (hgB j u huT w hwT).trans (mul_le_mul_of_nonneg_right (hCb j) hP)) x hx
  rw [dist_eq_norm] at hh
  change ‖v x-v actualNorthEquatorPoint‖ ≤ (1+(n:ℝ)*C)*P
  refine hh.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP



/-- Complete the original B2818 aligned-overlap return using the same B2811
cap gauges, weak first and second rows, actual physical mass and fixed
equator point. This does not select or construct a global Coulomb gauge. -/
theorem the_same_original_B2811_caps_supply_their_actual_aligned_relative_overlap :
    ExactWholeB2818SameOriginalCapsSupplyTheirActualAlignedOverlap := by
  obtain ⟨ε,C,hε,hC,hCaps⟩ := actual_B2811_inputs_for_the_same_native_overlap
  obtain ⟨Kq,hKq,hQuant⟩ := actualSameB2811Pair_quantitative_relative_ordered_rows C hC
  obtain ⟨Ku,hKu,hRep⟩ := actualOriginalBand_has_continuous_SU2_read_and_quantitative_oscillation
  let K := 1+3*Kq+6*mulBoundConst*Ku*Kq
  have hMul : 0 ≤ mulBoundConst := mulBoundConst_pos.le
  have hK : 0 < K := by dsimp [K]; positivity
  have hKqle : 3*Kq ≤ K := by dsimp [K]; nlinarith only [mul_nonneg (mul_nonneg hMul hKu.le) hKq.le]
  have hKule : 6*mulBoundConst*Ku*Kq ≤ K := by dsimp [K]; linarith
  refine ⟨ε,C,K,hε,hC,hK,?_⟩
  intro B hB hSmall
  obtain ⟨⟨N,S⟩⟩ := hCaps B hB hSmall
  let O := originalOverlapDomain north
  let μ := overlapVolume north
  let e := (actualRoundCurvatureMass B).toReal
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hs : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  let Hraw := actualRelativeCapUnitary N.U S.U
  let q := actualRelativeCapFirstRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
  let R := actualRelativeCapSecondRow N.U S.U (fun k x => N.b k x) (fun k x => S.b k x)
    (fun k l x => N.db k l x)
    (fun k l x => matrixRead (actualSouth_row_second_terms (fun u z => S.b u z) (fun u v z => S.db u v z) k l x))
  obtain ⟨hq2,hq4,hR2⟩ := hQuant B N S
  choose m₂ hm₂ using hq2
  choose m₄ hm₄ using hq4
  choose mR hmR using hR2
  let hM := actualSameB2811RelativeGaugeMatrix_is_measurable N S
  let f := fun x => (Hraw x : Matrix2)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt actualNativeNorthOverlap_closure_compact.measure_lt_top⟩
  let mf : MemLp f 2 μ := MemLp.of_bound hM.aestronglyMeasurable 1
    (Eventually.of_forall fun x => su2_norm_le_one _)
  let f₂ := mf.toLp f
  let q₂ (i : Fin 3) := (m₂ i).toLp (q i)
  let q₄ (i : Fin 3) := (m₄ i).toLp (q i)
  let R₂ (i j : Fin 3) := (mR i j).toLp (R i j)
  have q₂W i : OriginalWeakSpatialRowOn O (⇑f₂) (⇑(q₂ i)) i :=
    actualWeakSpatialRow_ae_congr_same_chart mf.coeFn_toLp.symm (m₂ i).coeFn_toLp.symm
      (actualSameB2811CapGauges_have_their_signed_relative_first_row N S i)
  have R₂W i j : OriginalWeakSpatialRowOn O (⇑(q₂ j)) (⇑(R₂ i j)) i :=
    actualWeakSpatialRow_ae_congr_same_chart (m₂ j).coeFn_toLp.symm (mR i j).coeFn_toLp.symm
      (actualSameB2811CapGauges_have_their_signed_relative_second_row N S i j)
  obtain ⟨H,hHm,hHc,hHae,hOsc⟩ := hRep Hraw hM f₂ q₂ R₂ mf.coeFn_toLp q₂W R₂W
  have hHraw : (fun x => (Hraw x : Matrix2)) =ᵐ[μ] (fun x => (H x : Matrix2)) :=
    hHae.symm.mono fun x hx => congrArg (fun u : SU2 => (u : Matrix2)) hx
  refine ⟨N,S,q₄,R₂,H,H actualNorthEquatorPoint,
    (fun i => (m₄ i).coeFn_toLp),(fun i j => (mR i j).coeFn_toLp),?_,?_,
    hHm,hHae,hHc,actualNorthEquatorPoint_in_its_fixed_physical_band,rfl,?_,?_,?_⟩
  · intro i
    exact actualWeakSpatialRow_ae_congr_same_chart hHraw (m₄ i).coeFn_toLp.symm
      (actualSameB2811CapGauges_have_their_signed_relative_first_row N S i)
  · intro i j
    exact actualWeakSpatialRow_ae_congr_same_chart (m₄ j).coeFn_toLp.symm (mR i j).coeFn_toLp.symm
      (actualSameB2811CapGauges_have_their_signed_relative_second_row N S i j)
  · have hpow (i : Fin 3) : ‖q₄ i‖^4 ≤ (Kq*Real.sqrt e)^4 :=
      pow_le_pow_left₀ (norm_nonneg _) (hm₄ i) 4
    have he4 : Real.sqrt e ^ 4 = e^2 := by
      calc
        _ = (Real.sqrt e ^ 2)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt he]
    have hK4 : (3*Kq)^4 ≤ K^4 := pow_le_pow_left₀ (by positivity) hKqle 4
    calc
      ∑ i : Fin 3, ‖q₄ i‖^4 ≤ ∑ _ : Fin 3, (Kq*Real.sqrt e)^4 :=
        Finset.sum_le_sum fun i _ => hpow i
      _ = 3*Kq^4*e^2 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_pow,he4]
        ring
      _ ≤ (3*Kq)^4*e^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_pow]
        nlinarith only [pow_nonneg hKq.le 4]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK4 (by positivity)
  · have hpow (i j : Fin 3) : ‖R₂ i j‖^2 ≤ (Kq*(Real.sqrt e+e))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmR i j) 2
    have hK2 : (3*Kq)^2 ≤ K^2 := pow_le_pow_left₀ (by positivity) hKqle 2
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, ‖R₂ i j‖^2 ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, (Kq*(Real.sqrt e+e))^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpow i j
      _ = (3*Kq)^2*(Real.sqrt e+e)^2 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK2 (by positivity)
  · intro x hx
    have hD := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => hm₂ i)
    have hR := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => hmR i i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hD hR
    have hOsc' : ‖(H x : Matrix2)-(H actualNorthEquatorPoint : Matrix2)‖ ≤
        6*Ku*Kq*(Real.sqrt e+e) := by
      refine (hOsc x hx).trans ?_
      calc
        _ ≤ Ku*(3*(Kq*Real.sqrt e)+3*(Kq*(Real.sqrt e+e))) :=
          mul_le_mul_of_nonneg_left (add_le_add hD hR) hKu.le
        _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hKu.le hKq.le) he]
    let h₀ := H actualNorthEquatorPoint
    change ‖(↑(H x*h₀⁻¹ : SU2) : Matrix2)-1‖ ≤ _
    have ee : (↑(H x*h₀⁻¹ : SU2) : Matrix2)-1 =
        ((H x : Matrix2)-(h₀ : Matrix2))*(↑(h₀⁻¹ : SU2) : Matrix2) := by
      rw [sub_mul,su2_mul_inv_self]
      rfl
    rw [ee]
    calc
      _ ≤ mulBoundConst*‖(H x : Matrix2)-(h₀ : Matrix2)‖*‖(↑(h₀⁻¹ : SU2) : Matrix2)‖ :=
        norm_matrix_mul_le _ _
      _ ≤ mulBoundConst*‖(H x : Matrix2)-(h₀ : Matrix2)‖*1 :=
        mul_le_mul_of_nonneg_left (su2_norm_le_one _) (mul_nonneg hMul (norm_nonneg _))
      _ ≤ mulBoundConst*(6*Ku*Kq*(Real.sqrt e+e)) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hOsc' hMul
      _ ≤ _ := by
        rw [show mulBoundConst*(6*Ku*Kq*(Real.sqrt e+e)) = 6*mulBoundConst*Ku*Kq*(Real.sqrt e+e) by ring]
        exact mul_le_mul_of_nonneg_right hKule (add_nonneg hs he)



end KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

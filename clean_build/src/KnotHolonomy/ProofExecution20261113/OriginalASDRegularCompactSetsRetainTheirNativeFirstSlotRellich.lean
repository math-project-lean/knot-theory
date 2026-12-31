import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactSetsRetainTheirNativeFirstSlotRellich
universe u

def ExpectedWholeB2271 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ (p : ℕ),
    let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0;
    let L := Lp F 2 S.measure;
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace S.measure p 1)),
      (X : Set (ASDDomains.JetSpace S.measure p 1)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p 1 →
      ∀ (A : Set P), IsCompact A →
        ∃ Jc : X →L[ℝ] L,
          ‖Jc‖ ≤ (1 : ℝ) ∧ IsCompactOperator (Jc : X → L) ∧
          ∀ x : X, (fun q : P => Jc x q) =ᵐ[S.measure]
            A.indicator (fun q : P => x.val.ofLp (0 : Fin 2) q)


open Metric
open scoped MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open private cutLp cutLp_value cutLp_of_subset compact_cutLp_finite_cover
  compact_of_dense_coordinate_comparison compact_plateau compact_supported_euclidean_reads from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

section OriginalSource

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega) (p : ℕ)
local notation "P" => ASDGeometry.Complement S.completion
local notation "E4" => Model 4
local notation "Ad" => ASDAdjoint.AdjointModel

local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

local notation "F₀" => CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
local notation "L₀" => Lp F₀ 2 S.measure
local notation "NativeCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p 1

private theorem open_phys_preimage_measurable {O : Set (Completion.Ambient disk)}
    (hO : IsOpen O) : @MeasurableSet P (borel P) ((fun q : P => q.val) ⁻¹' O) := by
  exact (hO.preimage (show Continuous (fun q : P => q.val) from continuous_subtype_val)).measurableSet

variable (SX : Submodule ℝ (ASDDomains.JetSpace S.measure p 1))
variable (hSX : (SX : Set (ASDDomains.JetSpace S.measure p 1)) =
  ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p 1)

private def zeroSlot : SX →L[ℝ] L₀ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun j : Fin 2 => Lp
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val)
      2 S.measure) (0 : Fin 2)).comp SX.subtypeL


include hSX in
private def coreInCarrier (a : NativeCore) : SX := by
  refine ⟨ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p 1 a, ?_⟩
  have hOriginal :
      (SX : Set (ASDDomains.JetSpace S.measure p 1)) =
        (originalNativeSobolevSubmodule S p 1 : Set (ASDDomains.JetSpace S.measure p 1)) :=
    hSX.trans (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p 1).symm
  change _ ∈ (SX : Set (ASDDomains.JetSpace S.measure p 1))
  rw [hOriginal]
  exact subset_closure (mem_range_self a)

include hSX in
private def coreMap : (NativeCore →₀ ℝ) →ₗ[ℝ] SX :=
  Finsupp.linearCombination ℝ (coreInCarrier S p SX hSX)

private theorem coreMap_value (d : NativeCore →₀ ℝ) :
    (coreMap S p SX hSX d).val = actualOriginalCoreCoefficientJetMap S p 1 d := by
  classical
  simp only [coreMap, coreInCarrier, actualOriginalCoreCoefficientJetMap,
    Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul]

private theorem coreMap_dense : DenseRange (coreMap S p SX hSX) := by
  have hd : DenseRange (coreInCarrier S p SX hSX) := by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    have hx : x.val ∈ (SX : Set (ASDDomains.JetSpace S.measure p 1)) := x.property
    rw [hSX] at hx
    simpa only [Function.comp_def, coreInCarrier, ASDDomains.SobolevJetSet] using hx
  intro x
  apply closure_mono (s := range (coreInCarrier S p SX hSX)) ?_ (hd x)
  rintro y ⟨a, rfl⟩
  refine ⟨Finsupp.single a 1, ?_⟩
  simp only [coreMap, Finsupp.linearCombination_single, one_smul]

private theorem cutSlot_norm_eq {V : Set P} (hV : MeasurableSet V) (x : SX) :
    ‖cutLp S.measure V hV (zeroSlot S p SX x)‖ =
      (eLpNorm (fun q => zeroSlot S p SX x q) 2 (S.measure.restrict V)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (cutLp_value S.measure V hV _),
    eLpNorm_indicator_eq_eLpNorm_restrict hV]


set_option linter.style.haveILetI false in
include hSX in
private theorem regular_point_has_open_compact_cut
    (hGeom : S.GeometryConditions) (a : P) :
    ∃ O : Set (Completion.Ambient disk), ∃ hO : IsOpen O, a.val ∈ O ∧
      IsCompactOperator ((cutLp S.measure ((fun q : P => q.val) ⁻¹' O)
        (open_phys_preimage_measurable S hO)).comp (zeroSlot S p SX) : SX → L₀) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let S₁ : ASDSetup.Raw disk ν omega := { S with weight := fun _ => 1 }
  have hGeom₁ : S₁.GeometryConditions := ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume,
    hGeom.ambient_smooth, hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular,
    hGeom.normalReference, hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  let e := extChartAt (𝓡 4) a
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  obtain ⟨hU, hCtr, hInv, D, Rec, hDS, hDef, hDv, _⟩ :=
    OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet.the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots
        S₁ hGeom₁ contMDiff_const (fun _ => zero_lt_one) a
  have hUt : U ⊆ e.target := Set.inter_subset_left
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, Metric.closedBall (e a) ε ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hCtr)
  let Q := Metric.closedBall (e a) ε
  have hQ : IsCompact Q := isCompact_closedBall _ _
  obtain ⟨L, hL, hLU, hQL, ψ, hψ, hψL, hψQ⟩ := compact_plateau hQ hU hεU
  let W := e.source ∩ e ⁻¹' Metric.ball (e a) ε
  let V := e.source ∩ e ⁻¹' Q
  let V' := e.source ∩ e ⁻¹' L
  let ι : P → Completion.Ambient disk := Subtype.val
  let O := ι '' W
  have hW : IsOpen W := (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
  have hO : IsOpen O := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  have hVr {Q' : Set E4} (hq : IsCompact Q') (hqt : Q' ⊆ e.target) :
      MeasurableSet (e.source ∩ e ⁻¹' Q') := by
    have hEq : e.source ∩ e ⁻¹' Q' = e.symm '' Q' := by
      ext q
      constructor
      · intro h
        exact ⟨e q, h.2, e.left_inv h.1⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.map_target (hqt hy), by simpa only [Set.mem_preimage, e.right_inv (hqt hy)] using hy⟩
    rw [hEq]
    exact (hq.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hqt)).isClosed.measurableSet
  have hV := hVr hQ (hεU.trans hUt)
  have hV' := hVr hL (hLU.trans hUt)
  refine ⟨O, hO, ⟨a, ⟨mem_extChartAt_source a, Metric.mem_ball_self hε⟩, rfl⟩, ?_⟩
  have hOV : ι ⁻¹' O ⊆ V := by
    intro q hq
    rcases hq with ⟨y, hy, hyq⟩
    have h : y = q := Subtype.val_injective hyq
    exact ⟨h ▸ hy.1, h ▸ Metric.ball_subset_closedBall hy.2⟩
  let J := (cutLp S.measure V hV).comp (zeroSlot S p SX)
  let I : L₀ →L[ℝ] L₀ := cutLp S.measure (ι ⁻¹' O) (open_phys_preimage_measurable S hO)
  change IsCompactOperator (I.comp (zeroSlot S p SX) : SX → L₀)
  have hI : I = I.comp (cutLp S.measure V hV) :=
    cutLp_of_subset S.measure (ι ⁻¹' O) (open_phys_preimage_measurable S hO) hV hOV
  have hJ : I.comp (zeroSlot S p SX) = I.comp J := by
    conv_lhs => rw [hI]
    exact ContinuousLinearMap.comp_assoc _ _ _
  rw [hJ]
  apply IsCompactOperator.clm_comp _ I
  let g := S.metricData.metric
  let B := stdOrthonormalBasis ℝ Ad
  let T (d : NativeCore →₀ ℝ) := actualOriginalCoreCoefficientNativeSmoothTensor S p 1 d
  let T' (d : NativeCore →₀ ℝ) := actualOriginalNativeSmoothFirstJet S p (T d)
  let θ (d : NativeCore →₀ ℝ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint g a B (T d).val
  let θ' (d : NativeCore →₀ ℝ) :=
    AdjointTensorChartReadout.localReadout S.bundle S.adjoint g a B (T' d)
  let f (d : NativeCore →₀ ℝ) (z : E4) := ψ z • θ d z
  let dir (i : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i
  let df (d : NativeCore →₀ ℝ) (i : Fin 4) (z : E4) := fderiv ℝ (f d) z (dir i)
  have hθ (d : NativeCore →₀ ℝ) : ContDiffOn ℝ ∞ (θ d) U :=
    AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint g a B _ (T d).property
  have hψc : HasCompactSupport ψ := hL.of_isClosed_subset (isClosed_tsupport _) hψL
  have hsmooth (d : NativeCore →₀ ℝ) :=
    full_cover_compact_cutoff_product_smooth U hU (θ d) (hθ d) ψ hψ hψc (hψL.trans hLU)
  have hf (d : NativeCore →₀ ℝ) : ContDiff ℝ ∞ (f d) := (hsmooth d).1
  have hfL (d : NativeCore →₀ ℝ) : tsupport (f d) ⊆ L := (hsmooth d).2.2.1.trans hψL
  have hdfL (d : NativeCore →₀ ℝ) (i : Fin 4) : Function.support (df d i) ⊆ L :=
    ((hsmooth d).2.2.2.2 i).trans hψL
  have hd (d : NativeCore →₀ ℝ) (i : Fin 4) (z : E4) (hz : z ∈ U) :
      df d i z = ψ z • D p i z (θ d z, θ' d z) + (fderiv ℝ ψ z (dir i)) • θ d z := by
    have hOp : AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g S.reference.val.val
        S.nativeAdjoint a B p (θ d) z = θ' d z :=
      AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout S.bundle S.adjoint g
        S.reference.val.val S.nativeAdjoint a B p (T d).val (T d).property z hz
    have hD := hDv p i (θ d) (hθ d) z hz
    change D p i z (θ d z, AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g
      S.reference.val.val S.nativeAdjoint a B p (θ d) z) = _ at hD
    rw [hOp] at hD
    have hD' : D p i z (θ d z, θ' d z) = fderiv ℝ (θ d) z (dir i) := by
      simpa only [dir, EuclideanSpace.basisFun_apply] using hD
    have h := congrArg (fun m => m (dir i)) ((hsmooth d).2.2.2.1 z hz)
    simpa only [df, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ← hD'] using h
  let sf := Completion.outerSurfaceEnd disk ((1 : Circle), ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩)
  have hslots (d : NativeCore →₀ ℝ) (j : Fin 2) :
      (fun q => (coreMap S p SX hSX d).val.ofLp j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) (T d).val j.val := by
    rw [coreMap_value S p SX hSX d, actual_original_core_coefficient_native_smooth_tensor_value S p 1 sf d]
    exact actual_original_core_coefficient_chart_higher_jet_ae S p 1 sf j d
  have hnorm0 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 (e.symm z)‖ := by
    rw [actual_original_native_zero_jet_readout]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T d).val z hz
  have hnorm1 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ' d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 1 (e.symm z)‖ := by
    rw [actual_original_native_first_jet_linear_readout S p (T d)]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T' d) z hz
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨A', hA'⟩ := hL.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  choose M hM using (fun i : Fin 4 =>
    hL.exists_bound_of_continuousOn ((hDS p i).continuousOn.mono hLU))
  let C := 1 + |A| + |A'| + (∑ i, |M i|) * |A|
  have hC : 0 ≤ C := by positivity
  have hframe (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ L) :
      ‖f d z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖) ∧
      ∀ i : Fin 4, ‖df d i z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖) := by
    have ha := (hA z hz).trans (le_abs_self A)
    constructor
    · rw [show f d z = ψ z • θ d z from rfl, norm_smul]
      have haC : |A| ≤ C := by
        have hP : 0 ≤ (∑ i, |M i|) * |A| :=
          mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (M i)) (abs_nonneg A)
        dsimp [C]
        linarith [abs_nonneg A']
      exact (mul_le_mul_of_nonneg_right (ha.trans haC) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)
    · intro i
      have hAi : ‖fderiv ℝ ψ z (dir i)‖ ≤ |A'| := by
        apply ((fderiv ℝ ψ z).le_opNorm (dir i)).trans
        simpa only [dir, (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i, mul_one] using
          (hA' z hz).trans (le_abs_self A')
      have hMi : ‖D p i z‖ ≤ ∑ j, |M j| :=
        ((hM i z hz).trans (le_abs_self (M i))).trans
          (Finset.single_le_sum (f := fun j : Fin 4 => |M j|)
            (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
      have hpair : ‖(θ d z, θ' d z)‖ ≤ ‖θ d z‖ + ‖θ' d z‖ := by
        rw [Prod.norm_def]
        exact max_le_iff.mpr
          ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
      have hOp : ‖D p i z (θ d z, θ' d z)‖ ≤ (∑ j, |M j|) * (‖θ d z‖ + ‖θ' d z‖) :=
        ((D p i z).le_opNorm _).trans (mul_le_mul hMi hpair
          (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      rw [hd d i z (hLU hz)]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul]
      calc
        _ ≤ |A| * ((∑ j, |M j|) * (‖θ d z‖ + ‖θ' d z‖)) +
            |A'| * (‖θ d z‖ + ‖θ' d z‖) :=
          add_le_add (mul_le_mul ha hOp (norm_nonneg _) (abs_nonneg _))
            (mul_le_mul hAi (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (abs_nonneg _))
        _ ≤ _ := by
          rw [← mul_assoc, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [C]
          linarith [abs_nonneg A, abs_nonneg A']
  let μL := PhysicalChartL2Comparison.chartWeighted S.completion g a L
  let μQ := PhysicalChartL2Comparison.chartWeighted S.completion g a Q
  have heA {B : Set P} (hB : B ⊆ e.source) : AEMeasurable e (S.measure.restrict B) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono hB le_rfl)
  have hmapL : Measure.map e (S.measure.restrict V') = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume L hL (hLU.trans hUt)
  have hmapQ : Measure.map e (S.measure.restrict V) = μQ :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume Q hQ (hεU.trans hUt)
  obtain ⟨lo, hi, hlo, hhi, _, hLow, _⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a L hL (hLU.trans hUt)
  obtain ⟨lo', hi', hlo', hhi', _, _, hUp⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ (hεU.trans hUt)
  let w := ENNReal.ofReal lo
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr hlo).ne'
  have hLdom : (volume : Measure E4).restrict L ≤ w⁻¹ • μL := by
    have hLow' : w • (volume : Measure E4).restrict L ≤ μL := hLow
    have h := IsOrderedSMul.smul_le_smul_left _ _ hLow' w⁻¹
    have hc : w⁻¹ * w = 1 := ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top
    rw [← smul_assoc, smul_eq_mul, hc, one_smul] at h
    exact h
  let p₂ := (1 / (2 : ℝ≥0∞)).toReal
  let K₀ := w⁻¹ ^ p₂ * ENNReal.ofReal C
  have hK₀ : K₀ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hw)) ENNReal.ofReal_ne_top
  have hboundGlobal (d : NativeCore →₀ ℝ)
      (v : E4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p))
      (hv : Continuous v)
      (hsupp : Function.support v ⊆ L)
      (hvz : ∀ z ∈ L, ‖v z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖)) :
      (eLpNorm v 2 volume).toReal ≤ (2 * K₀.toReal) * ‖coreMap S p SX hSX d‖ := by
    let x := coreMap S p SX hSX d
    let x₀ := x.val.ofLp (0 : Fin 2)
    let x₁ := x.val.ofLp (1 : Fin 2)
    let N : P → ℝ := fun q => ‖x₀ q‖ + ‖x₁ q‖
    have hvcomp : AEStronglyMeasurable (v ∘ e) (S.measure.restrict V') :=
      hv.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (heA Set.inter_subset_left)
    have hN : MemLp N 2 S.measure := (Lp.memLp x₀).norm.add (Lp.memLp x₁).norm
    have hpoint : ∀ᵐ q ∂S.measure.restrict V', ‖(v ∘ e) q‖ ≤ C * ‖N q‖ := by
      filter_upwards [ae_restrict_mem hV', ae_restrict_of_ae (s := V') (hslots d 0),
        ae_restrict_of_ae (s := V') (hslots d 1)] with q hq h0 h1
      have hz : e q ∈ U := hLU hq.2
      change x₀ q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 q at h0
      change x₁ q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 1 q at h1
      have hpos : 0 ≤ N q := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hpos]
      simpa only [Function.comp_apply, hnorm0 d (e q) hz, hnorm1 d (e q) hz,
        e.left_inv hq.1, ← h0, ← h1, N] using hvz (e q) hq.2
    have heq : eLpNorm v 2 (volume : Measure E4) = eLpNorm v 2 ((volume : Measure E4).restrict L) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hL.measurableSet,
        Set.indicator_eq_self.mpr hsupp]
    have hsum : eLpNorm N 2 S.measure ≤ eLpNorm (fun q => x₀ q) 2 S.measure +
        eLpNorm (fun q => x₁ q) 2 S.measure := by
      have h := eLpNorm_add_le (μ := S.measure) (p := (2 : ℝ≥0∞))
        (f := fun q => ‖x₀ q‖) (g := fun q => ‖x₁ q‖) (by norm_num)
      rw [eLpNorm_norm _ (Lp.memLp x₀).aestronglyMeasurable,
        eLpNorm_norm _ (Lp.memLp x₁).aestronglyMeasurable] at h
      exact h
    have hall : eLpNorm v 2 volume ≤ K₀ * (eLpNorm (fun q => x₀ q) 2 S.measure +
        eLpNorm (fun q => x₁ q) 2 S.measure) := calc
      _ = eLpNorm v 2 ((volume : Measure E4).restrict L) := heq
      _ ≤ w⁻¹ ^ p₂ * eLpNorm v 2 μL := eLpNorm_le_of_measure_le_smul hLdom
      _ = w⁻¹ ^ p₂ * eLpNorm (v ∘ e) 2 (S.measure.restrict V') := by
        rw [← hmapL, eLpNorm_map_measure hv.stronglyMeasurable.aestronglyMeasurable (heA Set.inter_subset_left)]
      _ ≤ K₀ * eLpNorm N 2 (S.measure.restrict V') := by
        simpa only [K₀, mul_assoc] using mul_le_mul_right
          (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hvcomp hpoint 2) (w⁻¹ ^ p₂)
      _ ≤ K₀ * eLpNorm N 2 S.measure :=
        mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
      _ ≤ _ := mul_le_mul_right hsum _
    have hall' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK₀ (ENNReal.add_ne_top.mpr
        ⟨(Lp.memLp x₀).eLpNorm_ne_top, (Lp.memLp x₁).eLpNorm_ne_top⟩)) hall
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (Lp.memLp x₀).eLpNorm_ne_top
      (Lp.memLp x₁).eLpNorm_ne_top] at hall'
    apply hall'.trans
    change K₀.toReal * (‖x₀‖ + ‖x₁‖) ≤ (2 * K₀.toReal) * ‖x‖
    rw [show 2 * K₀.toReal * ‖x‖ = K₀.toReal * (‖x‖ + ‖x‖) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (PiLp.norm_apply_le x.val (0 : Fin 2))
      (PiLp.norm_apply_le x.val (1 : Fin 2))) ENNReal.toReal_nonneg
  let fm (d : NativeCore →₀ ℝ) : MemLp (f d) 2 (volume : Measure E4) :=
    (hf d).continuous.memLp_of_hasCompactSupport (hsmooth d).2.1
  let r (d : NativeCore →₀ ℝ) := (fm d).toLp (f d)
  have htot : TotallyBounded (r '' {d | ‖coreMap S p SX hSX d‖ ≤ 2}) := by
    apply compact_supported_euclidean_reads L hL f hf hfL _ ((2 * K₀.toReal) * 2) (by positivity)
    intro d hdB
    constructor
    · exact (hboundGlobal d _ (hf d).continuous (subset_closure.trans (hfL d)) fun z hz =>
        (hframe d z hz).1).trans (mul_le_mul_of_nonneg_left hdB (by positivity))
    · intro i
      exact (hboundGlobal d _ (((hf d).continuous_fderiv (by simp)).clm_apply continuous_const)
        (hdfL d i) fun z hz => (hframe d z hz).2 i).trans
          (mul_le_mul_of_nonneg_left hdB (by positivity))
  let CV := ENNReal.ofReal hi' ^ p₂
  have hCV : CV ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hj (d : NativeCore →₀ ℝ) : ‖J (coreMap S p SX hSX d)‖ ≤ CV.toReal * ‖r d‖ := by
    let x := coreMap S p SX hSX d
    let n : P → F₀ := fun q => zeroSlot S p SX x q
    have hna : AEStronglyMeasurable n (S.measure.restrict V) :=
      (Lp.memLp (zeroSlot S p SX x)).aestronglyMeasurable.restrict
    have hfa : AEStronglyMeasurable (f d ∘ e) (S.measure.restrict V) :=
      (hf d).continuous.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (heA Set.inter_subset_left)
    have heq : eLpNorm n 2 (S.measure.restrict V) = eLpNorm (f d ∘ e) 2 (S.measure.restrict V) := by
      apply eLpNorm_congr_norm_ae hna hfa
      filter_upwards [ae_restrict_mem hV, ae_restrict_of_ae (s := V) (hslots d 0)] with q hq h0
      change n q = CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 q at h0
      simp only [Function.comp_apply, f, hψQ _ hq.2, one_smul, h0,
        hnorm0 d (e q) (hεU hq.2), e.left_inv hq.1]
    have hv : eLpNorm n 2 (S.measure.restrict V) ≤ CV * eLpNorm (f d) 2 volume := calc
      _ = eLpNorm (f d) 2 μQ := by
        rw [heq, ← hmapQ, eLpNorm_map_measure
          (hf d).continuous.stronglyMeasurable.aestronglyMeasurable (heA Set.inter_subset_left)]
      _ ≤ CV * eLpNorm (f d) 2 ((volume : Measure E4).restrict Q) := eLpNorm_le_of_measure_le_smul hUp
      _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    change ‖cutLp S.measure V hV (zeroSlot S p SX x)‖ ≤ CV.toReal * ‖r d‖
    rw [cutSlot_norm_eq, Lp.norm_toLp, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCV (fm d).eLpNorm_ne_top) hv
  apply compact_of_dense_coordinate_comparison (coreMap S p SX hSX) (coreMap_dense S p SX hSX)
    J r CV.toReal ENNReal.toReal_nonneg htot
  intro d d'
  have hr : r (d - d') = r d - r d' := by
    apply Lp.ext
    filter_upwards [(fm (d - d')).coeFn_toLp, (fm d).coeFn_toLp, (fm d').coeFn_toLp,
      Lp.coeFn_sub (r d) (r d')] with z hz hd hd' hdd
    simp only [Pi.sub_apply] at hdd
    rw [hdd, show r (d - d') z = f (d - d') z from hz, show r d z = f d z from hd,
      show r d' z = f d' z from hd']
    simp only [f, θ, T, map_sub, Submodule.coe_sub, Pi.sub_apply, smul_sub]
  simpa only [dist_eq_norm, map_sub, hr] using hj (d - d')


end OriginalSource

set_option linter.style.haveILetI false in
/-- The original first-slot restriction to a compact subset of the regular complement is compact in every degree. -/
theorem the_same_original_regular_compact_sets_retain_their_native_first_slot_rellich :
    ExpectedWholeB2271.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom p F L SX hSX A hA
  have hi : Continuous (fun q : P => q.val) := continuous_subtype_val
  have hAmeas : MeasurableSet A := hA.isClosed.measurableSet
  let J := zeroSlot S p SX
  let JK := (cutLp S.measure A hAmeas).comp J
  refine ⟨JK, ?_, ?_, fun x => cutLp_value S.measure A hAmeas (J x)⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖cutLp S.measure A hAmeas (J x)‖ ≤ ‖x‖
    rw [cutSlot_norm_eq]
    calc
      _ ≤ ‖J x‖ := ENNReal.toReal_mono (Lp.memLp (J x)).eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ ‖x‖ := PiLp.norm_apply_le x.val (0 : Fin 2)
  · choose O hO hmem hcomp using (regular_point_has_open_compact_cut S p SX hSX hGeom)
    let V (q : P) : Set P := (fun r : P => r.val) ⁻¹' O q
    have hOpen (q : P) : IsOpen (V q) := (hO q).preimage hi
    have hV (q : P) : MeasurableSet (V q) := (hOpen q).measurableSet
    have hCover : A ⊆ ⋃ q : P, V q := fun q _ => Set.mem_iUnion.mpr ⟨q, hmem q⟩
    obtain ⟨i, hiU⟩ := hA.elim_finite_subcover V hOpen hCover
    exact compact_cutLp_finite_cover S.measure A hAmeas J V hV hcomp i hiU

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactSetsRetainTheirNativeFirstSlotRellich

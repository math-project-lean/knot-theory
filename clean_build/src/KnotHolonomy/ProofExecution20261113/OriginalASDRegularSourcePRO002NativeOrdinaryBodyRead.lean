import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators LineDeriv Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

open private coreMap coreMap_dense compact_supported_euclidean_reads
  compact_of_dense_coordinate_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeOrdinaryBodyRead
universe u v

private def toLpLinear {A F : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : A →ₗ[ℝ] (Model 4 → F)) (hm : ∀ a, MemLp (f a) 2 (volume : Measure (Model 4))) :
    A →ₗ[ℝ] Lp F 2 (volume : Measure (Model 4)) where
  toFun a := (hm a).toLp (f a)
  map_add' := by
    intro a b
    apply Lp.ext
    filter_upwards [(hm (a+b)).coeFn_toLp, (hm a).coeFn_toLp, (hm b).coeFn_toLp,
      Lp.coeFn_add ((hm a).toLp (f a)) ((hm b).toLp (f b))] with z hab ha hb hs
    simp only [Pi.add_apply] at hs
    rw [hs,hab,ha,hb]
    exact congrFun (f.map_add a b) z
  map_smul' := by
    intro c a
    apply Lp.ext
    filter_upwards [(hm (c • a)).coeFn_toLp, (hm a).coeFn_toLp,
      Lp.coeFn_smul c ((hm a).toLp (f a))] with z hca ha hs
    change (hm (c • a)).toLp (f (c • a)) z = (c • (hm a).toLp (f a)) z
    simp only [Pi.smul_apply] at hs
    rw [hs,hca,ha]
    exact congrFun (f.map_smul c a) z

private def derivativeLinear {A F : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : A →ₗ[ℝ] (Model 4 → F)) (hf : ∀ a, ContDiff ℝ ∞ (f a)) (i : Fin 4) :
    A →ₗ[ℝ] (Model 4 → F) where
  toFun a z := fderiv ℝ (f a) z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  map_add' := by
    intro a b
    funext z
    rw [f.map_add, fderiv_add ((hf a).differentiable (by simp) z)
      ((hf b).differentiable (by simp) z)]
    rfl
  map_smul' := by
    intro c a
    funext z
    rw [f.map_smul, fderiv_const_smul ((hf a).differentiable (by simp) z)]
    rfl

/-- Literal real Schwartz-test weak relation on all actual anchored one-form
components. This definition adds no assumption about a preferred frame. -/
def OrdinaryWeak {ι : Type*} [Fintype ι]
    (J : Lp (EuclideanSpace ℝ ι) 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp (EuclideanSpace ℝ ι) 2 (volume : Measure (Model 4))) : Prop :=
  ∀ (i : Fin 4) (φ : SchwartzMap (Model 4) (EuclideanSpace ℝ ι)),
    inner ℝ (D i) (φ.toLp 2 volume) =
      -inner ℝ J ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ).toLp 2 volume)

private theorem smooth_pair_weak {ι : Type*} [Fintype ι]
    (f : Model 4 → EuclideanSpace ℝ ι) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (J : Lp (EuclideanSpace ℝ ι) 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp (EuclideanSpace ℝ ι) 2 (volume : Measure (Model 4)))
    (hJ : (fun z => J z) =ᵐ[volume] f)
    (hD : ∀ i, (fun z => D i z) =ᵐ[volume]
      fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) : OrdinaryWeak J D := by
  intro i φ
  let sf : SchwartzMap (Model 4) (EuclideanSpace ℝ ι) := hc.toSchwartzMap hf
  let dsf := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} sf
  let dφ := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ
  have hleft : inner ℝ (D i) (φ.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (dsf z) (φ z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD i,φ.coeFn_toLp 2 volume] with z hz hφ
    rw [hz,hφ]
    rfl
  have hright : inner ℝ J (dφ.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (sf z) (dφ z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ,dφ.coeFn_toLp 2 volume] with z hz hφ
    rw [hz,hφ]
    rfl
  change inner ℝ (D i) (φ.toLp 2 volume) = -inner ℝ J (dφ.toLp 2 volume)
  rw [hleft,hright]
  have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure (Model 4))) sf φ (innerSL ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ i)
  change (∫ z : Model 4, inner ℝ (sf z) (dφ z)) =
    -(∫ z : Model 4, inner ℝ (dsf z) (φ z)) at h
  linarith only [h]

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)
local notation "P" => ASDGeometry.Complement S.completion
local notation "E4" => Model 4
local notation "Ad" => ASDAdjoint.AdjointModel
local notation "NativeCore" => ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint 1
local notation "F" => EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1)
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

/-- A compact ordinary chart reads the same completed rank-one source into
all anchored one-form components and all four weak derivatives.  It uses only
same admitted native cores and exact native zero/first norms, so it does not
supply admission of a new local inverse output. -/
theorem same_original_ordinary_compact_chart_reads_full_rank_weak_H1
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
    (hGeom : S.GeometryConditions) (a : P) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (L : Set E4), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ L →
      ∃ J : SX →L[ℝ] Lp F 2 (volume : Measure E4),
      ∃ D : Fin 4 → SX →L[ℝ] Lp F 2 (volume : Measure E4),
        IsCompactOperator (J : SX → Lp F 2 (volume : Measure E4)) ∧
        (∀ x, OrdinaryWeak (J x) (fun i => D i x)) ∧
        ∀ c : NativeCore →₀ ℝ,
          let T := actualOriginalCoreCoefficientNativeSmoothTensor S 1 1 c
          let f := fun z => ψ z • AdjointTensorChartReadout.localReadout S.bundle S.adjoint
            S.metricData.metric a (stdOrthonormalBasis ℝ Ad) T.val z
          ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
            (fun z => J (coreMap S SX hSX c) z) =ᵐ[volume] f ∧
              ∀ i : Fin 4, (fun z => D i (coreMap S SX hSX c) z) =ᵐ[volume]
                fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro L hL hLU ψ hψ hψL
  let S₁ : ASDSetup.Raw disk ν omega := { S with weight := fun _ => 1 }
  have hGeom₁ : S₁.GeometryConditions := ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume,
    hGeom.ambient_smooth, hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular,
    hGeom.normalReference, hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  let e := extChartAt (𝓡 4) a
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  obtain ⟨hU,hCtr,hInv,Bder,Rec,hDS,hDef,hDv,_⟩ :=
    OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet.the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots
      S₁ hGeom₁ contMDiff_const (fun _ => zero_lt_one) a
  have hUt : U ⊆ e.target := Set.inter_subset_left
  let V' := e.source ∩ e ⁻¹' L
  have hV' : MeasurableSet V' := by
    have hEq : V' = e.symm '' L := by
      ext q
      constructor
      · intro h
        exact ⟨e q,h.2,e.left_inv h.1⟩
      · rintro ⟨y,hy,rfl⟩
        refine ⟨e.map_target (hUt (hLU hy)),?_⟩
        simpa only [Set.mem_preimage,e.right_inv (hUt (hLU hy))] using hy
    rw [hEq]
    exact (hL.image_of_continuousOn
      ((continuousOn_extChartAt_symm a).mono (hLU.trans hUt))).isClosed.measurableSet
  let g := S.metricData.metric
  let B := stdOrthonormalBasis ℝ Ad
  let T (d : NativeCore →₀ ℝ) := actualOriginalCoreCoefficientNativeSmoothTensor S 1 1 d
  let T' (d : NativeCore →₀ ℝ) := actualOriginalNativeSmoothFirstJet S 1 (T d)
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
      df d i z = ψ z • Bder 1 i z (θ d z, θ' d z) + (fderiv ℝ ψ z (dir i)) • θ d z := by
    have hOp : AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g S.reference.val.val
        S.nativeAdjoint a B 1 (θ d) z = θ' d z :=
      AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout S.bundle S.adjoint g
        S.reference.val.val S.nativeAdjoint a B 1 (T d).val (T d).property z hz
    have hD := hDv 1 i (θ d) (hθ d) z hz
    change Bder 1 i z (θ d z, AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint g
      S.reference.val.val S.nativeAdjoint a B 1 (θ d) z) = _ at hD
    rw [hOp] at hD
    have hD' : Bder 1 i z (θ d z, θ' d z) = fderiv ℝ (θ d) z (dir i) := by
      simpa only [dir, EuclideanSpace.basisFun_apply] using hD
    have h := congrArg (fun m => m (dir i)) ((hsmooth d).2.2.2.1 z hz)
    simpa only [df, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ← hD'] using h
  let sf := Completion.outerSurfaceEnd disk ((1 : Circle), ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩)
  have hslots (d : NativeCore →₀ ℝ) (j : Fin 2) :
      (fun q => (coreMap S SX hSX d).val.ofLp j q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) (T d).val j.val := by
    have hx := actual_original_source_coefficient_jet_value S 1 SX hSX SX
      (ContinuousLinearEquiv.refl ℝ SX) d
    change (coreMap S SX hSX d).val = _ at hx
    rw [hx, actual_original_core_coefficient_native_smooth_tensor_value S 1 1 sf d]
    exact actual_original_core_coefficient_chart_higher_jet_ae S 1 1 sf j d
  have hnorm0 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 0 (e.symm z)‖ := by
    rw [actual_original_native_zero_jet_readout]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T d).val z hz
  have hnorm1 (d : NativeCore →₀ ℝ) (z : E4) (hz : z ∈ U) :
      ‖θ' d z‖ = ‖CovariantSobolev.weightedJet Ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T d).val 1 (e.symm z)‖ := by
    rw [actual_original_native_first_jet_linear_readout S 1 (T d)]
    exact AdjointTensorChartReadout.localReadout_norm_oldCFC S.bundle S.adjoint g a B
      ASDDomains.coefficientBasis (T' d) z hz
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨A', hA'⟩ := hL.exists_bound_of_continuousOn
    (hψ.continuous_fderiv (by simp)).continuousOn
  choose M hM using (fun i : Fin 4 =>
    hL.exists_bound_of_continuousOn ((hDS 1 i).continuousOn.mono hLU))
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
      have hMi : ‖Bder 1 i z‖ ≤ ∑ j, |M j| :=
        ((hM i z hz).trans (le_abs_self (M i))).trans
          (Finset.single_le_sum (f := fun j : Fin 4 => |M j|)
            (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
      have hpair : ‖(θ d z, θ' d z)‖ ≤ ‖θ d z‖ + ‖θ' d z‖ := by
        rw [Prod.norm_def]
        exact max_le_iff.mpr
          ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
      have hOp : ‖Bder 1 i z (θ d z, θ' d z)‖ ≤ (∑ j, |M j|) * (‖θ d z‖ + ‖θ' d z‖) :=
        ((Bder 1 i z).le_opNorm _).trans (mul_le_mul hMi hpair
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
  have heA {B : Set P} (hB : B ⊆ e.source) : AEMeasurable e (S.measure.restrict B) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono hB le_rfl)
  have hmapL : Measure.map e (S.measure.restrict V') = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume L hL (hLU.trans hUt)
  obtain ⟨lo, hi, hlo, hhi, _, hLow, _⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a L hL (hLU.trans hUt)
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
      (v : E4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1))
      (hv : Continuous v)
      (hsupp : Function.support v ⊆ L)
      (hvz : ∀ z ∈ L, ‖v z‖ ≤ C * (‖θ d z‖ + ‖θ' d z‖)) :
      (eLpNorm v 2 volume).toReal ≤ (2 * K₀.toReal) * ‖coreMap S SX hSX d‖ := by
    let x := coreMap S SX hSX d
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
  let flinear : (NativeCore →₀ ℝ) →ₗ[ℝ] (E4 → F) :=
    { toFun := f
      map_add' := by
        intro c d
        funext z
        simp only [f,θ,T,map_add,Submodule.coe_add,Pi.add_apply,smul_add]
      map_smul' := by
        intro c d
        funext z
        simp only [f,θ,T,map_smul,Submodule.coe_smul,Pi.smul_apply,smul_smul]
        rw [mul_comm]
        rfl }
  let fm (c : NativeCore →₀ ℝ) : MemLp (f c) 2 (volume : Measure E4) :=
    (hf c).continuous.memLp_of_hasCompactSupport (hsmooth c).2.1
  let dfm (c : NativeCore →₀ ℝ) (i : Fin 4) : MemLp (df c i) 2 (volume : Measure E4) :=
    (((hf c).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hdfL c i) hL.isClosed))
  let r := toLpLinear flinear fm
  let dr (i : Fin 4) := toLpLinear (derivativeLinear flinear hf i) (fun c => dfm c i)
  let J := r.extendOfNorm (coreMap S SX hSX)
  let D (i : Fin 4) := (dr i).extendOfNorm (coreMap S SX hSX)
  have hbound (c : NativeCore →₀ ℝ) : ‖r c‖ ≤ (2 * K₀.toReal) * ‖coreMap S SX hSX c‖ := by
    rw [show r c = (fm c).toLp (f c) from rfl,Lp.norm_toLp]
    exact hboundGlobal c _ (hf c).continuous (subset_closure.trans (hfL c))
      (fun z hz => (hframe c z hz).1)
  have hdbound (i : Fin 4) (c : NativeCore →₀ ℝ) :
      ‖dr i c‖ ≤ (2 * K₀.toReal) * ‖coreMap S SX hSX c‖ := by
    rw [show dr i c = (dfm c i).toLp (df c i) from rfl,Lp.norm_toLp]
    exact hboundGlobal c _ (((hf c).continuous_fderiv (by simp)).clm_apply continuous_const)
      (hdfL c i) (fun z hz => (hframe c z hz).2 i)
  have hJ (c : NativeCore →₀ ℝ) : J (coreMap S SX hSX c) = r c :=
    LinearMap.extendOfNorm_eq (coreMap_dense S SX hSX) ⟨_,hbound⟩ c
  have hD (c : NativeCore →₀ ℝ) (i : Fin 4) : D i (coreMap S SX hSX c) = dr i c :=
    LinearMap.extendOfNorm_eq (coreMap_dense S SX hSX) ⟨_,hdbound i⟩ c
  have hJval (c : NativeCore →₀ ℝ) : (fun z => J (coreMap S SX hSX c) z) =ᵐ[volume] f c := by
    rw [hJ]
    exact (fm c).coeFn_toLp
  have hDval (c : NativeCore →₀ ℝ) (i : Fin 4) :
      (fun z => D i (coreMap S SX hSX c) z) =ᵐ[volume] df c i := by
    rw [hD]
    exact (dfm c i).coeFn_toLp
  refine ⟨J,D,?_,?_,?_⟩
  · have ht : TotallyBounded (r '' {c | ‖coreMap S SX hSX c‖ ≤ 2}) := by
      apply compact_supported_euclidean_reads L hL f hf hfL _ ((2 * K₀.toReal) * 2) (by positivity)
      intro c hc
      constructor
      · exact (hboundGlobal c _ (hf c).continuous (subset_closure.trans (hfL c))
          (fun z hz => (hframe c z hz).1)).trans
          (mul_le_mul_of_nonneg_left hc (by positivity))
      · intro i
        exact (hboundGlobal c _ (((hf c).continuous_fderiv (by simp)).clm_apply continuous_const)
          (hdfL c i) (fun z hz => (hframe c z hz).2 i)).trans
          (mul_le_mul_of_nonneg_left hc (by positivity))
    apply compact_of_dense_coordinate_comparison (coreMap S SX hSX)
      (coreMap_dense S SX hSX) J r 1 zero_le_one ht
    intro c d
    rw [hJ,hJ,one_mul]
  · intro x i φ
    let dφ := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ
    have hc : IsClosed {x : SX | inner ℝ (D i x) (φ.toLp 2 volume) =
        -inner ℝ (J x) (dφ.toLp 2 volume)} :=
      isClosed_eq ((D i).continuous.inner continuous_const)
        ((J.continuous.inner continuous_const).neg)
    have hg : Set.range (coreMap S SX hSX) ⊆ {x : SX | inner ℝ (D i x) (φ.toLp 2 volume) =
        -inner ℝ (J x) (dφ.toLp 2 volume)} := by
      rintro _ ⟨c,rfl⟩
      exact smooth_pair_weak (f c) (hf c) (hsmooth c).2.1 _ _
        (hJval c) (hDval c) i φ
    exact (hc.closure_subset_iff.mpr hg) (coreMap_dense S SX hSX x)
  · intro c
    exact ⟨hf c,hfL c,hJval c,hDval c⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeOrdinaryBodyRead

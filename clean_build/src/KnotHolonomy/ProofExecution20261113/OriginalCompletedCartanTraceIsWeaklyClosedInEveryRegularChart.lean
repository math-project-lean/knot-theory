import KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanKernelHasItsActualWholeCurl
import KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 70000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open private Model4 from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private basis4 from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private dir from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chart_precompose_germ from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private coord_precompose_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private scalarCoordinate_chain from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private leviCivita_germ from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chartCoordinate_leviCivita from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private coefficient_readout zero_jet_is_coefficient from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private readout_pointTensor pointTensorOfReadout pointTensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_smul_fun first_weight from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private sectorAxis from KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open private contractTrace from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
open AdjointCoordinateDensity

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanTraceIsWeaklyClosedInEveryRegularChart
universe u


private theorem inverse_chart_control {A : Type*} [MeasurableSpace A]
    (c : A → Model 4) (g : Model 4 → A) (U : Set A) (T K : Set (Model 4))
    (μ : Measure A) (ρ : Model 4 → ℝ) (hU : MeasurableSet U)
    (hT : MeasurableSet T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : AEMeasurable c (μ.restrict U))
    (hg : AEMeasurable g (volume.restrict T)) (hi : ∀ q ∈ U, g (c q) = q)
    (hm : (μ.restrict U).map c =
      (volume.restrict T).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (hρ : ContinuousOn ρ T) (hp : ∀ z ∈ T, 0 < ρ z) :
    ∃ d : ℝ≥0∞, d ≠ ⊤ ∧ AEMeasurable g (volume.restrict K) ∧
      (volume.restrict K).map g ≤ d • μ := by
  let D := fun z => ENNReal.ofReal (ρ z)
  have ho : ContinuousOn (fun z => (ρ z)⁻¹) K :=
    (hρ.mono hKT).inv₀ fun z hz => (hp z (hKT hz)).ne'
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ho
  let d := ENNReal.ofReal B
  have hd : d ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν := (μ.restrict U).map c
  have ha : ν ≪ volume.restrict T := by
    rw [show ν = _ from hm]
    exact withDensity_absolutelyContinuous _ _
  have hg' : AEMeasurable g ν :=
    ⟨hg.mk g,hg.measurable_mk,hg.ae_eq_mk.filter_mono ha.ae_le⟩
  have hle : volume.restrict K ≤ d • ν := by
    have h1 : (fun _ => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K] d • D := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have h0 := hp z (hKT hz)
      have hB' : 1 ≤ B * ρ z := by
        apply (div_le_iff₀ h0).mp
        simpa [one_div,Real.norm_eq_abs,abs_of_pos h0] using hB z hz
      change 1 ≤ ENNReal.ofReal B * ENNReal.ofReal (ρ z)
      rw [← ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hB z hz))]
      exact ENNReal.one_le_ofReal.mpr hB'
    have h2 : ν.restrict K = (volume.restrict K).withDensity D := by
      rw [show ν = _ from hm,restrict_withDensity hK.measurableSet,
        Measure.restrict_restrict hK.measurableSet,inter_eq_self_of_subset_left hKT]
    calc
      volume.restrict K = (volume.restrict K).withDensity (fun _ => 1) := by
        rw [withDensity_const,one_smul]
      _ ≤ (volume.restrict K).withDensity (d • D) := withDensity_mono h1
      _ = d • ν.restrict K := by rw [withDensity_smul' d D hd,h2]
      _ ≤ d • ν := by
        intro s
        simp only [Measure.smul_apply,smul_eq_mul]
        gcongr
        exact Measure.restrict_le_self (μ := ν) (s := K)
  have hg'' : AEMeasurable g (d • ν) :=
    ⟨hg'.mk g,hg'.measurable_mk,hg'.ae_eq_mk.filter_mono Measure.smul_absolutelyContinuous.ae_le⟩
  refine ⟨d,hd,hg''.mono_measure hle,?_⟩
  calc
    (volume.restrict K).map g ≤ (d • ν).map g := Measure.map_mono_of_aemeasurable hle hg''
    _ = d • (μ.restrict U).map (g ∘ c) := by
      rw [Measure.map_smul, AEMeasurable.map_map_of_aemeasurable hg' hc]
      exact hg'
    _ = d • μ.restrict U := by
      rw [Measure.map_congr (show g ∘ c =ᵐ[μ.restrict U] id from
        (ae_restrict_mem hU).mono fun q hq => hi q hq), Measure.map_id]
    _ ≤ d • μ := by
      intro s
      simp only [Measure.smul_apply,smul_eq_mul]
      gcongr
      exact Measure.restrict_le_self (μ := μ) (s := U)


private theorem pulled_errors {A : Type*} [MeasurableSpace A] {V : Type*} [NormedAddCommGroup V]
    {μ : Measure A} {ν : Measure (Model 4)} {g : Model 4 → A}
    {d : ℝ≥0∞} (hd : d ≠ ⊤) (hg : AEMeasurable g ν) (hdens : ν.map g ≤ d • μ)
    (Y : ℕ → Lp V 2 μ) (X : Lp V 2 μ) (hy : Tendsto Y atTop (𝓝 X)) :
    ∃ F : ℕ → Lp ℝ 2 ν, Tendsto F atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ z ∂ν, F n z = ‖Y n (g z) - X (g z)‖ := by
  let y n := Y n - X
  let f n := fun z => ‖y n (g z)‖
  have hm n := (Lp.memLp (y n)).of_measure_le_smul hd hdens
  have h n : MemLp (f n) 2 ν := (MemLp.comp_of_map (hm n) hg).norm
  let F n := (h n).toLp (f n)
  have hcon : ∀ᵐ z ∂ν, ∀ n, y n (g z) = Y n (g z) - X (g z) := by
    apply ae_of_ae_map (p := fun q => ∀ n, y n q = Y n q - X q) hg
    apply (Measure.absolutelyContinuous_of_le_smul hdens).ae_le
    exact ae_all_iff.mpr fun n => Lp.coeFn_sub (Y n) X
  refine ⟨F,?_,fun n => ?_⟩
  · have hlim : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := by
      simpa [y] using (hy.sub (tendsto_const_nhds (x := X))).norm
    let C := d ^ (1/(2:ℝ≥0∞)).toReal
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) _ (show Tendsto (fun n => C.toReal * ‖y n‖)
      atTop (𝓝 0) by simpa using hlim.const_mul C.toReal)
    intro n
    have hb : eLpNorm (y n) 2 (ν.map g) ≤ C * eLpNorm (y n) 2 μ :=
      eLpNorm_le_of_measure_le_smul hdens
    have he : eLpNorm (f n) 2 ν = eLpNorm (y n) 2 (ν.map g) := by
      rw [eLpNorm_map_measure (hm n).aestronglyMeasurable hg]
      exact eLpNorm_norm _ ((hm n).aestronglyMeasurable.comp_aemeasurable hg)
    rw [show F n = (h n).toLp (f n) from rfl, Lp.norm_toLp, he, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [C,hd]) (Lp.eLpNorm_ne_top _)) hb
  · filter_upwards [(h n).coeFn_toLp,hcon] with z hz hh
    exact hz.trans (congrArg norm (hh n))

private theorem onCompactL2 {K : Set (Model 4)} (hK : IsCompact K)
    {f : Model 4 → ℝ} (hf : ContinuousOn f K) : MemLp f 2 (volume.restrict K) := by
  apply (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable hK.measurableSet)).mpr
  exact (hf.pow 2).integrableOn_compact hK

private theorem local_limit {K : Set (Model 4)} (hK : IsCompact K)
    (Z : ℕ → Lp ℝ 2 (volume.restrict K)) (hz : Tendsto Z atTop (𝓝 0))
    (s : ℕ → Model 4 → ℝ) (t : Model 4 → ℝ)
    (hs : ∀ n, ContinuousOn (s n) K)
    (C : ℝ) (hb : ∀ n, ∀ᵐ z ∂volume.restrict K, ‖s n z - t z‖ ≤ C * ‖Z n z‖) :
    MemLp t 2 (volume.restrict K) ∧
    ∀ ψ : Model 4 → ℝ, Continuous ψ → support ψ ⊆ K →
      Integrable (fun z => t z * ψ z) ∧
      Tendsto (fun n => ∫ z, s n z * ψ z) atTop (𝓝 (∫ z, t z * ψ z)) := by
  let μ := volume.restrict K
  obtain ⟨k,hk,hkz⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  have hn n := onCompactL2 hK (hs n)
  have ht : AEStronglyMeasurable t μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hn (k n)).aestronglyMeasurable) ?_
    filter_upwards [hkz,Lp.coeFn_zero ℝ 2 μ,ae_all_iff.mpr hb] with z hh he hb'
    rw [he] at hh
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb' (k n))
      (by simpa using hh.norm.const_mul C)
  have hdiff : MemLp (s 0 - t) 2 μ :=
    ((Lp.memLp (Z 0)).norm.const_mul C).mono' ((hn 0).aestronglyMeasurable.sub ht) (hb 0)
  have hm : MemLp t 2 μ := by simpa using (hn 0).sub hdiff
  let Y n := (hn n).toLp (s n)
  let X := hm.toLp t
  have hxy : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    apply squeeze_zero (fun n => norm_nonneg _) _ (show Tendsto (fun n => C * ‖Z n‖) atTop
        (𝓝 0) by simpa using hz.norm.const_mul C)
    intro n
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (Y n) X,(hn n).coeFn_toLp,hm.coeFn_toLp,hb n]
      with z he hy hx ht
    change Y n z = _ at hy
    change X z = _ at hx
    rwa [he,Pi.sub_apply,hy,hx]
  refine ⟨hm,fun ψ hψ hψ' => ?_⟩
  have hp := onCompactL2 hK hψ.continuousOn
  have hsupp (u : Model 4 → ℝ) : support (fun z => u z * ψ z) ⊆ K := by
    intro z hz
    exact hψ' (right_ne_zero_of_mul (show u z * ψ z ≠ 0 from hz))
  let B := hp.toLp ψ
  have hpair (u : Model 4 → ℝ) (hu : MemLp u 2 μ) :
      (∫ z, u z * ψ z) = inner ℝ (hu.toLp u) B := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun z hz => notMem_support.mp (fun hc => hz (hsupp u hc))), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hp.coeFn_toLp] with z he hf
    change B z = ψ z at hf
    rw [he,hf,Real.inner_apply,mul_comm]
  refine ⟨(integrableOn_iff_integrable_of_support_subset (hsupp t)).mp
    (hm.integrable_mul hp),?_⟩
  simp_rw [fun n => hpair (s n) (hn n),hpair t hm]
  exact hxy.inner (tendsto_const_nhds (x := B))



private theorem frameBound {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin p => V) W)
    (B : OrthonormalBasis (Fin 4) ℝ V) (X : Fin p → V) {C N : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i, ‖X i‖ ≤ C) (hn : 0 ≤ N)
    (hN : N ^ 2 = ∑ a : Fin p → Fin 4, ‖F (fun j => B (a j))‖ ^ 2) :
    ‖F X‖ ≤ ((Fintype.card (Fin p → Fin 4) : ℝ) * C ^ p) * N := by
  classical
  let u := fun (i : Fin p) (j : Fin 4) => B.repr (X i) j • B j
  have hu : X = fun i => ∑ j, u i j := funext fun i => (B.sum_repr (X i)).symm
  conv_lhs => rw [hu,F.map_sum (α := fun _ => Fin 4) u]
  apply le_trans (norm_sum_le _ _)
  have hbound (a : Fin p → Fin 4) : ‖F (fun i => u i (a i))‖ ≤ C ^ p * N := by
    dsimp only [u]
    rw [F.map_smul_univ, norm_smul, norm_prod]
    apply mul_le_mul _ _ (norm_nonneg _) (pow_nonneg hC _)
    · have h : ∀ i : Fin p, ‖B.repr (X i) (a i)‖ ≤ C := by
        intro i
        have hb := PiLp.norm_apply_le (B.repr (X i)) (a i)
        exact hb.trans ((le_of_eq (B.repr.norm_map (X i))).trans (hx i))
      simpa using (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin p)))
        (fun i _ => norm_nonneg _) (fun i _ => h i))
    · rw [← sq_le_sq₀ (norm_nonneg _) hn,hN]
      exact Finset.single_le_sum (f := fun b : Fin p → Fin 4 => ‖F (fun j => B (b j))‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hbound a)

private theorem trace_vanish {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (J a T W : ASDAdjoint.AdjointFiber V)
    (hw : ∀ s, ASDAdjoint.AdjointFiber.toEnd V W s =
      ASDAdjoint.AdjointFiber.toEnd V J (ASDAdjoint.AdjointFiber.toEnd V a s) -
      ASDAdjoint.AdjointFiber.toEnd V a (ASDAdjoint.AdjointFiber.toEnd V J s))
    (hc : ∀ s, ASDAdjoint.AdjointFiber.toEnd V J (ASDAdjoint.AdjointFiber.toEnd V T s) =
      ASDAdjoint.AdjointFiber.toEnd V T (ASDAdjoint.AdjointFiber.toEnd V J s)) :
    inner ℝ T W = 0 ∧ inner ℝ (originalAdjointCommutator V a T) J = 0 := by
  let c := fun (i j : Fin 4) => if i = 0 then if j = 0 then (1:ℝ) else 0 else 0
  have h0 (s : V) : ASDAdjoint.AdjointFiber.toEnd V 0 s = 0 := rfl
  have he : inner ℝ T W = 0 := by
    have h := contractTrace T W (fun _ => J) (fun _ => a) (fun _ => 0)
      (fun _ _ => 0) c (by intro i s; simp [hc s,h0]) (by intro s; simpa [c,h0] using hw s)
    simpa [c] using h
  refine ⟨he,?_⟩
  rw [real_inner_comm]
  have h := contractTrace J (originalAdjointCommutator V a T) (fun _ => a) (fun _ => T)
    (fun _ => W) (fun _ _ => 0) c (fun _ => hw) (by intro s; simp [c,h0]; rfl)
  simpa [c,he] using h


-- Tensor-pairing part of B3026:54-94,106-176,208-278; no integrated Green hypothesis.
private theorem chartPairRows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T : ASDAdjoint.CovariantTensor E 1) (W : ASDAdjoint.CovariantTensor E 0),
    ∀ (hT : CovariantSobolev.SmoothTensor ad T) (_hW : CovariantSobolev.SmoothTensor ad W),
    let D := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT
    ∀ a : P,
    let c := extChartAt (𝓡 4) a
    let Pj := fun (j : Fin 4) (z : Model 4) =>
      inner ℝ (W (c.symm z) 0) (T (c.symm z) ![chartFrame a z j])
    (∀ j : Fin 4, ContDiffOn ℝ ∞ (Pj j) c.target) ∧
    ∀ z ∈ c.target, ∀ i j : Fin 4,
      let q := c.symm z
      let X := chartFrame a z i
      let Y := chartFrame a z j
      dir (Pj j) z i - ∑ k : Fin 4, christoffel g a z k i j * Pj k z =
        inner ℝ (D q ![X,Y]) (W q 0) +
        inner ℝ (T q ![Y]) (DA.val (fun p => W p 0) q X)
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ad b r hGeom A DA T W hT hW
  let firstT := fun q : P => (T q).toContinuousLinearMap 0 0
  let τ : ASDAdjoint.Section E := fun q => W q 0
  have hτ : ASDAdjoint.SmoothSection E J τ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J W hW
  let firstW := DA.val τ
  let secondT := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT
  have hfst (q : P) (v : TangentSpace (𝓡 4) q) :
      firstT q v = T q (fun _ => v) := by
    change T q (Function.update 0 (0 : Fin 1) v) = _
    apply congrArg (T q)
    funext i
    fin_cases i
    simp
  let coord (a : P) (i : Fin 4) : CovariantSobolev.VectorField (n := 4) (M := P) :=
    nativeChartCoordinateField (𝓡 4) a (basis4 i)
  let α (a : P) (j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (τ q)
  let β (a : P) (i j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (firstW q (coord a i q))
  have hGerm (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (j : Fin 4) :
      ∃ Y : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ q in 𝓝 ((extChartAt (𝓡 4) a).symm z), Y q = coord a j q := by
    let c := extChartAt (𝓡 4) a
    exact original_local_smooth_section_has_global_germ
      (F := Model4) (V := TangentSpace (𝓡 4) (M := P)) c.source (isOpen_extChartAt_source a)
      (c.symm z) (c.map_target hz) (coord a j)
      (fun _ hq => (LeviCivitaSmooth.coordinateField_smoothAt a (basis4 j) hq).contMDiffWithinAt)
  have hFirstT (Y : CovariantSobolev.VectorField (n := 4) (M := P))
      (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P))) :
      ASDAdjoint.SmoothSection E J (fun q => firstT q (Y q)) := by
    have he : (fun q => firstT q (Y q)) = (fun q => T q (fun _ => Y q)) :=
      funext fun q => hfst q (Y q)
    rw [he]
    exact contMDiffOn_univ.mp
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT univ isOpen_univ
        (fun _ => Y) (fun _ => hY.contMDiffOn))
  have hAlpha (a : P) (j : Fin 4) : ContDiffOn ℝ ∞ (α a j) (extChartAt (𝓡 4) a).target := by
    intro z hz
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    let f : P → ℝ := fun q => inner ℝ (firstT q (Y q)) (τ q)
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
      (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          (fun q => firstT q (Y q)) τ (hFirstT Y hY) hτ).1
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with q hq
      simp only [f, hq]
    exact ((coord_precompose_smooth hf hz).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hDerivative (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (i j : Fin 4) :
      let q := (extChartAt (𝓡 4) a).symm z
      dir (α a j) z i - ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j * α a k z =
        inner ℝ (secondT q ![coord a i q, coord a j q]) (τ q) + β a i j z := by
    intro q
    obtain ⟨X,hX,hXg⟩ := hGerm a z hz i
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    have hXq : q ∈ {p : P | X p = coord a i p} := mem_of_mem_nhds hXg
    have hYq : q ∈ {p : P | Y p = coord a j p} := mem_of_mem_nhds hYg
    change X q = coord a i q at hXq
    change Y q = coord a j q at hYq
    let ξ : ASDAdjoint.Section E := fun y => firstT y (Y y)
    let f : P → ℝ := fun y => inner ℝ (ξ y) (τ y)
    obtain ⟨hf,hfDeriv⟩ :=
      same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          ξ τ (hFirstT Y hY) hτ
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with p hp
      simp only [f, ξ, hp]
    have hdir :
        dir (α a j) z i =
          inner ℝ (DA.val ξ q (X q)) (τ q) + β a i j z := by
      have hd := scalarCoordinate_chain a f z hz ((hf q).mdifferentiableAt (by simp)) (basis4 i)
      rw [he.fderiv_eq] at hd
      change mvfderiv (𝓡 4) f q (coord a i q) = dir (α a j) z i at hd
      rw [← hXq, hfDeriv] at hd
      simpa only [hXq, ξ, hYq, β, firstW] using hd.symm
    have hCJ :
        CovariantSobolev.leviCivitaFormula g Y X q =
          ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j • coord a k q := by
      rw [leviCivita_germ hXg hYg, chartCoordinate_leviCivita g a z hz i j]
      apply Finset.sum_congr rfl
      intro k _
      have h := nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 k) hz
      change coord a k q = chartFrame a z k at h
      rw [h]
    have hSecond :
        secondT q ![coord a i q, coord a j q] =
          DA.val ξ q (X q) - firstT q (CovariantSobolev.leviCivitaFormula g Y X q) := by
      rw [← hXq, ← hYq]
      change secondT q ![X q,Y q] = DA.val (fun p => firstT p (Y p)) q (X q) - _
      have he : (fun p => firstT p (Y p)) = (fun p => T p (fun _ => Y p)) :=
        funext fun p => hfst p (Y p)
      rw [he, hfst]
      have hd : ∀ i : Fin 2, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun x => (⟨x, (![X,Y] i) x⟩ : TangentBundle (𝓡 4) P)) q := by
        intro i
        fin_cases i
        · exact (hX q).mdifferentiableAt (by simp)
        · exact (hY q).mdifferentiableAt (by simp)
      have hstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
        E J g DA.val T hT q ![X,Y] hd
      have hev : (fun i : Fin 2 => (![X,Y] i) q) = ![X q,Y q] := by
        funext i; fin_cases i <;> rfl
      have htail (i : Fin 1) : ![X,Y] i.succ = Y := by
        fin_cases i; rfl
      have hup (i : Fin 1) : Function.update (fun _ : Fin 1 => Y) 0 (leviCivitaFormula g Y X) i =
          leviCivitaFormula g Y X := by
        fin_cases i; simp
      rw [hev] at hstep
      change AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q ![X q,Y q] = _
      rw [← hstep]
      simp only [covariantStep, htail, Matrix.cons_val_zero, Fin.sum_univ_one, hup]
    rw [hdir, hSecond, hCJ]
    rw [inner_sub_left]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
    change _ + β a i j z - (∑ k : Fin 4, christoffel g a z k i j * α a k z) =
      _ - (∑ k : Fin 4, christoffel g a z k i j * α a k z) + β a i j z
    ring
  intro D a c Pj
  have hc (z : Model 4) (hz : z ∈ c.target) (k : Fin 4) :
      coord a k (c.symm z) = chartFrame a z k :=
    nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 k) hz
  have hfirst (z : Model 4) (hz : z ∈ c.target) (k : Fin 4) :
      firstT (c.symm z) (coord a k (c.symm z)) =
        T (c.symm z) ![chartFrame a z k] := by
    rw [hc z hz,hfst]
    apply congrArg (T (c.symm z)); funext i; fin_cases i; rfl
  have hp (k : Fin 4) (z : Model 4) (hz : z ∈ c.target) : Pj k z = α a k z := by
    dsimp only [α]
    rw [hfirst z hz]
    exact real_inner_comm _ _
  refine ⟨fun j => (hAlpha a j).congr (hp j),?_⟩
  intro z hz i j q X Y
  have hne : Pj j =ᶠ[𝓝 z] α a j := (isOpen_extChartAt_target a).eventually_mem hz |>.mono (hp j)
  have h := hDerivative a z hz i j
  dsimp only [β] at h
  change fderiv ℝ (Pj j) z (basis4 i) - _ = _
  rw [hne.fderiv_eq]
  simp only [fun k => hp k z hz]
  rw [hfirst z hz,hc z hz i,hc z hz j] at h
  exact h


theorem the_same_actual_physical_axis_is_locally_square_integrable_and_weakly_closed :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (let H := S.endGeometry
     letI := H.fiberBundle
     letI := H.vectorBundle
     let F := ASDWeightedGauge.EndModel
     let V := ASDWeightedGauge.EndFiber E
     ∀ a : P, @Measurable P (F →L[ℝ] F) (borel P) (borel (F →L[ℝ] F))
       (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
         ((trivializationAt F V a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (Line : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral E S.endGeometry S.atlas g μ m Aref S.nativeEnd
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1) (incl : Ah → S.Configuration),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m (incl x) (b + readAh x)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (L₀ : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ x : Ah, L₀ x = 0 → (∀ᵐ q ∂μ, Comm (readAh x) q) →
    ∀ a₀ : P,
    let c := extChartAt (𝓡 4) a₀
    let α := fun (i : Fin 4) (z : Model 4) =>
      inner ℝ (J (c.symm z) 0) (readAh x (c.symm z) ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a₀ z i])
    let e₀ := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ K₀ : Set (Model 4), IsCompact K₀ → K₀ ⊆ c.target →
      ∀ i, MemLp (α i) 2 (volume.restrict K₀)) ∧
    ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
      ∀ i j : Fin 4, Integrable (fun z => α j z * fderiv ℝ ψ z (e₀ i)) ∧
        (∫ z, α j z * fderiv ℝ ψ z (e₀ i)) = (∫ z, α i z * fderiv ℝ ψ z (e₀ j)) := by
  classical
  intro K disk ν omega S hν hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hEnd hAb hWeight a U n Line e pr hN hpar b hrep hA
    inter central jAxis hAct Ah hX encAh readAh incl hEnc hReal hIncl Y L₀ hr Comm x hx hxComm a₀ c α e₀
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := originalFiberSmooth E
  let J := S.adjoint
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref.val.val Dref 1 m
  let jt := ASDDomains.jetMap E J S.atlas g μ Aref.val.val Dref 1 m
  let phys := fun (t : Core) => (fun q => φ q • t.val.val q : ASDAdjoint.CovariantTensor E 1)
  obtain ⟨δ,ρ,_,_,_,hfixed,happrox⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalFixedCartanDirectionsHaveTheirActualSmoothCore.the_same_actual_split_circle_has_a_dense_fixed_cartan_core
      K disk ν omega S hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA
      jAxis hAct Ah hX encAh readAh incl hEnc hReal hIncl
  obtain ⟨t,y,hlimY,hseq⟩ := happrox x ((hfixed x).mpr hxComm)
  have hy (i : ℕ) : (y i).val = jt (t i) := (hseq i).1
  have hc (i : ℕ) (q : P) : Comm (phys (t i)) q := (hseq i).2.2.2.2.2 q
  obtain ⟨W,hWact,hW,_,hWnorm,_,hDW⟩ := @sectorAxis K disk ν omega S hGeom hTan hAdj
    hAb hWeight a U n Line e hN hpar b hrep hA
  have hwj : W = jAxis := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro u
    rw [Subsingleton.elim u 0]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    exact (hWact q w).trans (hAct q w).symm
  subst W
  obtain ⟨i₁,hi,hcurl⟩ :=
    @OriginalCompletedCartanKernelHasItsActualWholeCurl.the_same_actual_completed_cartan_kernel_has_zero_full_curl
      K disk ν omega S hν hGeom hTan hAdj hEnd hAb hWeight a U n Line e hN hpar b hrep hA
      jAxis hAct Ah hX encAh readAh incl hEnc hReal hIncl Y L₀ hr x hx hxComm
  -- B3096:263-293,554-559: the same two continuous projections.
  let Tensor := ASDAdjoint.CovariantTensor E
  let V := ASDAdjoint.Fiber E
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  have hm : 4 ≤ m := hGeom.order_admissible
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E J g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E J g Dref.val T q
  let XT := ASDLinearization.SourceSpace μ m
  let j₁ : Fin (m+1) := ⟨1, by omega⟩
  let in₀ : XT →L[ℝ] Lp (Val 1) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m+1))
  let in₁ : XT →L[ℝ] Lp (Val 2) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ j₁
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q =
        coeff (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [coeff,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad basis q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl
  have hj : Tendsto (fun i => (y i).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hlimY
  have h0 : Tendsto (fun i => in₀ (y i).val) atTop (𝓝 (in₀ x.val)) :=
    (in₀.continuous.tendsto x.val).comp hj
  have h1 : Tendsto (fun i => in₁ (y i).val) atTop (𝓝 (in₁ x.val)) :=
    (in₁.continuous.tendsto x.val).comp hj
  have hcast (i : Fin (m+1)) (h : i.val = 1) (q : P) :
      cast (congrArg (fun j : ℕ => CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 1 j) h) ((WithLp.ofLp x.val i) q) = in₁ x.val q := by
    have hi' : i = j₁ := Fin.ext h
    subst i
    rfl
  have hread (q : P) {p : ℕ} (T : Tensor p) :
      pointTensorOfReadout E J g q p (coeff T q) = T q :=
    (congrArg (pointTensorOfReadout E J g q p) (coeff_eq T q)).trans (pointTensor_readout E J g q p _)
  let T := fun i => (t i).val.val
  have ht i : CovariantSobolev.SmoothTensor ad (T i) := (t i).val.property.1
  let DT := fun i => firstRef 1 (T i) (ht i)
  have hreadY (i : ℕ) : ∀ᵐ q ∂μ, in₀ (y i).val q = readLin 1 q (T i q) ∧
      in₁ (y i).val q = readLin 2 q (DT i q) := by
    have hj₀ : ∀ᵐ q ∂μ, in₀ (y i).val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) (T i) 0 q := by
      rw [hy]
      exact ((t i).val.property.2 (0 : Fin (m+1))).coeFn_toLp
    have hj₁ : ∀ᵐ q ∂μ, in₁ (y i).val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) (T i) 1 q := by
      rw [hy]
      exact ((t i).val.property.2 j₁).coeFn_toLp
    filter_upwards [hj₀,hj₁] with q hq hk
    exact ⟨hq.trans ((jet_zero _ _).trans (coeff_eq _ _)),
      hk.trans ((j1_read 1 (T i) (ht i) q).trans (coeff_eq _ _))⟩
  let pair (q : P) (u : Adj q) := inner ℝ u (jAxis q 0)
  let F (q : P) (X Z : Tan q)
      (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (Adj q))
      (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (Adj q)) :=
    mvfderiv (𝓡 4) φ q X • A ![Z] + φ q • B ![X,Z]
  have hlimRow : ∀ᵐ q ∂μ,
      ∃ (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan q) (Adj q))
        (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan q) (Adj q)),
        readLin 1 q A = in₀ x.val q ∧ readLin 2 q B = in₁ x.val q ∧
        readAh x q = φ q • A ∧
        ∀ X Z : Tan q, pair q (F q X Z A B) = pair q (F q Z X A B) := by
    have hxr : ∀ᵐ q ∂μ, coeff (readAh x) q = φ q • in₀ x.val q := by
      have h := hReal x
      change ∀ᵐ q ∂μ, coeff (readAh x) q = φ q • in₀ (encAh x).val q at h
      rwa [hEnc] at h
    filter_upwards [hcurl,hxr,hxComm] with q hh hr hc'
    obtain ⟨A,B,hA,hB,hrow⟩ := hh
    change readLin 1 q A = in₀ x.val q at hA
    replace hB : readLin 2 q B = in₁ x.val q := hB.trans (hcast i₁ hi q)
    have hv : readAh x q = φ q • A := by
      rw [← hread q (readAh x),hr,← hA,map_smul]
      exact congrArg (φ q • ·) (pointTensor_readout E J g q 1 A)
    refine ⟨A,B,hA,hB,hv,?_⟩
    intro X Z
    have hz (X Z : Tan q) : inner ℝ
        (originalAdjointCommutator (E.Fiber q) (b q ![X]) (φ q • A ![Z])) (jAxis q 0) = 0 := by
      have h := hc' Z
      rw [hv] at h
      exact (trace_vanish (jAxis q 0) (b q ![X]) (φ q • A ![Z]) _ (hDW q X) h).2
    have he := congrArg (fun u => inner ℝ u (jAxis q 0)) (sub_eq_zero.mp (hrow X Z))
    have hcanc (V W : Tan q) :
        inner ℝ (F q V W A B + originalAdjointCommutator (E.Fiber q)
          (b q ![V]) (φ q • A ![W])) (jAxis q 0) = pair q (F q V W A B) := by
      rw [inner_add_left,hz V W,add_zero] <;> rfl
    exact (hcanc X Z).symm.trans (he.trans (hcanc Z X))

  let Sₙ (l : ℕ) (j : Fin 4) (z : Model 4) :=
    inner ℝ (jAxis (c.symm z) 0) (phys (t l) (c.symm z) ![chartFrame a₀ z j])
  have hs l := chartPairRows S hGeom Aref Dref (phys (t l)) jAxis
    (smooth_smul_fun E J φ hφsm (T l) (ht l)) hW a₀
  have hsmooth l j : ContDiffOn ℝ ∞ (Sₙ l j) c.target := (hs l).1 j
  have hcont (l : ℕ) (j i : Fin 4) :
      ContinuousOn (fun z => fderiv ℝ (Sₙ l j) z (e₀ i)) c.target := by
    exact ((hsmooth l j).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target a₀)
      (by simp)).clm_apply continuousOn_const
  let δ (l : ℕ) (i j : Fin 4) (z : Model 4) :=
    fderiv ℝ (Sₙ l j) z (e₀ i) - fderiv ℝ (Sₙ l i) z (e₀ j)
  have hΓ (z : Model 4) (k i j : Fin 4) :
      christoffel g a₀ z k j i = christoffel g a₀ z k i j := by
    have hsym (l j : Fin 4) :
        (fun u => chartMetric g a₀ u l j) = (fun u => chartMetric g a₀ u j l) :=
      funext fun u => g.symmetric _ _ _
    unfold christoffel
    congr 1
    apply Finset.sum_congr rfl; intro l _
    rw [hsym l i,hsym j l,hsym j i,add_comm]
  have hd (l : ℕ) (z : Model 4) (hz : z ∈ c.target) (i j : Fin 4) :
      let q := c.symm z
      let X := chartFrame a₀ z i
      let Z := chartFrame a₀ z j
      δ l i j z = pair q (F q X Z (T l q) (DT l q)) - pair q (F q Z X (T l q) (DT l q)) := by
    intro q X Z
    have h (i j : Fin 4) :
        fderiv ℝ (Sₙ l j) z (e₀ i) - ∑ k : Fin 4, christoffel g a₀ z k i j * Sₙ l k z =
          pair q (F q (chartFrame a₀ z i) (chartFrame a₀ z j) (T l q) (DT l q)) := by
      let u := chartFrame a₀ z i
      let v := chartFrame a₀ z j
      let xy := ![u,v]
      have hw := first_weight S φ hφsm (T l) (ht l) q xy
      have ht' : (fun k : Fin 1 => xy k.succ) = ![v] := by funext k; fin_cases k; rfl
      rw [ht'] at hw
      have he := (trace_vanish (jAxis q 0) (b q ![u]) (phys (t l) q ![v]) _
        (hDW q u) (hc l q v)).1
      have h := (hs l).2 z hz i j
      exact h.trans ((congrArg₂ (· + ·) (congrArg (pair q) hw) he).trans (add_zero _))
    have hji := h j i
    simp only [fun k => hΓ z k i j] at hji
    exact (sub_sub_sub_cancel_right _ _ _).symm.trans (congrArg₂ (· - ·) (h i j) hji)
  have hn : ∀ q, ‖φ q‖ ≤ 1 := by
    intro q
    obtain ⟨hp,hle⟩ := hWeight.1.2.1 q
    rwa [Real.norm_eq_abs,abs_of_pos hp]
  have hc' := isOpen_extChartAt_target (I := 𝓡 4) a₀
  have hsrc := isOpen_extChartAt_source (I := 𝓡 4) a₀

  have hlimits (K₀ : Set (Model 4)) (hk : IsCompact K₀) (hk' : K₀ ⊆ c.target) :
      (∀ j, MemLp (α j) 2 (volume.restrict K₀) ∧
        ∀ ψ : Model 4 → ℝ, Continuous ψ → support ψ ⊆ K₀ →
          Integrable (fun z => α j z * ψ z) ∧
          Tendsto (fun l => ∫ z, Sₙ l j z * ψ z) atTop (𝓝 (∫ z, α j z * ψ z))) ∧
      ∀ i j, ∀ ψ : Model 4 → ℝ, Continuous ψ → support ψ ⊆ K₀ →
        Tendsto (fun l => ∫ z, δ l i j z * ψ z) atTop (𝓝 0) := by
    let ν₀ : Measure (Model 4) := volume.restrict K₀
    obtain ⟨d,hdne,hg,hdens⟩ := inverse_chart_control c c.symm c.source c.target K₀ μ
      (AdjointCoordinateDensity.density G g a₀) hsrc.measurableSet hc'.measurableSet hk hk'
      ((continuousOn_extChartAt (I := 𝓡 4) a₀).aemeasurable hsrc.measurableSet)
      ((continuousOn_extChartAt_symm (I := 𝓡 4) a₀).aemeasurable hc'.measurableSet) (fun _ hq => c.left_inv hq)
      (metricVolume_map_density g a₀ μ hGeom.volume) (density_contDiffOn g a₀).continuousOn
      (density_pos g a₀)
    obtain ⟨Z₀,hZ₀,eZ₀⟩ := pulled_errors hdne hg hdens _ _ h0
    obtain ⟨Z₁,hZ₁,eZ₁⟩ := pulled_errors hdne hg hdens _ _ h1
    have hpull {p : P → Prop} (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z ∂ν₀, p (c.symm z) :=
      ae_of_ae_map hg ((Measure.absolutelyContinuous_of_le_smul hdens).ae_le hp)
    let M := fun (z : Model 4) (i : Fin 4) => chartMetric g a₀ z i i
    let N := fun (z : Model 4) (i : Fin 4) => fderiv ℝ (φ ∘ c.symm) z (e₀ i)
    have hmM : ContinuousOn M K₀ := by
      apply continuousOn_pi.mpr
      intro i
      exact (ChartMetricCoefficients.chartMetric_smooth g a₀ i i).continuousOn.mono hk'
    have hφc : ContDiffOn ℝ ∞ (φ ∘ c.symm) c.target :=
      fun z hz => (coord_precompose_smooth hφsm hz).contDiffWithinAt
    have hmN : ContinuousOn N K₀ := by
      apply continuousOn_pi.mpr
      intro i
      exact ((hφc.continuousOn_fderiv_of_isOpen hc' (by simp)).clm_apply continuousOn_const).mono hk'
    obtain ⟨C₀,hC₀⟩ := hk.exists_bound_of_continuousOn hmM
    obtain ⟨C₁,hC₁⟩ := hk.exists_bound_of_continuousOn hmN
    let C := |C₀| + 1
    let B := fun p : ℕ => (Fintype.card (Fin p → Fin 4) : ℝ) * C ^ p
    have hC : 0 ≤ C := by unfold C; positivity
    have hB p : 0 ≤ B p := by unfold B; positivity
    have hφ' (z : Model 4) (hz : z ∈ K₀) (i : Fin 4) :
        ‖mvfderiv (𝓡 4) φ (c.symm z) (chartFrame a₀ z i)‖ ≤ |C₁| := by
      have hh := scalarCoordinate_chain a₀ φ z (hk' hz) ((hφsm _).mdifferentiableAt (by simp)) (basis4 i)
      rw [nativeChartCoordinateField_inverseChart (𝓡 4) a₀ (basis4 i) (hk' hz)] at hh
      change mvfderiv (𝓡 4) φ (c.symm z) (chartFrame a₀ z i) = N z i at hh
      rw [hh]
      exact (norm_le_pi_norm (N z) i).trans ((hC₁ z hz).trans (le_abs_self _))
    have hb (z : Model 4) (hz : z ∈ K₀) (p : ℕ) (u : Fin p → Fin 4)
        (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => Tan (c.symm z)) (Adj (c.symm z))) :
        ‖A (fun i => chartFrame a₀ z (u i))‖ ≤ B p * ‖readLin p (c.symm z) A‖ := by
      let q := c.symm z
      let X := fun i => (toNative g q).symm (chartFrame a₀ z (u i))
      have hX' (i : Fin p) : ‖X i‖ ≤ C := by
        have hXsq : ‖X i‖ ^ 2 = M z (u i) := norm_sq_eq_g g q (X i)
        have he := (norm_le_pi_norm (M z) (u i)).trans (hC₀ z hz)
        have hh : M z (u i) ≤ |C₀| := le_trans (le_abs_self _) (he.trans (le_abs_self _))
        unfold C
        nlinarith [sq_nonneg (‖X i‖-1)]
      exact frameBound (physicalTensor g q A) (CFCMetricReadout.originalMetricONB g q)
        X hC hX' (norm_nonneg _) (CFCMetricReadout.originalTensorReadout_norm_sq
          (V := Adj) ad g q basis (CFCMetricReadout.originalMetricONB g q) A)
    have hb1 (z : Model 4) (hz : z ∈ K₀) (j : Fin 4)
        (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Tan (c.symm z)) (Adj (c.symm z))) :
        ‖A ![chartFrame a₀ z j]‖ ≤ B 1 * ‖readLin 1 (c.symm z) A‖ := by
      have h := hb z hz 1 ![j] A
      rwa [show (fun i : Fin 1 => chartFrame a₀ z (![j] i)) = ![chartFrame a₀ z j] by
        funext i; fin_cases i; rfl] at h
    have hb2 (z : Model 4) (hz : z ∈ K₀) (i j : Fin 4)
        (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Tan (c.symm z)) (Adj (c.symm z))) :
        ‖A ![chartFrame a₀ z i,chartFrame a₀ z j]‖ ≤ B 2 * ‖readLin 2 (c.symm z) A‖ := by
      have h := hb z hz 2 ![i,j] A
      rwa [show (fun k : Fin 2 => chartFrame a₀ z (![i,j] k)) =
          ![chartFrame a₀ z i,chartFrame a₀ z j] by funext k; fin_cases k <;> rfl] at h
    constructor
    · intro j
      apply local_limit hk Z₀ hZ₀ (fun l => Sₙ l j) (α j)
        (fun l => (hsmooth l j).continuousOn.mono hk') (B 1)
      intro l
      filter_upwards [ae_restrict_mem hk.measurableSet,hpull hlimRow,hpull (hreadY l),eZ₀ l]
        with z hz hl hy he
      obtain ⟨A,B',hA,_,hr,_⟩ := hl
      let q := c.symm z
      let Z := chartFrame a₀ z j
      have hb' : ‖(T l q - A) ![Z]‖ ≤ B 1 * ‖Z₀ l z‖ := by
        rw [he,norm_norm,hy.1,← hA,← map_sub (readLin 1 (c.symm z)) (T l (c.symm z)) A]
        exact hb1 z hz j (T l q - A)
      change ‖inner ℝ (jAxis q 0) ((φ q • T l q) ![Z]) -
        inner ℝ (jAxis q 0) (readAh x q ![Z])‖ ≤ _
      rw [hr,← inner_sub_right,← ContinuousMultilinearMap.sub_apply,← smul_sub,
        ContinuousMultilinearMap.smul_apply]
      apply le_trans (norm_inner_le_norm _ _)
      rw [hWnorm,one_mul,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans hb'
    · intro i j ψ hψ hψ'
      let Z := fun l => Z₀ l + Z₁ l
      have hZ : Tendsto Z atTop (𝓝 0) := by simpa [Z] using hZ₀.add hZ₁
      let C' := |C₁| * B 1 + B 2
      have hsδ l : ContinuousOn (δ l i j) K₀ := ((hcont l j i).sub (hcont l i j)).mono hk'
      suffices hbδ : ∀ l, ∀ᵐ z ∂ν₀, ‖δ l i j z - (0 : ℝ)‖ ≤ (C' + C') * ‖Z l z‖ by
        simpa using (local_limit hk Z hZ (fun l => δ l i j) (fun _ => 0)
          hsδ (C'+C') hbδ).2 ψ hψ hψ'
      intro l
      filter_upwards [ae_restrict_mem hk.measurableSet,hpull hlimRow,hpull (hreadY l),
        Lp.coeFn_add (Z₀ l) (Z₁ l), eZ₀ l, eZ₁ l] with z hz hl hy he he₀ he₁
      obtain ⟨A,B',hA,hB',_,hr⟩ := hl
      let q := c.symm z
      have hZeq : ‖Z l z‖ = ‖readLin 1 q (T l q - A)‖ + ‖readLin 2 q (DT l q - B')‖ := by
        change Z l z = _ at he
        rw [he,Pi.add_apply,he₀,he₁,hy.1,hy.2,← hA,← hB',
          ← map_sub (readLin 1 (c.symm z)) (T l (c.symm z)) A,
          ← map_sub (readLin 2 (c.symm z)) (DT l (c.symm z)) B',
          Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hstep (i j : Fin 4) :
          let X := chartFrame a₀ z i
          let V' := chartFrame a₀ z j
          ‖pair q (F q X V' (T l q) (DT l q)) - pair q (F q X V' A B')‖ ≤ C' * ‖Z l z‖ := by
        intro X V'
        have hT : ‖(T l q - A) ![V']‖ ≤ B 1 * ‖Z l z‖ :=
          (hb1 z hz j (T l q - A)).trans (by rw [hZeq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (hB 1))
        have hD : ‖(DT l q - B') ![X,V']‖ ≤ B 2 * ‖Z l z‖ :=
          (hb2 z hz i j (DT l q - B')).trans (by rw [hZeq]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (hB 2))
        dsimp only [F,pair]
        rw [← inner_sub_left,add_sub_add_comm,← smul_sub,← smul_sub,
          ← ContinuousMultilinearMap.sub_apply,← ContinuousMultilinearMap.sub_apply]
        apply le_trans (norm_inner_le_norm _ _)
        rw [hWnorm,mul_one]
        apply le_trans (norm_add_le _ _)
        rw [norm_smul,norm_smul]
        unfold C'
        rw [add_mul,mul_assoc]
        exact add_le_add (mul_le_mul (hφ' z hz i) hT (norm_nonneg _) (abs_nonneg _))
          ((mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans hD)
      rw [sub_zero,hd l z (hk' hz),add_mul]
      have h := norm_sub_le _ _ |>.trans (add_le_add (hstep i j) (hstep j i))
      rw [sub_sub_sub_comm,hr,sub_self,sub_zero] at h
      exact h

  refine ⟨fun K hk hs j => ((hlimits K hk hs).1 j).1,?_⟩
  intro ψ hψ hψ' hsupp i j
  let K₀ := tsupport ψ
  obtain ⟨ha,hd⟩ := hlimits K₀ hψ' hsupp
  let U := fun i z => fderiv ℝ ψ z (e₀ i)
  have hu i : Continuous (U i) := ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsu i : support (U i) ⊆ K₀ := by
    intro z hz
    by_contra h
    apply hz
    unfold U
    rw [fderiv_of_notMem_tsupport ℝ h]
    rfl
  obtain ⟨hi,hli⟩ := (ha j).2 (U i) (hu i) (hsu i)
  obtain ⟨hj,hlj⟩ := (ha i).2 (U j) (hu j) (hsu j)
  refine ⟨hi,sub_eq_zero.mp ?_⟩
  have hδ := hd i j ψ hψ.continuous (subset_tsupport ψ)
  apply tendsto_nhds_unique (hli.sub hlj)
  have hh (f g : Model 4 → ℝ) (hf : ContinuousOn f K₀) (hg : Continuous g)
      (hsg : support g ⊆ K₀) : Integrable (fun z => f z * g z) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := K₀) (by
      intro z hz; exact hsg (right_ne_zero_of_mul (show f z * g z ≠ 0 from hz)))).mp
    exact (hf.mul hg.continuousOn).integrableOn_compact hψ'
  have hint (l : ℕ) (i j : Fin 4) :
      Integrable (fun z => fderiv ℝ (Sₙ l j) z (e₀ i) * ψ z) :=
    hh _ _ ((hcont l j i).mono hsupp) hψ.continuous (subset_tsupport ψ)
  have hibp (l : ℕ) (i j : Fin 4) : (∫ z, Sₙ l j z * U i z) =
      -(∫ z, fderiv ℝ (Sₙ l j) z (e₀ i) * ψ z) := by
    have hf := (hsmooth l j).continuousOn.mono hsupp
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint l i j)
      (hh _ _ hf (hu i) (hsu i)) (hh _ _ hf hψ.continuous (subset_tsupport ψ))
      (fun z hz => ((hsmooth l j).contDiffAt (hc'.mem_nhds (hsupp hz))).differentiableAt (by simp))
      (fun z _ => hψ.differentiable (by simp) z)
  apply (show Tendsto (fun l => -(∫ z, δ l i j z * ψ z)) atTop (𝓝 0) by
    simpa using hδ.neg).congr'
  filter_upwards with l
  simp only [δ,sub_mul,integral_sub (hint l i j) (hint l j i),hibp]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalCompletedCartanTraceIsWeaklyClosedInEveryRegularChart

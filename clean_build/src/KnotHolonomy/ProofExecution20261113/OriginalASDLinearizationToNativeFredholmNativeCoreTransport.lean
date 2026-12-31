import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/






section ActualCoverFirstJetH1Limit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem full_cover_finite_norm_sum_L2_tendsto_zero
    {I : Type*} [Fintype I] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure (Model 4)) (f : I → ℕ → Model 4 → F)
    (hf : ∀ i n, AEStronglyMeasurable (f i n) mu)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (f i n) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => ∑ i : I, ‖f i n z‖) 2 mu) atTop (𝓝 0) := by
  have hnorm (i : I) : Tendsto (fun n => eLpNorm (fun z => ‖f i n z‖) 2 mu) atTop (𝓝 0) := by
    have he (n : ℕ) : eLpNorm (fun z => ‖f i n z‖) 2 mu = eLpNorm (f i n) 2 mu :=
      eLpNorm_norm (f i n) (hf i n)
    simpa only [he] using ht i
  have h := full_cover_finite_clm_L2_tendsto_zero mu (fun _ : I => ContinuousLinearMap.id ℝ ℝ)
    (fun i n z => ‖f i n z‖) (fun i n => (hf i n).norm) hnorm
  simpa only [ContinuousLinearMap.id_apply] using h

theorem actual_original_cover_first_jet_tensor_H1_zero_limit
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (mu : Measure (Model 4))
    (theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ n, ContDiffOn ℝ ∞ (theta n)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hv : ∀ n, MemLp (theta n) 2 (mu.restrict L))
    (hd : ∀ n (i : Fin 4), MemLp
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L))
    (hlim : Tendsto (fun n => eLpNorm (theta n) 2 (mu.restrict L)) atTop (𝓝 0))
    (hdlim : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (actualOriginalCoverFirstJetTensor S hGeom s p B (theta n))
      2 (mu.restrict L)) atTop (𝓝 0) := by
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨M,_,hbound⟩ := actual_original_cover_first_jet_tensor_compact_bound S hGeom s p B hB L hL hLU
  let a : Fin 5 → ℕ → Model 4 →
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel :=
    Fin.cons theta (fun i n z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i))
  have ha : ∀ i n, AEStronglyMeasurable (a i n) (mu.restrict L) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun n => (hv n).aestronglyMeasurable
    · exact fun n => (hd n j).aestronglyMeasurable
  have hla : ∀ i, Tendsto (fun n => eLpNorm (a i n) 2 (mu.restrict L)) atTop (𝓝 0) := by
    intro i
    exact Fin.cases hlim (fun j => hdlim j) i
  let g := fun n z => ∑ i : Fin 5, ‖a i n z‖
  have hg : Tendsto (fun n => eLpNorm (g n) 2 (mu.restrict L)) atTop (𝓝 0) :=
    full_cover_finite_norm_sum_L2_tendsto_zero (mu.restrict L) a ha hla
  have hm (n : ℕ) : MemLp (actualOriginalCoverFirstJetTensor S hGeom s p B (theta n))
      2 (mu.restrict L) :=
    actual_original_cover_first_jet_tensor_memLp_on_compact S hGeom s p B hB L hL hLU mu
      (theta n) (htheta n) (hv n) (hd n)
  have hb (n : ℕ) : eLpNorm (actualOriginalCoverFirstJetTensor S hGeom s p B (theta n))
      2 (mu.restrict L) ≤ ENNReal.ofReal M * eLpNorm (g n) 2 (mu.restrict L) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm n).aestronglyMeasurable ?_ 2
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    have hg0 : 0 ≤ g n z := Finset.sum_nonneg fun i _ => (a i n z).opNorm_nonneg
    have hgeq : g n z = (∑ i : Fin 4,
        ‖fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) + ‖theta n z‖ := by
      change (∑ i : Fin 5, ‖a i n z‖) = _
      rw [Fin.sum_univ_succ]
      change ‖theta n z‖ + (∑ i : Fin 4,
        ‖fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)‖) = _
      exact add_comm _ _
    rw [Real.norm_eq_abs,abs_of_nonneg hg0,hgeq]
    exact hbound (theta n) z hz
  have hupper : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (g n) 2 (mu.restrict L))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le) hb

run_cmd recordBoundary "ACTUAL_SAME_FULL_COVER_FIRST_JET_H1_ZERO_LIMIT_END"
#print axioms full_cover_finite_norm_sum_L2_tendsto_zero
#print axioms actual_original_cover_first_jet_tensor_H1_zero_limit

end ActualCoverFirstJetH1Limit


section ActualCoverFirstJetH1Convergence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_cover_first_jet_tensor_sub_at
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (theta psi : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (z : Model 4) (htheta : DifferentiableAt ℝ theta z) (hpsi : DifferentiableAt ℝ psi z) :
    actualOriginalCoverFirstJetTensor S hGeom s p B (fun w => theta w - psi w) z =
      actualOriginalCoverFirstJetTensor S hGeom s p B theta z -
      actualOriginalCoverFirstJetTensor S hGeom s p B psi z := by
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  unfold actualOriginalCoverFirstJetTensor
  rw [← map_sub]
  congr 1
  funext alpha
  have hder : fderiv ℝ (fun w => theta w - psi w) z =
      fderiv ℝ theta z - fderiv ℝ psi z := fderiv_fun_sub (𝕜 := ℝ) (f := theta) (g := psi) (x := z) htheta hpsi
  rw [hder]
  simp only [sub_apply,Pi.sub_apply,map_sub,smul_sub,Finset.sum_sub_distrib]
  abel

theorem actual_original_cover_first_jet_tensor_H1_convergence
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (mu : Measure (Model 4))
    (theta : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (psi : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (htheta : ∀ n, ContDiffOn ℝ ∞ (theta n)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hpsi : ContDiffOn ℝ ∞ psi
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hv : ∀ n, MemLp (theta n) 2 (mu.restrict L)) (hvpsi : MemLp psi 2 (mu.restrict L))
    (hd : ∀ n (i : Fin 4), MemLp
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L))
    (hdpsi : ∀ i : Fin 4, MemLp
      (fun z => fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L))
    (hlim : Tendsto (fun n => eLpNorm (fun z => theta n z - psi z) 2 (mu.restrict L)) atTop (𝓝 0))
    (hdlim : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z =>
      actualOriginalCoverFirstJetTensor S hGeom s p B (theta n) z -
      actualOriginalCoverFirstJetTensor S hGeom s p B psi z) 2 (mu.restrict L)) atTop (𝓝 0) := by
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hthetaD (n : ℕ) (z : Model 4) (hz : z ∈ U) : DifferentiableAt ℝ (theta n) z := by
    have hsm : ContDiffAt ℝ ∞ (theta n) z := (htheta n).contDiffAt (hU.mem_nhds hz)
    exact hsm.differentiableAt (by simp)
  have hpsiD (z : Model 4) (hz : z ∈ U) : DifferentiableAt ℝ psi z := by
    have hsm : ContDiffAt ℝ ∞ psi z := hpsi.contDiffAt (hU.mem_nhds hz)
    exact hsm.differentiableAt (by simp)
  let delta := fun n z => theta n z - psi z
  have hdf (n : ℕ) (i : Fin 4) :
      (fun z => fderiv ℝ (delta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =ᵐ[mu.restrict L]
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    change (fderiv ℝ (fun w => theta n w - psi w) z) _ = _
    have hder : fderiv ℝ (fun w => theta n w - psi w) z =
        fderiv ℝ (theta n) z - fderiv ℝ psi z :=
      fderiv_fun_sub (𝕜 := ℝ) (f := theta n) (g := psi) (x := z)
        (hthetaD n z (hLU hz)) (hpsiD z (hLU hz))
    rw [hder,sub_apply]
  have hdelta : Tendsto (fun n => eLpNorm
      (actualOriginalCoverFirstJetTensor S hGeom s p B (delta n)) 2 (mu.restrict L)) atTop (𝓝 0) := by
    apply actual_original_cover_first_jet_tensor_H1_zero_limit S hGeom s p B hB L hL hLU mu delta
      (fun n => (htheta n).sub hpsi) (fun n => (hv n).sub hvpsi) ?_ hlim ?_
    · exact fun n i => (memLp_congr_ae (hdf n i)).mpr ((hd n i).sub (hdpsi i))
    · intro i
      exact (hdlim i).congr' (Eventually.of_forall fun n => (eLpNorm_congr_ae (hdf n i)).symm)
  apply hdelta.congr'
  apply Eventually.of_forall
  intro n
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
  exact actual_original_cover_first_jet_tensor_sub_at S hGeom s p B (theta n) psi z
    (hthetaD n z (hLU hz)) (hpsiD z (hLU hz))

run_cmd recordBoundary "ACTUAL_SAME_FULL_COVER_FIRST_JET_H1_CONVERGENCE_END"
#print axioms actual_original_cover_first_jet_tensor_sub_at
#print axioms actual_original_cover_first_jet_tensor_H1_convergence

end ActualCoverFirstJetH1Convergence


section ActualNativeTensorDifferenceCoverBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_tensor_raw_cover_read_sub
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ)
    (T U : ASDAdjoint.CovariantTensor E p)
    (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) :
    actualOriginalNativeTensorRawCoverRead E C p (fun q => T q - U q) z.val =
      actualOriginalNativeTensorRawCoverRead E C p T z.val -
      actualOriginalNativeTensorRawCoverRead E C p U z.val := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  ext v
  simp only [sub_apply,actual_original_native_tensor_raw_cover_read_apply,map_sub]

theorem actual_native_tensor_difference_HS_le_raw_cover_read_on_compact
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p r : ℕ)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T U : ASDAdjoint.CovariantTensor S.bundle p)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
        b (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) -
       CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
        b (U (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ ≤
        C ^ p * ‖actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T z.val -
          actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p U z.val‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := actual_native_tensor_HS_le_actual_raw_cover_read_on_compact S hGeom s L hL
  refine ⟨C,hC,?_⟩
  intro p r b T U z hz
  have h := hbound p r b (fun q => T q - U q) z hz
  simpa only [map_sub,actual_original_native_tensor_raw_cover_read_sub] using h

run_cmd recordBoundary "ACTUAL_NATIVE_TENSOR_DIFFERENCE_COVER_BOUND_END"
#print axioms actual_original_native_tensor_raw_cover_read_sub
#print axioms actual_native_tensor_difference_HS_le_raw_cover_read_on_compact

end ActualNativeTensorDifferenceCoverBound


section ActualNativeFirstJetDifferenceBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_first_jet_difference_compact_raw_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
        (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (_hUs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T 1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) -
         CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) U 1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖ ≤
          C ^ (p+1) * ‖actualOriginalCoverFirstJetTensor S hGeom s p B
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z.val -
            actualOriginalCoverFirstJetTensor S hGeom s p B
              (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU) z.val‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hfull⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  obtain ⟨C,hC,hbound⟩ := actual_native_tensor_difference_HS_le_raw_cover_read_on_compact S hGeom s L hL
  refine ⟨B,hB.1,C,hC,?_⟩
  intro p T U hTs hUs hT hU z hz
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let WT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hTs 1
  let WU := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint U hUs 1
  have hreadT : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T 1 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (WT q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T 1 q (WT q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hTs 1 q).symm
  have hreadU : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) U 1 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (WU q) := by
    simpa only [one_smul] using LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) U 1 q (WU q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint U hUs 1 q).symm
  rw [hreadT,hreadU]
  have h := hbound (p+1) ASDDomains.coefficientDimension ASDDomains.coefficientBasis WT WU z hz
  rw [hfull p T hTs hT z,hfull p U hUs hU z] at h
  exact h

run_cmd recordBoundary "ACTUAL_NATIVE_FIRST_JET_DIFFERENCE_COMPACT_RAW_BOUND_END"
#print axioms actual_original_native_first_jet_difference_compact_raw_bound

end ActualNativeFirstJetDifferenceBound


section ActualNativeFirstJetFullCoverRead

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalNativeWeightedJetCoverRead
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p) :
    Model 4 → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p k := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro z
  exact if hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T k
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩)
    else 0

theorem actual_original_native_weighted_jet_cover_read_at
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    actualOriginalNativeWeightedJetCoverRead S s p k T z.val =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  dsimp only [actualOriginalNativeWeightedJetCoverRead]
  rw [dite_eq_left z.property]

theorem actual_original_native_first_jet_full_cover_difference_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
        (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (_hUs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U)
        (z : Model 4), z ∈ L →
        ‖actualOriginalNativeWeightedJetCoverRead S s p 1 T z -
          actualOriginalNativeWeightedJetCoverRead S s p 1 U z‖ ≤
          C ^ (p+1) * ‖actualOriginalCoverFirstJetTensor S hGeom s p B
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z -
            actualOriginalCoverFirstJetTensor S hGeom s p B
              (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU) z‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,C,hC,hbound⟩ := actual_original_native_first_jet_difference_compact_raw_bound
    S hGeom s hP L hL
  refine ⟨B,hB,C,hC,?_⟩
  intro p T U hTs hUs hT hU z hz
  classical
  by_cases hza : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · rw [actual_original_native_weighted_jet_cover_read_at S s p 1 T ⟨z,hza⟩,
      actual_original_native_weighted_jet_cover_read_at S s p 1 U ⟨z,hza⟩]
    exact hbound p T U hTs hUs hT hU ⟨z,hza⟩ hz
  · simp only [actualOriginalNativeWeightedJetCoverRead,dite_eq_right hza,sub_self,norm_zero]
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one hC) _) (ContinuousMultilinearMap.opNorm_nonneg _)

run_cmd recordBoundary "ACTUAL_NATIVE_FIRST_JET_FULL_COVER_READ_DIFFERENCE_BOUND_END"
#print axioms actualOriginalNativeWeightedJetCoverRead
#print axioms actual_original_native_weighted_jet_cover_read_at
#print axioms actual_original_native_first_jet_full_cover_difference_bound

end ActualNativeFirstJetFullCoverRead


section ActualNativeFirstJetCoverH1L2Transport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_first_jet_cover_L2_convergence_of_H1_and_measurability
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p : ℕ) (mu : Measure (Model 4)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p) (U : ASDAdjoint.CovariantTensor S.bundle p)
      (_hTs : ∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n))
      (_hUs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
      (hT : ∀ n, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p (T n))
      (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U),
    let theta := fun n => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (T n) (hT n)
    let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU
    (∀ n, AEStronglyMeasurable (actualOriginalNativeWeightedJetCoverRead S s p 1 (T n))
      (mu.restrict L)) →
    AEStronglyMeasurable (actualOriginalNativeWeightedJetCoverRead S s p 1 U) (mu.restrict L) →
    (∀ n, MemLp (theta n) 2 (mu.restrict L)) → MemLp psi 2 (mu.restrict L) →
    (∀ n (i : Fin 4), MemLp
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L)) →
    (∀ i : Fin 4, MemLp
      (fun z => fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L)) →
    Tendsto (fun n => eLpNorm (fun z => theta n z - psi z) 2 (mu.restrict L)) atTop (𝓝 0) →
    (∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (mu.restrict L)) atTop (𝓝 0)) →
    Tendsto (fun n => eLpNorm
      (fun z => actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 1 U z) 2 (mu.restrict L)) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  intro T U hTs hUs hT hU
  dsimp only
  intro hAE hAEU hv hvU hd hdU hlim hdlim
  let theta := fun n => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (T n) (hT n)
  let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU
  obtain ⟨B,hB,C,hC,hbound⟩ := actual_original_native_first_jet_full_cover_difference_bound
    S hGeom s hP L hL
  have hcov : Tendsto (fun n => eLpNorm (fun z =>
      actualOriginalCoverFirstJetTensor S hGeom s p B (theta n) z -
      actualOriginalCoverFirstJetTensor S hGeom s p B psi z) 2 (mu.restrict L)) atTop (𝓝 0) :=
    actual_original_cover_first_jet_tensor_H1_convergence S hGeom s p B hB L hL hLU mu theta psi
      (fun n => original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p (T n) (hT n))
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p U hU)
      hv hvU hd hdU hlim hdlim
  have hb (n : ℕ) : eLpNorm
      (fun z => actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 1 U z) 2 (mu.restrict L) ≤
      ENNReal.ofReal (C ^ (p+1)) * eLpNorm (fun z =>
        actualOriginalCoverFirstJetTensor S hGeom s p B (theta n) z -
        actualOriginalCoverFirstJetTensor S hGeom s p B psi z) 2 (mu.restrict L) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hAE n).sub hAEU) ?_ 2
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    exact hbound p (T n) U (hTs n) hUs (hT n) hU z hz
  have hu : Tendsto (fun n => ENNReal.ofReal (C ^ (p+1)) * eLpNorm (fun z =>
      actualOriginalCoverFirstJetTensor S hGeom s p B (theta n) z -
      actualOriginalCoverFirstJetTensor S hGeom s p B psi z) 2 (mu.restrict L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hcov (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) hb

run_cmd recordBoundary "ACTUAL_NATIVE_FIRST_JET_COVER_H1_L2_TRANSPORT_WITH_EXACT_MEASURABILITY_BOUNDARY_END"
#print axioms actual_original_native_first_jet_cover_L2_convergence_of_H1_and_measurability

end ActualNativeFirstJetCoverH1L2Transport


section ActualNativeOldJetPhysicalChartL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_jet_cover_eLpNorm_eq_physical_chart
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (s : Completion.Surface d)
    (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts s).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    ∀ (T U : ASDAdjoint.CovariantTensor S.bundle p),
    AEStronglyMeasurable (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q) (S.measure.restrict e.source) →
    eLpNorm (fun z : ASDAdjoint.OffAxisSource (G := S.completion) nu C =>
      actualOriginalNativeWeightedJetCoverRead S s p k T z.val -
      actualOriginalNativeWeightedJetCoverRead S s p k U z.val) 2
      (Measure.comap (Subtype.val : ASDAdjoint.OffAxisSource (G := S.completion) nu C → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))) =
    eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q) 2 (S.measure.restrict e.source) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  intro T U hAE
  have hmp := actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have h := eLpNorm_comp_measurePreserving (p := 2) hAE hmp
  simpa only [Function.comp_def,actual_original_native_weighted_jet_cover_read_at] using h

run_cmd recordBoundary "ACTUAL_ORIGINAL_OLD_JET_EXACT_PHYSICAL_CHART_L2_TRANSPORT_END"
#print axioms actual_original_native_jet_cover_eLpNorm_eq_physical_chart

end ActualNativeOldJetPhysicalChartL2


section ActualNativeOldJetPhysicalMeasurabilityPullback

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_weighted_jet_cover_read_zero_off_source
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p k : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p) (z : Model 4)
    (hz : z ∉ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualOriginalNativeWeightedJetCoverRead S s p k T z = 0 := by
  simp only [actualOriginalNativeWeightedJetCoverRead,dite_eq_right hz]

theorem actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (s : Completion.Surface d)
    (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts s).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    ∀ T : ASDAdjoint.CovariantTensor S.bundle p,
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k) (S.measure.restrict e.source) →
    AEStronglyMeasurable (actualOriginalNativeWeightedJetCoverRead S s p k T)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  intro T hAE
  let C := (S.atlas.charts s).chart
  let V := ASDAdjoint.OffAxisSource (G := S.completion) nu C
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let f := actualOriginalNativeWeightedJetCoverRead S s p k T
  have hV : MeasurableSet V := (actual_original_off_axis_source_open S.completion nu C).measurableSet
  have hmp := actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hcomp : AEStronglyMeasurable (f ∘ (Subtype.val : V → Model 4))
      (Measure.comap (Subtype.val : V → Model 4) muc) := by
    simpa only [f,Function.comp_def,actual_original_native_weighted_jet_cover_read_at] using
      hAE.comp_measurePreserving hmp
  have hsub : MeasurePreserving (Subtype.val : V → Model 4)
      (Measure.comap (Subtype.val : V → Model 4) muc) (muc.restrict V) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe hV muc⟩
  have hlocal : AEStronglyMeasurable f (muc.restrict V) :=
    (hsub.aestronglyMeasurable_comp_iff (MeasurableEmbedding.subtype_coe hV)).mp hcomp
  have hind : V.indicator f = f := by
    classical
    funext z
    by_cases hz : z ∈ V
    · exact Set.indicator_of_mem hz f
    · rw [Set.indicator_of_notMem hz f]
      exact (actual_original_native_weighted_jet_cover_read_zero_off_source S s p k T z hz).symm
  have hglobal := (aestronglyMeasurable_indicator_iff hV).mpr hlocal
  rwa [hind] at hglobal

run_cmd recordBoundary "ACTUAL_ORIGINAL_OLD_JET_PHYSICAL_MEASURABILITY_PULLBACK_END"
#print axioms actual_original_native_weighted_jet_cover_read_zero_off_source
#print axioms actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart

end ActualNativeOldJetPhysicalMeasurabilityPullback


section ActualNativeOldJetFullCoverPhysicalL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (s : Completion.Surface d)
    (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts s).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    ∀ (T U : ASDAdjoint.CovariantTensor S.bundle p),
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k) (S.measure.restrict e.source) →
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k) (S.measure.restrict e.source) →
    eLpNorm (fun z => actualOriginalNativeWeightedJetCoverRead S s p k T z -
      actualOriginalNativeWeightedJetCoverRead S s p k U z) 2
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))) =
    eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q) 2 (S.measure.restrict e.source) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  intro T U hT hU
  let C := (S.atlas.charts s).chart
  let V := ASDAdjoint.OffAxisSource (G := S.completion) nu C
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let f := fun z => actualOriginalNativeWeightedJetCoverRead S s p k T z -
    actualOriginalNativeWeightedJetCoverRead S s p k U z
  have hV : MeasurableSet V := (actual_original_off_axis_source_open S.completion nu C).measurableSet
  have hAEf : AEStronglyMeasurable f muc :=
    (actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p k T hT).sub
      (actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p k U hU)
  have hs : Function.support f ⊆ V := by
    intro z hz
    by_contra hout
    apply hz
    change actualOriginalNativeWeightedJetCoverRead S s p k T z -
      actualOriginalNativeWeightedJetCoverRead S s p k U z = 0
    rw [actual_original_native_weighted_jet_cover_read_zero_off_source S s p k T z hout,
      actual_original_native_weighted_jet_cover_read_zero_off_source S s p k U z hout,sub_self]
  have hsub : MeasurePreserving (Subtype.val : V → Model 4)
      (Measure.comap (Subtype.val : V → Model 4) muc) (muc.restrict V) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe hV muc⟩
  calc
    eLpNorm f 2 muc = eLpNorm f 2 (muc.restrict V) :=
      (eLpNorm_restrict_eq_of_support_subset hAEf hs).symm
    _ = eLpNorm (f ∘ (Subtype.val : V → Model 4)) 2
        (Measure.comap (Subtype.val : V → Model 4) muc) :=
      (eLpNorm_comp_measurePreserving hAEf.restrict hsub).symm
    _ = _ := by
      simpa only [f,Function.comp_def] using
        actual_original_native_jet_cover_eLpNorm_eq_physical_chart S hGeom hP s p k T U (hT.sub hU)

run_cmd recordBoundary "ACTUAL_ORIGINAL_OLD_JET_FULL_COVER_EXACT_PHYSICAL_CHART_L2_END"
#print axioms actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart

end ActualNativeOldJetFullCoverPhysicalL2


section ActualNativeFirstJetPhysicalChartH1L2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_first_jet_physical_chart_L2_convergence_of_cover_H1_and_measurability
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (s : Completion.Surface d)
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts s).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p) (U : ASDAdjoint.CovariantTensor S.bundle p)
      (_hTs : ∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n))
      (_hUs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
      (hT : ∀ n, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p (T n))
      (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U),
    let theta := fun n => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (T n) (hT n)
    let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU
    (∀ n, AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) 1) (S.measure.restrict e.source)) →
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U 1) (S.measure.restrict e.source) →
    (∀ n z, z ∉ L → actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
      actualOriginalNativeWeightedJetCoverRead S s p 1 U z = 0) →
    (∀ n, MemLp (theta n) 2 (muc.restrict L)) → MemLp psi 2 (muc.restrict L) →
    (∀ n (i : Fin 4), MemLp
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (muc.restrict L)) →
    (∀ i : Fin 4, MemLp
      (fun z => fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (muc.restrict L)) →
    Tendsto (fun n => eLpNorm (fun z => theta n z - psi z) 2 (muc.restrict L)) atTop (𝓝 0) →
    (∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun z => fderiv ℝ (theta n) z (EuclideanSpace.basisFun (Fin 4) ℝ i) -
        fderiv ℝ psi z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 (muc.restrict L)) atTop (𝓝 0)) →
    Tendsto (fun n => eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) 1 q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U 1 q) 2 (S.measure.restrict e.source)) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  dsimp only
  intro T U hTs hUs hT hU hAE hAEU hsupp hv hvU hd hdU hlim hdlim
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  have hcov (n : ℕ) : AEStronglyMeasurable
      (actualOriginalNativeWeightedJetCoverRead S s p 1 (T n)) muc :=
    actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p 1 (T n) (hAE n)
  have hcovU : AEStronglyMeasurable (actualOriginalNativeWeightedJetCoverRead S s p 1 U) muc :=
    actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p 1 U hAEU
  have hcoverL := actual_original_native_first_jet_cover_L2_convergence_of_H1_and_measurability
    S hGeom s hP L hL hLU p muc T U hTs hUs hT hU
      (fun n => (hcov n).restrict) hcovU.restrict hv hvU hd hdU hlim hdlim
  apply hcoverL.congr'
  apply Eventually.of_forall
  intro n
  have hs : Function.support (fun z => actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
      actualOriginalNativeWeightedJetCoverRead S s p 1 U z) ⊆ L := by
    intro z hz
    by_contra hout
    exact hz (hsupp n z hout)
  calc
    eLpNorm (fun z => actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 1 U z) 2 (muc.restrict L) =
      eLpNorm (fun z => actualOriginalNativeWeightedJetCoverRead S s p 1 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 1 U z) 2 muc :=
      eLpNorm_restrict_eq_of_support_subset ((hcov n).sub hcovU) hs
    _ = _ := actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart
      S hGeom hP s p 1 (T n) U (hAE n) hAEU

run_cmd recordBoundary "ACTUAL_ORIGINAL_PHYSICAL_CHART_FIRST_JET_L2_CONVERGENCE_FROM_SAME_COVER_H1_END"
#print axioms actual_original_native_first_jet_physical_chart_L2_convergence_of_cover_H1_and_measurability

end ActualNativeFirstJetPhysicalChartH1L2


section ActualNativeZeroJetCoverDifference

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_zero_jet_readout
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T 0 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  ext index
  simp only [CovariantSobolev.weightedJet,CFCMetricReadout.originalTensorReadout,
    CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self,
    PiLp.toLp_apply,one_mul]
  rfl

theorem actual_original_native_tensor_raw_cover_read_eq_selected_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E n omega) (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C p T)
    (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) :
    actualOriginalNativeTensorRawCoverRead E C p T z.val = originalOrbifoldTensorLift E C p T hT z.val := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  ext v
  rw [actual_original_native_tensor_raw_cover_read_apply,original_orbifold_tensor_lift_value]

theorem actual_original_native_zero_jet_full_cover_difference_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U)
      (z : Model 4), z ∈ L →
      ‖actualOriginalNativeWeightedJetCoverRead S s p 0 T z -
        actualOriginalNativeWeightedJetCoverRead S s p 0 U z‖ ≤
        C ^ p * ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z -
          originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU z‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := actual_native_tensor_difference_HS_le_raw_cover_read_on_compact S hGeom s L hL
  refine ⟨C,hC,?_⟩
  intro p T U hT hU z hz
  classical
  by_cases hza : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · rw [actual_original_native_weighted_jet_cover_read_at S s p 0 T ⟨z,hza⟩,
      actual_original_native_weighted_jet_cover_read_at S s p 0 U ⟨z,hza⟩,
      actual_original_native_zero_jet_readout,actual_original_native_zero_jet_readout]
    have h := hbound p ASDDomains.coefficientDimension ASDDomains.coefficientBasis T U ⟨z,hza⟩ hz
    rwa [actual_original_native_tensor_raw_cover_read_eq_selected_lift S.bundle (S.atlas.charts s) p T hT,
      actual_original_native_tensor_raw_cover_read_eq_selected_lift S.bundle (S.atlas.charts s) p U hU] at h
  · rw [actual_original_native_weighted_jet_cover_read_zero_off_source S s p 0 T z hza,
      actual_original_native_weighted_jet_cover_read_zero_off_source S s p 0 U z hza,sub_self,norm_zero]
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one hC) _) (ContinuousMultilinearMap.opNorm_nonneg _)

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_ZERO_JET_FULL_COVER_DIFFERENCE_BOUND_END"
#print axioms actual_original_native_zero_jet_readout
#print axioms actual_original_native_tensor_raw_cover_read_eq_selected_lift
#print axioms actual_original_native_zero_jet_full_cover_difference_bound

end ActualNativeZeroJetCoverDifference


section ActualNativeZeroJetPhysicalChartL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_zero_jet_physical_chart_L2_convergence_of_cover_L2_and_measurability
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (s : Completion.Surface d)
    (p : ℕ) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts s).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p) (U : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ∀ n, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p (T n))
      (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U),
    let theta := fun n => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (T n) (hT n)
    let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU
    (∀ n, AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) 0) (S.measure.restrict e.source)) →
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U 0) (S.measure.restrict e.source) →
    (∀ n z, z ∉ L → actualOriginalNativeWeightedJetCoverRead S s p 0 (T n) z -
      actualOriginalNativeWeightedJetCoverRead S s p 0 U z = 0) →
    Tendsto (fun n => eLpNorm (fun z => theta n z - psi z) 2 (muc.restrict L)) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) 0 q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U 0 q) 2 (S.measure.restrict e.source)) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  dsimp only
  intro T U hT hU hAE hAEU hsupp hlim
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let theta := fun n => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (T n) (hT n)
  let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU
  have hcov (n : ℕ) : AEStronglyMeasurable
      (actualOriginalNativeWeightedJetCoverRead S s p 0 (T n)) muc :=
    actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p 0 (T n) (hAE n)
  have hcovU : AEStronglyMeasurable (actualOriginalNativeWeightedJetCoverRead S s p 0 U) muc :=
    actual_original_native_jet_cover_aestronglyMeasurable_of_physical_chart S hGeom hP s p 0 U hAEU
  obtain ⟨C,hC,hbound⟩ := actual_original_native_zero_jet_full_cover_difference_bound S hGeom s L hL
  have hb (n : ℕ) : eLpNorm
      (fun z => actualOriginalNativeWeightedJetCoverRead S s p 0 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 0 U z) 2 (muc.restrict L) ≤
      ENNReal.ofReal (C ^ p) * eLpNorm (fun z => theta n z - psi z) 2 (muc.restrict L) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hcov n).sub hcovU).restrict) ?_ 2
    filter_upwards [ae_restrict_mem hL.isClosed.measurableSet] with z hz
    exact hbound p (T n) U (hT n) hU z hz
  have hu : Tendsto (fun n => ENNReal.ofReal (C ^ p) *
      eLpNorm (fun z => theta n z - psi z) 2 (muc.restrict L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  have hcoverL := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) hb
  apply hcoverL.congr'
  apply Eventually.of_forall
  intro n
  have hs : Function.support (fun z => actualOriginalNativeWeightedJetCoverRead S s p 0 (T n) z -
      actualOriginalNativeWeightedJetCoverRead S s p 0 U z) ⊆ L := by
    intro z hz
    by_contra hout
    exact hz (hsupp n z hout)
  calc
    eLpNorm (fun z => actualOriginalNativeWeightedJetCoverRead S s p 0 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 0 U z) 2 (muc.restrict L) =
      eLpNorm (fun z => actualOriginalNativeWeightedJetCoverRead S s p 0 (T n) z -
        actualOriginalNativeWeightedJetCoverRead S s p 0 U z) 2 muc :=
      eLpNorm_restrict_eq_of_support_subset ((hcov n).sub hcovU) hs
    _ = _ := actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart
      S hGeom hP s p 0 (T n) U (hAE n) hAEU

run_cmd recordBoundary "ACTUAL_ORIGINAL_PHYSICAL_CHART_ZERO_JET_L2_CONVERGENCE_FROM_SAME_COVER_VALUES_END"
#print axioms actual_original_native_zero_jet_physical_chart_L2_convergence_of_cover_L2_and_measurability

end ActualNativeZeroJetPhysicalChartL2


section ActualNativeEndWeightL2Contraction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_weighted_jet_factor
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ)
    (T : ASDAdjoint.CovariantTensor S.bundle p) (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis S.weight T k q =
      S.weight q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  ext index
  simp only [CovariantSobolev.weightedJet,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,one_mul]

theorem actual_original_native_weighted_jet_difference_norm_le_unweighted
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR)
    (p k : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight T k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight U k q‖ ≤
    ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  have hphi : 0 < S.weight q ∧ S.weight q ≤ 1 := hEnd.1.2.1 q
  rw [actual_original_native_weighted_jet_factor S p k T q,
    actual_original_native_weighted_jet_factor S p k U q,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hphi.1.le]
  exact (mul_le_mul_of_nonneg_right hphi.2 (norm_nonneg _)).trans_eq (one_mul _)

theorem actual_original_native_weighted_jet_L2_convergence_of_unweighted
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR)
    (p k : ℕ) (W : Set (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p) (U : ASDAdjoint.CovariantTensor S.bundle p),
    (∀ n, AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) k) (S.measure.restrict W)) →
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k) (S.measure.restrict W) →
    Tendsto (fun n => eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q) 2 (S.measure.restrict W)) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight (T n) k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight U k q) 2 (S.measure.restrict W)) atTop (𝓝 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro T U hAE hAEU hlim
  have hphi : AEStronglyMeasurable S.weight (S.measure.restrict W) :=
    hEnd.1.1.continuous.aestronglyMeasurable
  have hw (n : ℕ) : AEStronglyMeasurable (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight (T n) k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight U k q) (S.measure.restrict W) := by
    have he : (fun q =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis S.weight (T n) k q -
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis S.weight U k q) =
      (fun q => S.weight q •
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) (T n) k q -
         CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) U k q)) := by
      funext q
      rw [actual_original_native_weighted_jet_factor S p k (T n) q,
        actual_original_native_weighted_jet_factor S p k U q,← smul_sub]
    rw [he]
    exact hphi.smul ((hAE n).sub hAEU)
  have hb (n : ℕ) : eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight (T n) k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight U k q) 2 (S.measure.restrict W) ≤
    eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (T n) k q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U k q) 2 (S.measure.restrict W) := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (1 : ℝ)) (hw n)
      (Eventually.of_forall fun q => by simpa only [one_mul] using
        actual_original_native_weighted_jet_difference_norm_le_unweighted S isR hEnd p k (T n) U q) 2
    simpa only [ENNReal.ofReal_one,one_mul] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

run_cmd recordBoundary "ACTUAL_ORIGINAL_END_WEIGHT_ALL_ORDER_JET_L2_CONTRACTION_END"
#print axioms actual_original_native_weighted_jet_factor
#print axioms actual_original_native_weighted_jet_difference_norm_le_unweighted
#print axioms actual_original_native_weighted_jet_L2_convergence_of_unweighted

end ActualNativeEndWeightL2Contraction


section ActualEndWeightOldJetMeasurabilityIff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem actual_original_native_weighted_jet_aestronglyMeasurable_iff_unweighted
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR)
    (p k : ℕ) (W : Set (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ T : ASDAdjoint.CovariantTensor S.bundle p,
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight T k) (S.measure.restrict W) ↔
    AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k) (S.measure.restrict W) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro T
  have hphi : AEStronglyMeasurable S.weight (S.measure.restrict W) :=
    hEnd.1.1.continuous.aestronglyMeasurable
  have hinv : AEStronglyMeasurable (fun q => (S.weight q)⁻¹) (S.measure.restrict W) :=
    (hEnd.1.1.continuous.inv₀ (fun q => (hEnd.1.2.1 q).1.ne')).aestronglyMeasurable
  constructor
  · intro h
    have he : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T k =
      (fun q => (S.weight q)⁻¹ • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis S.weight T k q) := by
      funext q
      rw [actual_original_native_weighted_jet_factor S p k T q,smul_smul,
        inv_mul_cancel₀ (hEnd.1.2.1 q).1.ne',one_smul]
    rw [he]
    exact hinv.smul h
  · intro h
    have he : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis S.weight T k =
      (fun q => S.weight q • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T k q) := by
      funext q
      exact actual_original_native_weighted_jet_factor S p k T q
    rw [he]
    exact hphi.smul h

run_cmd recordBoundary "ACTUAL_END_WEIGHT_PRESERVES_AND_REFLECTS_ORIGINAL_JET_MEASURABILITY_END"
#print axioms actual_original_native_weighted_jet_aestronglyMeasurable_iff_unweighted

end ActualEndWeightOldJetMeasurabilityIff


section ActualCompactOriginalCoreOfMeasurability

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (_hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
      (L : Set (ASDGeometry.Complement S.completion)) (_hL : IsCompact L)
      (_hzero : ∀ q ∉ L, T q = 0)
      (_hAE : ∀ j : Fin (k+1), AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j.val) S.measure),
      ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro T hTs hOrb L hL hzero hAE
  refine ⟨⟨T,hTs,?_⟩,hOrb⟩
  intro j
  exact (memLp_norm_iff (hAE j)).mp
    (actual_original_compact_native_smooth_jet_norm_memLp S hGeom T hTs L hL hzero j.val)

theorem actual_original_compact_native_orbifold_core_preserves_tensor
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
      (L : Set (ASDGeometry.Complement S.completion)) (hL : IsCompact L)
      (hzero : ∀ q ∉ L, T q = 0)
      (hAE : ∀ j : Fin (k+1), AEStronglyMeasurable
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j.val) S.measure),
      (actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability S hGeom p k T hTs hOrb L hL hzero hAE).val.val = T := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro T hTs hOrb L hL hzero hAE
  rfl

run_cmd recordBoundary "ACTUAL_SAME_TENSOR_COMPACT_ORIGINAL_ORBIFOLD_CORE_WITH_EXACT_MEASURABILITY_BOUNDARY_END"
#print axioms actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability
#print axioms actual_original_compact_native_orbifold_core_preserves_tensor

end ActualCompactOriginalCoreOfMeasurability


section ActualDescendedOriginalCoreOfMeasurability

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def actualOriginalDescendedOrbifoldCoreOfOldJetMeasurability
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiff ℝ ∞ theta) (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hdeck : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (_hAE : ∀ j : Fin (k+1), AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoverTensorDescend S hGeom s p theta) j.val)
      S.measure),
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k := by
  classical
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hAE
  have hsup := actual_original_descended_tensor_compact_physical_zero_extension
    S hGeom s p theta hcompact hOff hdeck
  let L := Classical.choose hsup
  have hL := Classical.choose_spec hsup
  exact actualOriginalCompactNativeOrbifoldCoreOfOldJetMeasurability S hGeom p k
    (actualOriginalCoverTensorDescend S hGeom s p theta)
    (actual_original_descended_tensor_native_smooth S hGeom s p theta hsmooth.contDiffOn hcompact hOff hdeck)
    (actual_original_descended_tensor_all_original_orbifold_charts_smooth
      S hGeom s p theta hsmooth.contDiffOn hcompact hOff hdeck)
    L hL.1 hL.2.2 hAE

theorem actual_original_descended_orbifold_core_preserves_same_tensor
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p k : ℕ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (hsmooth : ContDiff ℝ ∞ theta) (hcompact : HasCompactSupport theta)
    (hOff : tsupport theta ⊆ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hdeck : ∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
      theta (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
      (S.atlas.charts s).isotropy j (theta z v)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ hAE : ∀ j : Fin (k+1), AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (actualOriginalCoverTensorDescend S hGeom s p theta) j.val)
      S.measure,
    (actualOriginalDescendedOrbifoldCoreOfOldJetMeasurability S hGeom s p k theta hsmooth hcompact hOff hdeck hAE).val.val =
      actualOriginalCoverTensorDescend S hGeom s p theta := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hAE
  rfl

run_cmd recordBoundary "ACTUAL_AXIS_DELETED_DESCENDED_TENSOR_IN_SAME_ORIGINAL_CORE_WITH_EXACT_MEASURABILITY_BOUNDARY_END"
#print axioms actualOriginalDescendedOrbifoldCoreOfOldJetMeasurability
#print axioms actual_original_descended_orbifold_core_preserves_same_tensor

end ActualDescendedOriginalCoreOfMeasurability


section ActualOriginalCoreFiniteJetConvergence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_ofCore_tendsto_of_all_literal_jet_L2_convergence
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
      (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
    (∀ j : Fin (k+1), Tendsto (fun n => eLpNorm (fun q =>
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val j.val q -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val q) 2 S.measure) atTop (𝓝 0)) →
    Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (a n)) atTop
      (𝓝 (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b)) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro a b hlim
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k (a n)) atTop
    (𝓝 (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k b))
  dsimp only [ASDDomains.jetMap,CovariantSobolev.jetLpMap]
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val j.val)
    (fun n => (a n).val.property.2 j)
    (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) b.val.val j.val)
    (b.val.property.2 j)).mpr (hlim j)

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_JETMAP_FINITE_PRODUCT_AND_OFCORE_SOBOLEV_CONVERGENCE_END"
#print axioms actual_original_ofCore_tendsto_of_all_literal_jet_L2_convergence

end ActualOriginalCoreFiniteJetConvergence


section ActualOriginalFullAxisCoreDense

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem actual_original_ofCore_denseRange
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ) :
    DenseRange (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) := by
  intro x
  rw [closure_subtype,← Set.range_comp]
  simpa only [Function.comp_def,ASDDomains.ofCore,ASDDomains.SobolevJetSet] using x.property

run_cmd recordBoundary "ACTUAL_ORIGINAL_FULL_AXIS_CORE_OFCORE_DENSE_RANGE_FROM_LITERAL_CLOSURE_END"
#print axioms actual_original_ofCore_denseRange

end ActualOriginalFullAxisCoreDense


section ActualCoreInGivenSourceDense

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def actualOriginalCoreInSourceSubmodule
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k) : SX := by
  refine ⟨ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k b,?_⟩
  change _ ∈ (SX : Set (ASDLinearization.SourceSpace S.measure k))
  rw [hSX]
  exact subset_closure (Set.mem_range_self b)

theorem actual_original_core_in_source_submodule_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k) :
    (actualOriginalCoreInSourceSubmodule S k SX hSX b : ASDLinearization.SourceSpace S.measure k) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b := by
  rfl

theorem actual_original_core_in_source_submodule_denseRange
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k) :
    DenseRange (actualOriginalCoreInSourceSubmodule S k SX hSX) := by
  intro x
  rw [closure_subtype,← Set.range_comp]
  have hx : (x : ASDLinearization.SourceSpace S.measure k) ∈
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k := by
    rw [← hSX]
    exact x.property
  simpa only [Function.comp_def,actualOriginalCoreInSourceSubmodule,
    ASDLinearization.SourceSet,ASDDomains.SobolevJetSet] using hx

theorem actual_original_full_axis_core_dense_in_given_source
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (IX : X ≃L[ℝ] SX) :
    Dense {x : X | ∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint k,
      (IX x : ASDLinearization.SourceSpace S.measure k) =
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k b} := by
  have hd : DenseRange (fun b => IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX b)) :=
    IX.symm.surjective.denseRange.comp
      (actual_original_core_in_source_submodule_denseRange S k SX hSX) IX.symm.continuous
  have hdset : Dense (Set.range (fun b => IX.symm (actualOriginalCoreInSourceSubmodule S k SX hSX b))) := hd
  apply hdset.mono
  rintro x ⟨b,rfl⟩
  refine ⟨b,?_⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    actual_original_core_in_source_submodule_value S k SX hSX b

run_cmd recordBoundary "ACTUAL_ORIGINAL_FULL_AXIS_CORE_DENSE_IN_SAME_GIVEN_SOURCE_CARRIER_END"
#print axioms actualOriginalCoreInSourceSubmodule
#print axioms actual_original_core_in_source_submodule_value
#print axioms actual_original_core_in_source_submodule_denseRange
#print axioms actual_original_full_axis_core_dense_in_given_source

end ActualCoreInGivenSourceDense


section ActualBeforeDifferentiationScalarProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem actual_original_native_smooth_tensor_scalar_mul
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
      (T : ASDAdjoint.CovariantTensor S.bundle p),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => phi q • T q) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro phi T hphi hT a index
  have hcoord : ContDiffOn ℝ ∞
      (fun z => phi ((extChartAt (𝓡 4) a).symm z)) (extChartAt (𝓡 4) a).target :=
    (hphi.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  apply ((hcoord.mono Set.inter_subset_left).smul (hT a index)).congr
  intro z hz
  change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
      ⟨(extChartAt (𝓡 4) a).symm z,
       phi ((extChartAt (𝓡 4) a).symm z) •
        T ((extChartAt (𝓡 4) a).symm z)
          (fun j => chartFrame a z (index j))⟩).2 = _
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).linear
    ℝ hz.2 |>.map_smul _ _

run_cmd recordBoundary "ACTUAL_BEFORE_DIFFERENTIATION_NATIVE_SCALAR_PRODUCT_END"
#print axioms actual_original_native_smooth_tensor_scalar_mul

end ActualBeforeDifferentiationScalarProduct


section ActualOrbifoldBeforeDifferentiationProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_orbifold_smooth_tensor_scalar_mul
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (hphi : ASDDomains.OrbifoldScalar S.bundle S.atlas phi)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p (fun q => phi q • T q) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  intro s
  obtain ⟨f,hfs,hfv,hfd⟩ := hphi s
  refine ⟨fun z => f z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T (hT s) z,
    hfs.smul (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T (hT s)), ?_, ?_⟩
  · intro z v
    simp only [_root_.smul_apply,original_orbifold_tensor_lift_value,hfv,map_smul]
  · intro j z hz v
    simp only [_root_.smul_apply,hfd j z hz,
      original_orbifold_tensor_lift_deck S.bundle (S.atlas.charts s) p T (hT s) j z hz,map_smul]

theorem actual_original_selected_lift_of_scalar_product
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
    (hphiT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (fun q => phi q • T q))
    (f : Model 4 → ℝ)
    (hfs : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hfv : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      f z.val = phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) :
    Set.EqOn
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (fun q => phi q • T q) hphiT)
      (fun z => f z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  apply actual_orbifold_tensor_lift_unique S.bundle (S.atlas.charts s) p (fun q => phi q • T q)
  · exact (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p _ hphiT).continuousOn
  · exact (hfs.smul (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT)).continuousOn
  · exact original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p _ hphiT
  · intro z v
    simp only [_root_.smul_apply,original_orbifold_tensor_lift_value,hfv,map_smul]

run_cmd recordBoundary "ACTUAL_ORBIFOLD_BEFORE_DIFFERENTIATION_SCALAR_PRODUCT_END"
#print axioms actual_original_orbifold_smooth_tensor_scalar_mul
#print axioms actual_original_selected_lift_of_scalar_product

end ActualOrbifoldBeforeDifferentiationProduct


section ActualPhysicalVariationBeforeDifferentiation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_physical_variation_native_and_orbifold_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop)
    (hEnd : S.EndWeightConditions isR) (k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k S.weight b) ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1
        (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k S.weight b) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro b
  exact ⟨actual_original_native_smooth_tensor_scalar_mul S 1 S.weight b.val.val
      hEnd.1.1 b.val.property.1,
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 S.weight hEnd.2 b.val.val b.property⟩

def actualCoverFirstJetScalarSymbol (p : ℕ) (df : Model 4 →L[ℝ] ℝ)
    (theta : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel :=
  fullCoverTensorReconstruct (p+1) fun alpha =>
    df (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0)) •
      theta (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ))

theorem actual_original_full_cover_first_jet_scalar_leibniz
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (f : Model 4 → ℝ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (z : Model 4) (hf : DifferentiableAt ℝ f z) (htheta : DifferentiableAt ℝ theta z) :
    actualOriginalCoverFirstJetTensor S hGeom s p B (fun w => f w • theta w) z =
      f z • actualOriginalCoverFirstJetTensor S hGeom s p B theta z +
        actualCoverFirstJetScalarSymbol p (fderiv ℝ f z) (theta z) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  unfold actualOriginalCoverFirstJetTensor actualCoverFirstJetScalarSymbol
  rw [← map_smul,← map_add]
  congr 1
  funext alpha
  rw [fderiv_fun_smul (𝕜 := ℝ) (c := f) (f := theta) (x := z) hf htheta]
  simp only [Pi.add_apply,Pi.smul_apply,add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_smul,smul_sub,smul_add,
    Finset.smul_sum,smul_smul,mul_comm]
  abel

run_cmd recordBoundary "ACTUAL_PHYSICAL_VARIATION_AND_FULL_COVER_FIRST_JET_LEIBNIZ_END"
#print axioms actual_original_physical_variation_native_and_orbifold_smooth
#print axioms actualCoverFirstJetScalarSymbol
#print axioms actual_original_full_cover_first_jet_scalar_leibniz

end ActualPhysicalVariationBeforeDifferentiation


section ActualFirstJetScalarSymbolBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_cover_first_jet_scalar_symbol_uniform_norm_bound (p : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀
      (df : Model 4 →L[ℝ] ℝ)
      (theta : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      ‖actualCoverFirstJetScalarSymbol p df theta‖ ≤ R * ‖df‖ * ‖theta‖ := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  obtain ⟨R,hR,hbound⟩ := full_cover_tensor_reconstruct_uniform_norm_bound
    (F := ASDAdjoint.AdjointModel) (p+1)
  refine ⟨R,hR,?_⟩
  intro df theta
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let coefficients : (Fin (p+1) → Fin 4) → ASDAdjoint.AdjointModel := fun alpha =>
    df (e (alpha 0)) • theta (fun j => e (alpha j.succ))
  have hc (alpha : Fin (p+1) → Fin 4) : ‖coefficients alpha‖ ≤ ‖df‖ * ‖theta‖ := by
    have hd : ‖df (e (alpha 0))‖ ≤ ‖df‖ := by
      simpa only [e,OrthonormalBasis.norm_eq_one,mul_one] using df.le_opNorm (e (alpha 0))
    have ht : ‖theta (fun j => e (alpha j.succ))‖ ≤ ‖theta‖ := by
      simpa only [Finset.prod_const_one,mul_one] using
        theta.le_opNorm_mul_prod_of_le
          (fun _ => (by simp only [e,OrthonormalBasis.norm_eq_one,le_refl] : ‖e _‖ ≤ 1))
    exact (norm_smul _ _).le.trans
      (mul_le_mul hd ht (norm_nonneg _) df.opNorm_nonneg)
  have hcoeff : ‖coefficients‖ ≤ ‖df‖ * ‖theta‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg df.opNorm_nonneg theta.opNorm_nonneg)).mpr hc
  calc
    ‖actualCoverFirstJetScalarSymbol p df theta‖ ≤ R * ‖coefficients‖ := hbound coefficients
    _ ≤ R * (‖df‖ * ‖theta‖) :=
      mul_le_mul_of_nonneg_left hcoeff (le_trans zero_le_one hR)
    _ = R * ‖df‖ * ‖theta‖ := (mul_assoc _ _ _).symm

run_cmd recordBoundary "ACTUAL_FIRST_JET_SCALAR_COMMUTATOR_UNIFORM_SYMBOL_BOUND_END"
#print axioms actual_cover_first_jet_scalar_symbol_uniform_norm_bound

end ActualFirstJetScalarSymbolBound


section ActualSelectedPhysicalLiftFirstJet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_selected_lift_first_jet_scalar_leibniz
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
    (hphiT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (fun q => phi q • T q))
    (f : Model 4 → ℝ)
    (hfs : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hfv : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      f z.val = phi (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))
    (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualOriginalCoverFirstJetTensor S hGeom s p B
      (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (fun q => phi q • T q) hphiT) z =
      f z • actualOriginalCoverFirstJetTensor S hGeom s p B
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT) z +
      actualCoverFirstJetScalarSymbol p (fderiv ℝ f z)
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT
  let eta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (fun q => phi q • T q) hphiT
  have heq : Set.EqOn eta (fun w => f w • theta w)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    actual_original_selected_lift_of_scalar_product S s p phi T hT hphiT f hfs hfv
  have hU := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hd : fderiv ℝ eta z = fderiv ℝ (fun w => f w • theta w) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact heq hw
  have hjet : actualOriginalCoverFirstJetTensor S hGeom s p B eta z =
      actualOriginalCoverFirstJetTensor S hGeom s p B (fun w => f w • theta w) z := by
    unfold actualOriginalCoverFirstJetTensor
    rw [hd,heq hz]
  have hf : DifferentiableAt ℝ f z :=
    (hfs.differentiableOn (by simp) z hz).differentiableAt (hU.mem_nhds hz)
  have ht : DifferentiableAt ℝ theta z :=
    ((original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT).differentiableOn
      (by simp) z hz).differentiableAt (hU.mem_nhds hz)
  exact hjet.trans (actual_original_full_cover_first_jet_scalar_leibniz S hGeom s p B f theta z hf ht)

run_cmd recordBoundary "ACTUAL_SAME_SELECTED_PHYSICAL_LIFT_FULL_FIRST_JET_LEIBNIZ_END"
#print axioms actual_original_selected_lift_first_jet_scalar_leibniz

end ActualSelectedPhysicalLiftFirstJet


section ActualOriginalNativeRescaledFirstJet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_native_rescaled_first_jet_raw_cover_leibniz
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
        (f : Model 4 → ℝ)
        (_hfs : ContDiffOn ℝ ∞ f
          (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
        (_hfv : ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          f z.val = S.weight (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q)
            (actual_original_native_smooth_tensor_scalar_mul S p S.weight T hEnd.1.1 hTs) 1) z.val =
        f z.val • actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hTs 1) z.val +
        actualCoverFirstJetScalarSymbol p (fderiv ℝ f z.val)
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T (hT s) z.val) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hjet⟩ := actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro p T hTs hT f hfs hfv z
  have hprod := actual_original_orbifold_smooth_tensor_scalar_mul S p S.weight hEnd.2 T hT
  rw [hjet p (fun q => S.weight q • T q) _ (hprod s) z,
    actual_original_selected_lift_first_jet_scalar_leibniz S hGeom s p B S.weight T
      (hT s) (hprod s) f hfs hfv z.val z.property.1,
    hjet p T hTs (hT s) z]

run_cmd recordBoundary "ACTUAL_ORIGINAL_NATIVE_RESCALED_FIRST_JET_RAW_COVER_LEIBNIZ_END"
#print axioms actual_original_native_rescaled_first_jet_raw_cover_leibniz

end ActualOriginalNativeRescaledFirstJet


section ActualScalarSymbolLinearMap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualCoverFirstJetScalarSymbolLinear (p : ℕ) (df : Model 4 →L[ℝ] ℝ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel :=
  (fullCoverTensorReconstruct (p+1)).comp
    (ContinuousLinearMap.pi fun alpha : Fin (p+1) → Fin 4 =>
      (df (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0))) •
        actualFixedTensorEvaluation p
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ)))

theorem actual_cover_first_jet_scalar_symbol_linear_apply (p : ℕ) (df : Model 4 →L[ℝ] ℝ)
    (theta : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    actualCoverFirstJetScalarSymbolLinear p df theta = actualCoverFirstJetScalarSymbol p df theta := rfl

run_cmd recordBoundary "ACTUAL_FIRST_JET_SCALAR_SYMBOL_EXACT_CONTINUOUS_LINEAR_MAP_END"
#print axioms actualCoverFirstJetScalarSymbolLinear
#print axioms actual_cover_first_jet_scalar_symbol_linear_apply

end ActualScalarSymbolLinearMap


section ActualDirectScalarSymbolL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_cover_first_jet_scalar_symbol_joint_continuous (p : ℕ) :
    Continuous (fun q : (Model 4 →L[ℝ] ℝ) ×
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) =>
      actualCoverFirstJetScalarSymbol p q.1 q.2) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  unfold actualCoverFirstJetScalarSymbol
  apply (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) (p+1)).continuous.comp
  apply continuous_pi
  intro alpha
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0))).continuous.comp
      continuous_fst).smul
    ((actualFixedTensorEvaluation p
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ))).continuous.comp continuous_snd)

theorem actual_bounded_pointwise_linear_L2_multiplier
    {A F H : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (mu : Measure A) (T : A → F → H)
    (hadd : ∀ x u v, T x (u+v) = T x u + T x v)
    (hsmul : ∀ x (c : ℝ) u, T x (c • u) = c • T x u)
    (hAE : ∀ u : Lp F 2 mu, AEStronglyMeasurable (fun x => T x (u x)) mu)
    (M : ℝ) (_hM : 0 ≤ M)
    (hb : ∀ u : Lp F 2 mu, ∀ᵐ x ∂mu, ‖T x (u x)‖ ≤ M * ‖u x‖) :
    ∃ Q : Lp F 2 mu →L[ℝ] Lp H 2 mu, (∀ u, ‖Q u‖ ≤ M * ‖u‖) ∧
      ∀ u, (fun x => Q u x) =ᵐ[mu] fun x => T x (u x) := by
  have hm (u : Lp F 2 mu) : MemLp (fun x => T x (u x)) 2 mu :=
    (Lp.memLp u).of_le_mul (hAE u) (hb u)
  let m : Lp F 2 mu → Lp H 2 mu := fun u => (hm u).toLp _
  have hv (u : Lp F 2 mu) : (fun x => m u x) =ᵐ[mu] fun x => T x (u x) := (hm u).coeFn_toLp
  let q : Lp F 2 mu →ₗ[ℝ] Lp H 2 mu := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v),hv u,hv v,Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v)]
        with x h1 h2 h3 h4 h5
      change m (u+v) x = (m u + m v) x
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,hadd,h2,h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c u,Lp.coeFn_smul c (m u)]
        with x h1 h2 h3 h4
      change m (c • u) x = (c • m u) x
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,hsmul,h2] }
  have hnorm (u : Lp F 2 mu) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u,hb u] with x hx hp
    rw [show q u x = m u x from rfl,hx]
    exact hp
  exact ⟨q.mkContinuous M hnorm,hnorm,hv⟩

run_cmd recordBoundary "ACTUAL_POINTWISE_LINEAR_L2_FACTORY_END"
#print axioms actual_bounded_pointwise_linear_L2_multiplier


theorem actual_cover_first_jet_scalar_symbol_L2_multiplier
    {A : Type*} [MeasurableSpace A] (mu : Measure A) (p : ℕ) :
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (df : A → Model 4 →L[ℝ] ℝ)
      (_hdf : AEStronglyMeasurable df mu) (C : ℝ) (_hC : 0 ≤ C)
      (_hbound : ∀ᵐ x ∂mu, ‖df x‖ ≤ C),
      ∃ Q : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 mu →L[ℝ]
          Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) 2 mu,
        (∀ u, ‖Q u‖ ≤ (R*C) * ‖u‖) ∧ ∀ u,
          (fun x => Q u x) =ᵐ[mu] fun x => actualCoverFirstJetScalarSymbol p (df x) (u x) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  obtain ⟨R,hR,hbound⟩ := actual_cover_first_jet_scalar_symbol_uniform_norm_bound p
  refine ⟨R,hR,?_⟩
  intro df hdf C hC hd
  let F := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
  have hpoint (u : Lp F 2 mu) : ∀ᵐ x ∂mu,
      ‖actualCoverFirstJetScalarSymbol p (df x) (u x)‖ ≤ (R*C) * ‖u x‖ := by
    filter_upwards [hd] with x hx
    exact (hbound (df x) (u x)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx (le_trans zero_le_one hR)) (norm_nonneg _))
  have hAE (u : Lp F 2 mu) : AEStronglyMeasurable
      (fun x => actualCoverFirstJetScalarSymbol p (df x) (u x)) mu := by
    have hpair := hdf.prodMk (Lp.aestronglyMeasurable u)
    have hh := Continuous.comp_aestronglyMeasurable
      (g := fun q : (Model 4 →L[ℝ] ℝ) × F => actualCoverFirstJetScalarSymbol p q.1 q.2)
      (f := fun x => (df x,u x))
      (actual_cover_first_jet_scalar_symbol_joint_continuous p) hpair
    exact hh
  exact actual_bounded_pointwise_linear_L2_multiplier (F := F)
    (H := ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) mu
    (fun x theta => actualCoverFirstJetScalarSymbol p (df x) theta)
    (fun x u v => (actualCoverFirstJetScalarSymbolLinear p (df x)).map_add u v)
    (fun x c u => (actualCoverFirstJetScalarSymbolLinear p (df x)).map_smul c u)
    hAE
    (R*C) (mul_nonneg (le_trans zero_le_one hR) hC) hpoint

run_cmd recordBoundary "ACTUAL_EXACT_FINITE_COORDINATE_SCALAR_FIRST_JET_L2_MULTIPLIER_END"
#print axioms actual_cover_first_jet_scalar_symbol_joint_continuous
#print axioms actual_cover_first_jet_scalar_symbol_L2_multiplier

end ActualDirectScalarSymbolL2


section ActualEndWeightCoverLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalEndWeightCoverLift
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop)
    (hEnd : S.EndWeightConditions isR) (s : Completion.Surface d) : Model 4 → ℝ :=
  (hEnd.2 s).choose

theorem actual_original_end_weight_cover_lift_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop)
    (hEnd : S.EndWeightConditions isR) (s : Completion.Surface d) :
    ContDiffOn ℝ ∞ (actualOriginalEndWeightCoverLift S isR hEnd s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (hEnd.2 s).choose_spec.1

theorem actual_original_end_weight_cover_lift_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop)
    (hEnd : S.EndWeightConditions isR) (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualOriginalEndWeightCoverLift S isR hEnd s z.val =
      S.weight (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) :=
  (hEnd.2 s).choose_spec.2.1 z

theorem actual_original_end_weight_cover_lift_deck
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop)
    (hEnd : S.EndWeightConditions isR) (s : Completion.Surface d)
    (j : ℤ) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    actualOriginalEndWeightCoverLift S isR hEnd s (ASDAdjoint.deckCoordinates nu j z) =
      actualOriginalEndWeightCoverLift S isR hEnd s z :=
  (hEnd.2 s).choose_spec.2.2 j z hz

theorem actual_original_native_first_jet_with_actual_end_weight_lift
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
        actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1)
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q)
            (actual_original_native_smooth_tensor_scalar_mul S p S.weight T hEnd.1.1 hTs) 1) z.val =
        actualOriginalEndWeightCoverLift S isR hEnd s z.val •
          actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) (p+1)
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T hTs 1) z.val +
        actualCoverFirstJetScalarSymbol p
          (fderiv ℝ (actualOriginalEndWeightCoverLift S isR hEnd s) z.val)
          (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T (hT s) z.val) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hjet⟩ := actual_original_native_rescaled_first_jet_raw_cover_leibniz S hGeom s hP isR hEnd
  exact ⟨B,hB,fun p T hTs hT z => hjet p T hTs hT
    (actualOriginalEndWeightCoverLift S isR hEnd s)
    (actual_original_end_weight_cover_lift_smooth S isR hEnd s)
    (actual_original_end_weight_cover_lift_value S isR hEnd s) z⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_END_WEIGHT_SELECTED_COVER_LIFT_AND_NATIVE_FIRST_JET_END"
#print axioms actualOriginalEndWeightCoverLift
#print axioms actual_original_end_weight_cover_lift_smooth
#print axioms actual_original_end_weight_cover_lift_value
#print axioms actual_original_end_weight_cover_lift_deck
#print axioms actual_original_native_first_jet_with_actual_end_weight_lift

end ActualEndWeightCoverLift


section ActualOriginalCompactScalarSymbolL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_cover_compact_scalar_first_jet_L2_multiplier
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (mu : Measure (Model 4)) :
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    ∃ M : ℝ, 0 ≤ M ∧
      ∃ Q : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2
            (mu.restrict L) →L[ℝ]
          Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) 2
            (mu.restrict L),
        (∀ u, ‖Q u‖ ≤ M * ‖u‖) ∧ ∀ u,
          (fun z => Q u z) =ᵐ[mu.restrict L]
            fun z => actualCoverFirstJetScalarSymbol p (fderiv ℝ f z) (u z) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  have hU := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hdSmooth : ContDiffOn ℝ ∞ (fderiv ℝ f)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    hf.fderiv_of_isOpen hU (by simp)
  have hdcont : ContinuousOn (fderiv ℝ f) L :=
    hdSmooth.continuousOn.mono hLU
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hdcont
  have hdf : AEStronglyMeasurable (fderiv ℝ f) (mu.restrict L) :=
    hdcont.aestronglyMeasurable hL.isClosed.measurableSet
  have hb : ∀ᵐ z ∂mu.restrict L, ‖fderiv ℝ f z‖ ≤ max 0 C := by
    filter_upwards [self_mem_ae_restrict hL.isClosed.measurableSet] with z hz
    exact (hC z hz).trans (le_max_right _ _)
  obtain ⟨R,hR,hmap⟩ := actual_cover_first_jet_scalar_symbol_L2_multiplier (mu.restrict L) p
  obtain ⟨Q,hQ,hval⟩ := hmap (fderiv ℝ f) hdf (max 0 C) (le_max_left _ _) hb
  exact ⟨R * max 0 C,mul_nonneg (le_trans zero_le_one hR) (le_max_left _ _),Q,hQ,hval⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_FULL_COVER_COMPACT_SCALAR_FIRST_JET_L2_OPERATOR_END"
#print axioms actual_original_cover_compact_scalar_first_jet_L2_multiplier

end ActualOriginalCompactScalarSymbolL2


section ActualEndWeightNormalizedCoverL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_end_weight_first_jet_symbol_normalized_cover_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (isR : Bool → Prop) (hEnd : S.EndWeightConditions isR)
    (s : Completion.Surface d) (p : ℕ)
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedAddCommGroup
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let muc := ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))).restrict L
    ∃ M : ℝ, 0 ≤ M ∧
      ∃ Q : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 muc →L[ℝ]
          Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) 2 muc,
        (∀ u, ‖Q u‖ ≤ M * ‖u‖) ∧ ∀ u,
          (fun z => Q u z) =ᵐ[muc]
            fun z => actualCoverFirstJetScalarSymbol p
              (fderiv ℝ (actualOriginalEndWeightCoverLift S isR hEnd s) z) (u z) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  let _ : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
        ContinuousMultilinearMap.normedSpace
  exact actual_original_cover_compact_scalar_first_jet_L2_multiplier S s p
    (actualOriginalEndWeightCoverLift S isR hEnd s)
    (actual_original_end_weight_cover_lift_smooth S isR hEnd s) L hL hLU
    ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
      (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)))

run_cmd recordBoundary "ACTUAL_SAME_END_WEIGHT_SYMBOL_NORMALIZED_COVER_L2_OPERATOR_END"
#print axioms actual_original_end_weight_first_jet_symbol_normalized_cover_L2

end ActualEndWeightNormalizedCoverL2


section ActualSelectedLiftDifferenceForward

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_orbifold_tensor_sub
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ)
    (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
    (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U) :
    ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p (fun q => T q - U q) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  refine ⟨fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z -
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU z,
    (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT).sub
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p U hU), ?_, ?_⟩
  · intro z v
    simp only [sub_apply,original_orbifold_tensor_lift_value,map_sub]
  · intro j z hz v
    simp only [sub_apply,
      original_orbifold_tensor_lift_deck S.bundle (S.atlas.charts s) p T hT j z hz,
      original_orbifold_tensor_lift_deck S.bundle (S.atlas.charts s) p U hU j z hz,map_sub]

theorem actual_original_selected_lift_sub_on_full_source
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) (p : ℕ)
    (T U : ASDAdjoint.CovariantTensor S.bundle p)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
    (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U)
    (hDiff : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
      (fun q => T q - U q)) :
    Set.EqOn (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p (fun q => T q - U q) hDiff)
      (fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z -
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU z)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  apply actual_orbifold_tensor_lift_unique S.bundle (S.atlas.charts s) p (fun q => T q - U q)
  · exact (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p _ hDiff).continuousOn
  · exact ((original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p T hT).sub
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p U hU)).continuousOn
  · exact original_orbifold_tensor_lift_value S.bundle (S.atlas.charts s) p _ hDiff
  · intro z v
    simp only [sub_apply,original_orbifold_tensor_lift_value,map_sub]

theorem actual_original_selected_lift_difference_le_native_zero_jet_on_compact
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ) (T U : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
      (hU : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p U)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val -
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p U hU z.val‖ ≤ B^p *
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) -
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U 0 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,_C,hB,_hC,hbound⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  refine ⟨B,hB,?_⟩
  intro p T U hT hU z hz
  have hDiff := actual_original_orbifold_tensor_sub S s p T U hT hU
  have heq := actual_original_selected_lift_sub_on_full_source S s p T U hT hU hDiff z.property.1
  have hb := (hbound p (fun q => T q - U q) hDiff ASDDomains.coefficientDimension
    ASDDomains.coefficientBasis z hz).1
  rw [actual_original_native_zero_jet_readout S p T,actual_original_native_zero_jet_readout S p U]
  simpa only [heq,map_sub] using hb

run_cmd recordBoundary "ACTUAL_SAME_SELECTED_LIFT_DIFFERENCE_CONTROLLED_BY_ORIGINAL_ZERO_JET_END"
#print axioms actual_original_orbifold_tensor_sub
#print axioms actual_original_selected_lift_sub_on_full_source
#print axioms actual_original_selected_lift_difference_le_native_zero_jet_on_compact

end ActualSelectedLiftDifferenceForward


section ActualOriginalCoreCoverL2Difference

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_core_selected_cover_L2_difference_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p k : ℕ)
      (a b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k),
      eLpNorm (fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z -
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p b.val.val (b.property s) z)
        2 (muc.restrict L) ≤ ENNReal.ofReal (B^p) *
      eLpNorm (fun q =>
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 q -
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 q) 2 S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  obtain ⟨B,hB,hbound⟩ := actual_original_selected_lift_difference_le_native_zero_jet_on_compact S hGeom s L hL
  refine ⟨B,hB,?_⟩
  intro p k a b
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let muc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))
  let C := (S.atlas.charts s).chart
  let e := actualNativeNormalCoordinates S.completion C hP
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s)
  let psi := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p b.val.val (b.property s)
  let readA := actualOriginalNativeWeightedJetCoverRead S s p 0 a.val.val
  let readB := actualOriginalNativeWeightedJetCoverRead S s p 0 b.val.val
  let oldA := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0
  let oldB := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
  have hAE : AEStronglyMeasurable (fun z => theta z - psi z) (muc.restrict L) :=
    (((original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p a.val.val (a.property s)).sub
      (original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) p b.val.val (b.property s))).continuousOn.mono
      hLU).aestronglyMeasurable hL.isClosed.measurableSet
  have haxis : ∀ᵐ z ∂muc, ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (withDensity_absolutelyContinuous (volume : Measure (Model 4))
        (fun z => ENNReal.ofReal (rho z))) actual_normal_coordinate_axis_volume_zero
  have hpoint : ∀ᵐ z ∂muc.restrict L, ‖theta z - psi z‖ ≤ B^p * ‖readA z - readB z‖ := by
    filter_upwards [ae_restrict_of_ae haxis,ae_restrict_mem hL.isClosed.measurableSet] with z hz hzL
    have hzV : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu C := by
      rw [actual_off_axis_source_eq]
      exact ⟨hLU hzL,hz⟩
    have hb := hbound p a.val.val b.val.val (a.property s) (b.property s) ⟨z,hzV⟩ hzL
    dsimp only [readA,readB]
    rw [actual_original_native_weighted_jet_cover_read_at S s p 0 a.val.val ⟨z,hzV⟩,
      actual_original_native_weighted_jet_cover_read_at S s p 0 b.val.val ⟨z,hzV⟩]
    exact hb
  have hNorm : eLpNorm (fun z => theta z - psi z) 2 (muc.restrict L) ≤
      ENNReal.ofReal (B^p) * eLpNorm (fun z => readA z - readB z) 2 (muc.restrict L) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hAE hpoint 2
  have hAa : AEStronglyMeasurable oldA (S.measure.restrict e.source) :=
    (a.val.property.2 (0 : Fin (k+1))).aestronglyMeasurable.restrict
  have hBb : AEStronglyMeasurable oldB (S.measure.restrict e.source) :=
    (b.val.property.2 (0 : Fin (k+1))).aestronglyMeasurable.restrict
  have heq : eLpNorm (fun z => readA z - readB z) 2 muc =
      eLpNorm (fun q => oldA q - oldB q) 2 (S.measure.restrict e.source) :=
    actual_original_native_jet_full_cover_eLpNorm_eq_physical_chart S hGeom hP s p 0 a.val.val b.val.val hAa hBb
  calc
    eLpNorm (fun z => theta z - psi z) 2 (muc.restrict L) ≤
        ENNReal.ofReal (B^p) * eLpNorm (fun z => readA z - readB z) 2 (muc.restrict L) := hNorm
    _ ≤ ENNReal.ofReal (B^p) * eLpNorm (fun z => readA z - readB z) 2 muc :=
      mul_le_mul le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le zero_le
    _ = ENNReal.ofReal (B^p) * eLpNorm (fun q => oldA q - oldB q) 2 (S.measure.restrict e.source) := by rw [heq]
    _ ≤ ENNReal.ofReal (B^p) * eLpNorm (fun q => oldA q - oldB q) 2 S.measure :=
      mul_le_mul le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le zero_le

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SELECTED_COVER_L2_DIFFERENCE_BOUND_END"
#print axioms actual_original_core_selected_cover_L2_difference_bound

end ActualOriginalCoreCoverL2Difference


section ActualOriginalCoreSelectedCoverLpData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalCoreSelectedCoverLp
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict L) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hmem := actual_raw_original_core_full_axis_tensor_L2 S hGeom hP s L hL p k a
  rw [Set.inter_eq_left.mpr hLU] at hmem
  exact hmem.toLp (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s))

theorem actual_original_core_selected_cover_Lp_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    (fun z => actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a z) =ᵐ[
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict L]
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) := by
  unfold actualOriginalCoreSelectedCoverLp
  exact MemLp.coeFn_toLp _

theorem actual_original_core_selected_cover_Lp_dist
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ)
    (a b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    dist (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a)
      (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k b) =
      (eLpNorm (fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s) z -
        originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p b.val.val (b.property s) z) 2
        (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
          (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s) z))).restrict L)).toReal := by
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  exact (actual_original_core_selected_cover_Lp_value S hGeom s hP L hL hLU p k a).sub
    (actual_original_core_selected_cover_Lp_value S hGeom s hP L hL hLU p k b)

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SAME_SELECTED_COVER_LP_DATA_AE_VALUE_AND_DISTANCE_END"
#print axioms actualOriginalCoreSelectedCoverLp
#print axioms actual_original_core_selected_cover_Lp_value
#print axioms actual_original_core_selected_cover_Lp_dist

end ActualOriginalCoreSelectedCoverLpData


section ActualOriginalCoreSelectedCoverLipschitz

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_core_selected_cover_Lp_lipschitz
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (p k : ℕ) :
    ∃ C : NNReal, LipschitzWith C (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) := inferInstance
  obtain ⟨B,hB,hbound⟩ := actual_original_core_selected_cover_L2_difference_bound S hGeom s hP L hL hLU
  have hp : 0 ≤ B^p := pow_nonneg (le_trans zero_le_one hB) p
  refine ⟨⟨B^p,hp⟩,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let oldA := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0
  let oldB := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0
  have hfinite : eLpNorm (fun q => oldA q - oldB q) 2 S.measure ≠ ⊤ :=
    ((a.val.property.2 (0 : Fin (k+1))).sub (b.val.property.2 (0 : Fin (k+1)))).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) (hbound p k a b)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at hreal
  have hdist0 : dist
      ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a) (0 : Fin (k+1)))
      ((ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b) (0 : Fin (k+1))) =
      (eLpNorm (fun q => oldA q - oldB q) 2 S.measure).toReal := by
    change dist ((a.val.property.2 (0 : Fin (k+1))).toLp _)
      ((b.val.property.2 (0 : Fin (k+1))).toLp _) = _
    rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
    rfl
  change dist (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a)
      (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k b) ≤
    B^p * dist
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a)
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b)
  rw [actual_original_core_selected_cover_Lp_dist]
  apply hreal.trans
  rw [← hdist0]
  exact mul_le_mul_of_nonneg_left (PiLp.dist_apply_le
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k a)
    (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k b) (0 : Fin (k+1))) hp

run_cmd recordBoundary "ACTUAL_ORIGINAL_CORE_SELECTED_COVER_LP_LIPSCHITZ_FROM_ORIGINAL_JET_METRIC_END"
#print axioms actual_original_core_selected_cover_Lp_lipschitz

end ActualOriginalCoreSelectedCoverLipschitz


section ActualOriginalCompletionSelectedCover

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
variable (s : Completion.Surface d) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (p k : ℕ)

local notation "OriginalCore" => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "OriginalCompletion" => ASDDomains.SobolevCompletion S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "OriginalSobolev" => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
  S.measure S.reference.val.val S.nativeAdjoint p k
local notation "CoverLp" => Lp
  (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2
  (Measure.restrict (Measure.withDensity (volume : Measure (Model 4)) (fun z => ENNReal.ofReal
    (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z))) L)

def actualOriginalCompletionSelectedCoverLp : OriginalCompletion → CoverLp :=
  UniformSpace.Completion.extension (actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k)

theorem actual_original_completion_selected_cover_Lp_coe (a : OriginalCore) :
    actualOriginalCompletionSelectedCoverLp S hGeom s hP L hL hLU p k (a : OriginalCompletion) =
      actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a := by
  obtain ⟨C,hC⟩ := actual_original_core_selected_cover_Lp_lipschitz S hGeom s hP L hL hLU p k
  exact UniformSpace.Completion.extension_coe hC.uniformContinuous a

theorem actual_original_completion_selected_cover_Lp_lipschitz :
    ∃ C : NNReal, LipschitzWith C (actualOriginalCompletionSelectedCoverLp S hGeom s hP L hL hLU p k) := by
  obtain ⟨C,hC⟩ := actual_original_core_selected_cover_Lp_lipschitz S hGeom s hP L hL hLU p k
  exact ⟨C,hC.completion_extension⟩

def actualOriginalSobolevSelectedCoverLp : OriginalSobolev → CoverLp := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  exact fun x => actualOriginalCompletionSelectedCoverLp S hGeom s hP L hL hLU p k
    ((AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k).symm x)

theorem actual_original_sobolev_selected_cover_Lp_ofCore (a : OriginalCore) :
    actualOriginalSobolevSelectedCoverLp S hGeom s hP L hL hLU p k
      (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a) =
      actualOriginalCoreSelectedCoverLp S hGeom s hP L hL hLU p k a := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have h : AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k (a : OriginalCompletion) =
      ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k a := by
    apply Subtype.ext
    exact UniformSpace.Completion.extension_coe
      (show Isometry (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k) from
        Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous a
  change actualOriginalCompletionSelectedCoverLp S hGeom s hP L hL hLU p k
    ((AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k).symm
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k a)) = _
  rw [← h,IsometryEquiv.symm_apply_apply]
  exact actual_original_completion_selected_cover_Lp_coe S hGeom s hP L hL hLU p k a

theorem actual_original_sobolev_selected_cover_Lp_lipschitz :
    ∃ C : NNReal, LipschitzWith C (actualOriginalSobolevSelectedCoverLp S hGeom s hP L hL hLU p k) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨C,hC⟩ := actual_original_completion_selected_cover_Lp_lipschitz S hGeom s hP L hL hLU p k
  refine ⟨C,?_⟩
  simpa only [actualOriginalSobolevSelectedCoverLp,Function.comp_def,mul_one] using hC.comp
    (AdjointNativeGraph.oldCompletionEquiv S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k).symm.isometry.lipschitzWith

run_cmd recordBoundary "ACTUAL_ORIGINAL_FULL_AXIS_COMPLETION_SELECTED_COVER_LP_AND_CORE_AGREEMENT_END"
#print axioms actualOriginalCompletionSelectedCoverLp
#print axioms actual_original_completion_selected_cover_Lp_coe
#print axioms actual_original_completion_selected_cover_Lp_lipschitz
#print axioms actualOriginalSobolevSelectedCoverLp
#print axioms actual_original_sobolev_selected_cover_Lp_ofCore
#print axioms actual_original_sobolev_selected_cover_Lp_lipschitz
end ActualOriginalCompletionSelectedCover


end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

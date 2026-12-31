import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open scoped _root_.Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames
universe u
local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

def ExpectedOriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hν : ν ≠ 0),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (θ : Model 4 → TensorModel p), ContDiff ℝ ∞ θ → tsupport θ ⊆ Q →
      let e := extChartAt (𝓡 4) anchor
      let V := e.source ∩ e ⁻¹' Q
      let T : ASDAdjoint.CovariantTensor S.bundle p := fun q =>
        @ite _ (q ∈ V) (Classical.propDecidable _)
          (actualOrdinaryTensorReturn S p anchor (θ (e q)) q) 0
      IsCompact V ∧ CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T ∧
      (∀ q ∉ V, T q = 0) ∧
      (∀ z ∈ Q, T (e.symm z) = actualOrdinaryTensorReturn S p anchor (θ z) (e.symm z)) ∧
      ∀ z ∈ Q, AdjointTensorChartReadout.localReadout
        S.bundle S.adjoint S.metricData.metric anchor (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T z =
        AdjointTensorChartReadout.localReadout
          S.bundle S.adjoint S.metricData.metric anchor (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)
          (actualOrdinaryTensorReturn S p anchor (θ z)) z


open OriginalASDMeasuredPRO002CompactSmoothNativeReturn

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

/-- The actual coordinate tangent column is the corresponding inverse
tangent-trivialization column. -/
private theorem actual_chart_frame_is_inverse_trivialization
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (a : M) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target) (i : Fin 4) :
    chartFrame a z i =
      (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ
        ((extChartAt (𝓡 4) a).symm z) (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let c := extChartAt (𝓡 4) a
  let q := c.symm z
  have hq : q ∈ (chartAt (Model 4) a).source := by
    simpa only [q, c, extChartAt_source] using c.map_target hz
  have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 4) (x₀ := a) hq
  rw [(𝓡 4).range_eq_univ, mfderivWithin_univ] at ht
  symm
  rw [ht]
  change mfderiv (𝓡 4) (𝓡 4) c.symm (c q)
    (EuclideanSpace.basisFun (Fin 4) ℝ i) = chartFrame a z i
  rw [c.right_inv hz]
  rfl

/-- A smooth tuple of tangent coordinates evaluates a smoothly varying
actual tensor smoothly. The finite-dimensional test uses the original model. -/
private theorem tensor_model_eval_smooth {p : ℕ} {U : Set (Model 4)}
    {θ : Model 4 → TensorModel p} {v : Model 4 → Fin p → Model 4}
    (hθ : ContDiffOn ℝ ∞ θ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun z => θ z (v z)) U := by
  let ev (z : Model 4) : TensorModel p →L[ℝ] ASDAdjoint.AdjointModel :=
    LinearMap.toContinuousLinearMap {
      toFun := fun T => T (v z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ContDiffOn ℝ ∞ ev U := by
    apply contDiffOn_clm_apply.mpr
    intro T
    exact T.contDiff.comp_contDiffOn hv
  exact hev.clm_apply hθ

/-- Return the same compact ordinary test as an actual smooth tensor with
literal zero extension and the original anchored chart read. -/
theorem the_original_asd_compact_ordinary_tensor_tests_extend_in_their_actual_frames :
    ExpectedOriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames.{u} := by
  classical
  intro K disk ν omega S hν
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  dsimp only
  intro p anchor Q hQ hChart θ hθ hθQ
  let e := extChartAt (𝓡 4) anchor
  let V := e.source ∩ e ⁻¹' Q
  let T : ASDAdjoint.CovariantTensor E p := fun q =>
    @ite _ (q ∈ V) (Classical.propDecidable _)
      (actualOrdinaryTensorReturn S p anchor (θ (e q)) q) 0
  let tF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) anchor
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  have hQDomain (z : Model 4) (hz : z ∈ Q) :
      z ∈ e.target ∧ e.symm z ∈ tF.baseSet := hChart hz
  have hQt : Q ⊆ e.target := fun z hz => (hQDomain z hz).1
  have hVImage : V = e.symm '' Q := by
    ext q
    constructor
    · rintro ⟨hq, hQq⟩
      exact ⟨e q, hQq, e.left_inv hq⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hQt hz), ?_⟩
      change e (e.symm z) ∈ Q
      rwa [e.right_inv (hQt hz)]
  have hV : IsCompact V := by
    rw [hVImage]
    exact hQ.image_of_continuousOn ((continuousOn_extChartAt_symm anchor).mono hQt)
  have hVfiber (q : P) (hq : q ∈ V) : q ∈ tF.baseSet := by
    have h := (hQDomain (e q) hq.2).2
    rwa [e.left_inv hq.1] at h
  have hzero (q : P) (hq : q ∉ V) : T q = 0 := ite_eq_right hq
  have hreturn (q : P) (hq : q ∈ e.source) :
      T q = actualOrdinaryTensorReturn S p anchor (θ (e q)) q := by
    by_cases hv : q ∈ V
    · exact ite_eq_left hv
    · have hz : θ (e q) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun he => hv ⟨hq, hθQ he⟩)
      rw [hzero q hv, hz]
      symm
      apply ContinuousMultilinearMap.ext
      intro v
      simp [actualOrdinaryTensorReturn]
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
    intro a σ
    let ea := extChartAt (𝓡 4) a
    let qa := ea.symm
    let aF := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let aT := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
    let D := ea.target ∩ qa ⁻¹' aF.baseSet
    let O := e.source ∩ tF.baseSet
    let U := ea.target ∩ qa ⁻¹' (aF.baseSet ∩ O)
    let C (z : Model 4) : ASDAdjoint.AdjointModel :=
      (aF ⟨qa z, T (qa z) (fun j => chartFrame a z (σ j))⟩).2
    change ContDiffOn ℝ ∞ C D
    have hUopen : IsOpen U :=
      (continuousOn_extChartAt_symm a).isOpen_inter_preimage
        (isOpen_extChartAt_target a)
        (aF.open_baseSet.inter ((isOpen_extChartAt_source anchor).inter tF.open_baseSet))
    have hqSmooth : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ qa U :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).mono inter_subset_left
    have hChartSmooth : ContDiffOn ℝ ∞ (fun z => e (qa z)) U := by
      have he : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ e e.source := by
        simpa only [e, extChartAt_source] using
          (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := anchor))
      exact (he.comp hqSmooth (fun z hz => hz.2.2.1)).contDiffOn
    have hFchange : ContDiffOn ℝ ∞
        (fun z => (tF.coordChangeL ℝ aF (qa z) :
          ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)) U :=
      ((contMDiffOn_coordChangeL (IB := 𝓡 4) (n := ∞) tF aF).comp hqSmooth
        (fun z hz => ⟨hz.2.2.2, hz.2.1⟩)).contDiffOn
    have hTbase (z : Model 4) (hz : z ∈ U) :
        qa z ∈ aT.baseSet ∩ tT.baseSet := by
      constructor
      · simpa only [qa, aT, ea, TangentBundle.trivializationAt_baseSet, extChartAt_source]
          using ea.map_target hz.1
      · simpa only [tT, e, TangentBundle.trivializationAt_baseSet, extChartAt_source]
          using hz.2.2.1
    have hTchange : ContDiffOn ℝ ∞
        (fun z => (aT.coordChangeL ℝ tT (qa z) : Model 4 →L[ℝ] Model 4)) U :=
      ((contMDiffOn_coordChangeL (IB := 𝓡 4) (n := ∞) aT tT).comp hqSmooth hTbase).contDiffOn
    let v (z : Model 4) (j : Fin p) : Model 4 :=
      aT.coordChangeL ℝ tT (qa z) (EuclideanSpace.basisFun (Fin 4) ℝ (σ j))
    have hv : ContDiffOn ℝ ∞ v U :=
      contDiffOn_pi.mpr fun j => hTchange.clm_apply contDiffOn_const
    have hValue : ContDiffOn ℝ ∞
        (fun z => tF.coordChangeL ℝ aF (qa z) (θ (e (qa z)) (v z))) U :=
      hFchange.clm_apply (tensor_model_eval_smooth (hθ.comp_contDiffOn hChartSmooth) hv)
    have hOnU : ContDiffOn ℝ ∞ C U := by
      apply hValue.congr
      intro z hz
      have hf : qa z ∈ tF.baseSet ∩ aF.baseSet := ⟨hz.2.2.2, hz.2.1⟩
      have ht (j : Fin p) :
          tT.continuousLinearMapAt ℝ (qa z) (chartFrame a z (σ j)) = v z j := by
        rw [actual_chart_frame_is_inverse_trivialization a z hz.1]
        rw [show v z j = aT.coordChangeL ℝ tT (qa z)
          (EuclideanSpace.basisFun (Fin 4) ℝ (σ j)) from rfl]
        rw [Bundle.Trivialization.coordChangeL_apply (R := ℝ) aT tT (hTbase z hz),
          aT.symmL_apply (hTbase z hz).1,
          tT.continuousLinearMapAt_apply_of_mem ℝ (hTbase z hz).2]
      change (aF ⟨qa z, T (qa z) (fun j => chartFrame a z (σ j))⟩).2 = _
      rw [hreturn (qa z) hz.2.2.1]
      change (aF ⟨qa z, tF.symmL ℝ (qa z)
        (θ (e (qa z)) (fun j =>
          tT.continuousLinearMapAt ℝ (qa z) (chartFrame a z (σ j))))⟩).2 = _
      rw [show (fun j => tT.continuousLinearMapAt ℝ (qa z) (chartFrame a z (σ j))) =
        v z from funext ht]
      rw [tF.symmL_apply hf.1, Bundle.Trivialization.coordChangeL_apply (R := ℝ) tF aF hf]
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    by_cases h : qa z ∈ V
    · have hzU : z ∈ U := ⟨hz.1, hz.2, h.1, hVfiber (qa z) h⟩
      exact ⟨U, hUopen, hzU, hOnU.mono inter_subset_right⟩
    · let U' := ea.target ∩ qa ⁻¹' Vᶜ
      have hU' : IsOpen U' := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
        (isOpen_extChartAt_target a) hV.isClosed.isOpen_compl
      refine ⟨U', hU', ⟨hz.1, h⟩, ?_⟩
      apply (contDiffOn_const (c := (0 : ASDAdjoint.AdjointModel))).congr
      intro y hy
      change (aF ⟨qa y, T (qa y) (fun j => chartFrame a y (σ j))⟩).2 = 0
      rw [hzero (qa y) hy.2.2]
      change (aF ⟨qa y, (0 : ASDAdjoint.Fiber E (qa y))⟩).2 = 0
      rw [← aF.continuousLinearMapAt_apply_of_mem ℝ hy.1.2, map_zero]
  have hBack (z : Model 4) (hz : z ∈ Q) :
      T (e.symm z) = actualOrdinaryTensorReturn S p anchor (θ z) (e.symm z) := by
    have hzV : e.symm z ∈ V := by
      rw [hVImage]
      exact ⟨z, hz, rfl⟩
    change @ite _ (e.symm z ∈ V) (Classical.propDecidable _)
      (actualOrdinaryTensorReturn S p anchor (θ (e (e.symm z))) (e.symm z)) 0 = _
    rw [ite_eq_left hzV, e.right_inv (hQt hz)]
  refine ⟨hV, hSmooth,
    same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
      S hν p T hSmooth V hV hzero, hzero, hBack, ?_⟩
  intro z hz
  rw [AdjointTensorChartReadout.localReadout_full_value]
  apply PiLp.ext
  intro k
  change inner ℝ
    (tF.continuousLinearMapAt ℝ (e.symm z)
      (T (e.symm z) (fun j => ChartSmoothMetricFrame.nativeFrame S.metricData.metric anchor z (k.1 j))))
    ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) k.2) = _
  rw [hBack z hz]

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames

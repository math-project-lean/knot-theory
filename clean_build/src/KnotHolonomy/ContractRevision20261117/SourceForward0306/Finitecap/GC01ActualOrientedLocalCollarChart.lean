import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualGlobalOrientedCollarGerm
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

structure OrientedLocalBoundaryFlowChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] (B : Set M) (γ : M × ℝ → M) (p : M)
    extends LocalBoundaryFlowChart B γ p where
  positive_jacobian : ∀ b ∈ domain ∩ B, ∀ t ∈ Set.Ico 0 time,
    0 < (fderiv ℝ (chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (boundaryTimeEncode4 (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b) t)).toLinearMap.det

/-- Actual local chart DATA for the SAME global native boundary flow.
All analytic and chart-matching fields are constructed from original inputs. -/
theorem actualGlobalFlow_local_oriented_chart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) (A : ℝ), 0 < A →
      ContinuousOn γ (actualBoundary x d n hn ×ˢ Set.Ico 0 A) →
      (∀ b ∈ actualBoundary x d n hn, γ (b,0) = b) →
      (∀ b ∈ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 A,
        HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I (fun s => γ (b,s))
          (Set.Ico 0 A) t (ContinuousLinearMap.toSpanSingleton ℝ
            (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      Nonempty (OrientedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  dsimp only
  intro γ A hA hc hi hd
  obtain ⟨W,hW,hpW,δ,hδ,hδA,v,K,hv,e,he,hqs,hqt,hsign,hmap,heS,heT,hv1,hsame,hder,hdet,hread⟩ :=
    actualGlobalFlow_local_oriented_germ x d n hn p hp γ A hA hc hi hd
  let c := chartAt (EuclideanHalfSpace 4) p
  have hps : p ∈ c.source := mem_chart_source (EuclideanHalfSpace 4) p
  let F : CapFilledCarrier x d n × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun z => boundaryTimeEncode4 (extChartAt I p z.1) z.2
  have hF : ContinuousAt F (p,0) :=
    (((hasMFDerivAt_extChartAt (I := I) hps).continuousAt.comp
      continuous_fst.continuousAt).add
      (continuous_snd.continuousAt.smul continuous_const.continuousAt))
  have hF0 : F (p,0) = q := by simp [F,boundaryTimeEncode4,q,extChartAt]
  have hf : ContDiff ℝ 1 (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) := by
    rw [he]
    exact (globalSolution_contDiff_finiteOrder v hv (n := 1) le_rfl hv1).comp collarStartTime4.contDiff
  let J : Set (EuclideanSpace ℝ (Fin 4)) := {z | 0 < (fderiv ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z).toLinearMap.det}
  have hJ : IsOpen J := isOpen_lt continuous_const
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp)))
  obtain ⟨N,hN,a,ha,hstay⟩ := joint_positive_uniform_stay F
    (actualBoundary x d n hn) p hF.continuousWithinAt (e.open_source.inter hJ) (hF0.symm ▸ ⟨hqs,hdet⟩)
  obtain ⟨T,hT,hTN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  obtain ⟨R,hRT,hR,hpR⟩ := mem_nhds_iff.mp hT
  let V := R ∩ W ∩ c.source
  have hV : IsOpen V := (hR.inter hW).inter c.open_source
  have hpV : p ∈ V := ⟨⟨hpR,hpW⟩,hps⟩
  let ε := min a δ
  have hε : 0 < ε := lt_min ha hδ
  have hta : Set.Ico 0 ε ⊆ Set.Ico 0 a :=
    fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have htδ : Set.Ico 0 ε ⊆ Set.Ico 0 δ :=
    fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hsource (b : CapFilledCarrier x d n) (hb : b ∈ V) : b ∈ (extChartAt I p).source := by
    simpa only [extChartAt,OpenPartialHomeomorph.extend_source] using hb.2
  have hnormal (b : CapFilledCarrier x d n) (hb : b ∈ V ∩ actualBoundary x d n hn) :
      (extChartAt I p b).ofLp 0 = 0 :=
    actualBoundary_normal_zero_in_chart x d n hn p b hb.2 hb.1.2
  have henc (b : CapFilledCarrier x d n) (hb : b ∈ V ∩ actualBoundary x d n hn)
      (t : ℝ) (ht : t ∈ Set.Ico 0 ε) :
      boundaryTimeEncode4 (extChartAt I p b) t ∈ e.source ∩ positiveHalf4 := by
    refine ⟨(hstay b (hTN ⟨hRT hb.1.1.1,hb.2⟩) t (hta ht)).1,?_⟩
    change 0 ≤ (boundaryTimeEncode4 (extChartAt I p b) t).ofLp 0
    rw [boundaryTimeEncode4_normal _ (hnormal b hb) t]
    exact ht.1
  have hrep (b : CapFilledCarrier x d n) (hb : b ∈ V ∩ actualBoundary x d n hn)
      (t : ℝ) (ht : t ∈ Set.Ico 0 ε) :
      γ (b,t) = (extChartAt I p).symm (e (boundaryTimeEncode4 (extChartAt I p b) t)) := by
    rw [he,collarCoordinateFlow4_encode v K hv _ (hnormal b hb) t]
    exact hread b ⟨hb.1.1.2,hb.2⟩ t (htδ ht)
  exact ⟨{
    domain := V
    domain_open := hV
    center_mem := hpV
    domain_chartSource := fun b hb => hb.2
    time := ε
    time_pos := hε
    chart := e
    center_source := hqs
    center_target := hqt
    positive := hsign
    maps_to_native := hmap
    smooth := heS
    inverse_smooth := heT
    encode_mem := henc
    readback := hrep
    positive_jacobian := fun b hb t ht =>
      (hstay b (hTN ⟨hRT hb.1.1.1,hb.2⟩) t (hta ht)).2
  }⟩

#print axioms actualGlobalFlow_local_oriented_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

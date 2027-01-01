import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactHalfspaceExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactFlowSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteOrderBox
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

/-- SAME original boundary chart, one fixed C1 extension, one fixed positive
time box, and a smooth SAME flow on that whole box. All finite extensions are
constructed on a fixed compact positive tube, not postulated as source input. -/
theorem actualBoundary_smooth_positive_flow_box_with_global_C1 (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hv : LipschitzWith K v, ∃ δ : ℝ, 0 < δ ∧
        ContDiff ℝ 1 v ∧
        (∀ᶠ z in nhdsWithin q (range I), v z = actualInwardEuclideanChartVector x d n hn p z) ∧
        ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ =>
          ODE.globalSolution v hv z.1 z.2)
          ({y | y ∈ range I ∧ dist y q < δ} ×ˢ Set.Ico 0 δ) ∧
        ∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
          ODE.globalSolution v hv y t ∈ range I ∧
          I.symm (ODE.globalSolution v hv y t) ∈ actualInwardChartDomain x d n hn p ∧
          v (ODE.globalSolution v hv y t) =
            actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t) ∧
          (0 < t → 0 < (ODE.globalSolution v hv y t).ofLp 0) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  obtain ⟨v,K,hv,a,ha,hv1,hc,hnear,hbox⟩ :=
    actualInwardChart_finiteOrder_positive_flow_box x d n hn p hp 1 le_rfl
  obtain ⟨u,hu,hueq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨W,hWu,hW,hqW⟩ := mem_nhds_iff.mp hu
  obtain ⟨U,hU,hpre,hcoeff⟩ := halfspace_smooth_ambient_domain
    (actualInwardChartDomain_open x d n hn p) (actualInwardChartVector_smoothOn x d n hn p)
  have hqU : q ∈ U := by
    have hh := actualInwardChartDomain_boundary_center x d n hn p hp
    rw [←hpre] at hh
    exact hh
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp (hW.inter hU) q ⟨hqW,hqU⟩
  have hrhalf : 0 < r/2 := by positivity
  have hposclosed : IsClosed positiveHalf4 :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hrange : range I = positiveHalf4 := by
    ext z
    constructor
    · rintro ⟨z,hz⟩
      exact hz ▸ z.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  let C := Metric.closedBall q (r/2) ∩ positiveHalf4
  have hC : IsCompact C := (isCompact_closedBall q (r/2)).inter_right hposclosed
  have hCU : C ⊆ U ∩ positiveHalf4 := by
    intro z hz
    have hdist : dist z q ≤ r/2 := hz.1
    have hzball : z ∈ Metric.ball q r := by
      change dist z q < r
      linarith
    exact ⟨(hrsub hzball).2,hz.2⟩
  have hveq : EqOn v (actualInwardEuclideanChartVector x d n hn p) C := by
    intro z hz
    have hdist : dist z q ≤ r/2 := hz.1
    have hzball : z ∈ Metric.ball q r := by
      change dist z q < r
      linarith
    apply hueq
    refine ⟨hWu (hrsub hzball).1,?_⟩
    rw [hrange]
    exact hz.2
  obtain ⟨b,hb,hstay⟩ := finiteGlobalFlow_local_box v hv hv1 (q := q) (U := Metric.ball q (r/2)) Metric.isOpen_ball
    (Metric.mem_ball_self hrhalf)
  let δ := min a b
  have hδ : 0 < δ := lt_min ha hb
  have hnative : ∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
      ODE.globalSolution v hv y t ∈ range I ∧
      I.symm (ODE.globalSolution v hv y t) ∈ actualInwardChartDomain x d n hn p ∧
      v (ODE.globalSolution v hv y t) =
        actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t) ∧
      (0 < t → 0 < (ODE.globalSolution v hv y t).ofLp 0) := by
    intro y hy hyδ t ht
    exact hbox y hy (lt_of_lt_of_le hyδ (min_le_left _ _)) t ht.1
      (lt_of_lt_of_le ht.2 (min_le_left _ _))
  refine ⟨v,K,hv,δ,hδ,hv1,hnear,?_,hnative⟩
  apply fixedFlow_smoothOn_of_compact_extensions v hv C
  · intro y hy t ht
    have hs := hstay y (lt_of_lt_of_le hy.2 (min_le_right _ _)) t (by
      rw [abs_of_nonneg ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_right _ _))
    have hd : dist (ODE.globalSolution v hv y t) q < r/2 := hs
    refine ⟨hd.le,?_⟩
    rw [←hrange]
    exact (hnative y hy.1 hy.2 t ht).1
  · intro N hN
    have hf : ContDiffOn ℝ ∞ (actualInwardEuclideanChartVector x d n hn p) (U ∩ positiveHalf4) := by
      rw [←hrange]
      exact hcoeff
    obtain ⟨w,hw,hcw,heq⟩ := halfspace_compact_finite_extension hC hU hCU hf N
    obtain ⟨L,hL⟩ := hw.lipschitzWith_of_hasCompactSupport hcw (by
      have : N ≠ 0 := by omega
      exact_mod_cast this)
    refine ⟨w,L,hL,hw,?_⟩
    intro z hz
    exact (heq hz).trans (hveq hz).symm

#print axioms actualBoundary_smooth_positive_flow_box_with_global_C1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

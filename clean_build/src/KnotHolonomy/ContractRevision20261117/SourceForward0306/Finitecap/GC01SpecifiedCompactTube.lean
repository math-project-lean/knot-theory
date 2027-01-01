import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSmoothPositiveData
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

/-- Retain the actual compact positive tube and every finite extension for a
SPECIFIED original vector field. This connects the already chosen local
inverse to signed-time smoothness without selecting a different flow. -/
theorem actualSpecifiedFlow_compact_tube (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∀ (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal) (hv : LipschitzWith K v), ContDiff ℝ 1 v →
      (∀ᶠ z in nhdsWithin q (range I), v z = actualInwardEuclideanChartVector x d n hn p z) →
      ∀ a : ℝ, 0 < a →
      (∀ y ∈ range I, dist y q < a → ∀ t ∈ Set.Ico 0 a,
        ODE.globalSolution v hv y t ∈ range I) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧
        ∃ C : Set (EuclideanSpace ℝ (Fin 4)), IsCompact C ∧
          (∀ y ∈ range I, dist y q < δ → ∀ t ∈ Set.Ico 0 δ,
            ODE.globalSolution v hv y t ∈ C) ∧
          (∀ N : ℕ, 1 ≤ N → ∃ w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
            ∃ L : NNReal, ∃ hw : LipschitzWith L w,
              ContDiff ℝ (N : WithTop ℕ∞) w ∧ EqOn w v C) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  dsimp only
  intro v K hv hv1 hnear a ha hhalfFlow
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
  obtain ⟨b,hb,hstay⟩ := finiteGlobalFlow_local_box v hv hv1
    (q := q) (U := Metric.ball q (r/2)) Metric.isOpen_ball (Metric.mem_ball_self hrhalf)
  let δ := min a b
  refine ⟨δ,lt_min ha hb,min_le_left _ _,C,hC,?_,?_⟩
  · intro y hy hyδ t ht
    have hs := hstay y (lt_of_lt_of_le hyδ (min_le_right _ _)) t (by
      rw [abs_of_nonneg ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_right _ _))
    have hd : dist (ODE.globalSolution v hv y t) q < r/2 := hs
    refine ⟨hd.le,?_⟩
    rw [←hrange]
    exact hhalfFlow y hy (lt_of_lt_of_le hyδ (min_le_left _ _)) t
      ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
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

#print axioms actualSpecifiedFlow_compact_tube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

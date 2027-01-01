import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualLocalFlow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartNormal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowInward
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

/-- Each finite-order Euclidean flow of the SAME native field remains in the actual
halfspace chart, with the actual field equality, on a positive-time box. -/
theorem actualInwardChart_finiteOrder_positive_flow_box (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) (N : ℕ) (hN : 1 ≤ N) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hK : LipschitzWith K v, ∃ δ : ℝ,
        0 < δ ∧ ContDiff ℝ (N : WithTop ℕ∞) v ∧ HasCompactSupport v ∧
        (∀ᶠ z in nhdsWithin q (range I), v z = actualInwardEuclideanChartVector x d n hn p z) ∧
        ∀ y ∈ range I, dist y q < δ → ∀ t : ℝ, 0 ≤ t → t < δ →
          ODE.globalSolution v hK y t ∈ range I ∧
          I.symm (ODE.globalSolution v hK y t) ∈ actualInwardChartDomain x d n hn p ∧
          v (ODE.globalSolution v hK y t) =
            actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hK y t) ∧
          (0 < t → 0 < (ODE.globalSolution v hK y t).ofLp 0) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  obtain ⟨v,K,hK,hv,hc,hnear,hflow⟩ := actualInwardChart_localEuclidean_flow x d n hn p hp N hN
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast hN)
  have hqI : q ∈ range I := ⟨(chartAt (EuclideanHalfSpace 4) p) p,rfl⟩
  have hsame : v q = actualInwardEuclideanChartVector x d n hn p q :=
    mem_of_mem_nhdsWithin (a := q) (s := range I)
      (t := {z | v z = actualInwardEuclideanChartVector x d n hn p z}) hqI hnear
  have hvq : 0 < (v q).ofLp 0 := by
    rw [hsame]
    exact actualInwardEuclideanChartVector_center_normal_pos x d n hn p hp
  obtain ⟨u,hu,hueq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨W,hWu,hW,hqW⟩ := mem_nhds_iff.mp hu
  obtain ⟨U,hU,hpre,hcoeff⟩ := halfspace_smooth_ambient_domain
    (actualInwardChartDomain_open x d n hn p) (actualInwardChartVector_smoothOn x d n hn p)
  have hqU : q ∈ U := by
    have hh := actualInwardChartDomain_boundary_center x d n hn p hp
    rw [←hpre] at hh
    exact hh
  obtain ⟨a,ha,hstay⟩ := finiteGlobalFlow_local_box v hK hv1 (hW.inter hU) ⟨hqW,hqU⟩
  obtain ⟨b,hb,hinward⟩ := finiteGlobalFlow_strictly_inward v hK hv1 q hvq
  refine ⟨v,K,hK,min a b,lt_min ha hb,hv,hc,hnear,?_⟩
  intro y hyI hy t ht htδ
  have hy0 : 0 ≤ y.ofLp 0 := by
    rcases hyI with ⟨z,rfl⟩
    exact z.property
  have hta : |t| < a := by
    rw [abs_of_nonneg ht]
    exact lt_of_lt_of_le htδ (min_le_left _ _)
  have hroom := hstay y (lt_of_lt_of_le hy (min_le_left _ _)) t hta
  have hpositive : 0 < t → 0 < (ODE.globalSolution v hK y t).ofLp 0 := by
    intro htpos
    exact lt_of_le_of_lt hy0 (hinward y (lt_of_lt_of_le hy (min_le_right _ _)) t htpos
      (lt_of_lt_of_le htδ (min_le_right _ _)))
  have hnonneg : 0 ≤ (ODE.globalSolution v hK y t).ofLp 0 := by
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · rw [←ht0,ODE.globalSolution_zero]
      exact hy0
    · exact (hpositive htpos).le
  have hI : ODE.globalSolution v hK y t ∈ range I := ⟨⟨_,hnonneg⟩,rfl⟩
  refine ⟨hI,?_,hueq ⟨hWu hroom.1,hI⟩,hpositive⟩
  rw [←hpre]
  change I (I.symm (ODE.globalSolution v hK y t)) ∈ U
  rw [I.right_inv hI]
  exact hroom.2

#print axioms actualInwardChart_finiteOrder_positive_flow_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

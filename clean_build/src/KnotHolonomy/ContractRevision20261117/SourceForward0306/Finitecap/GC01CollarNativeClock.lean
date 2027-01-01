import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SpecifiedFlowClock
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartBoundaryReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarCoordinateDerivative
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

/-- The actual original defining function, pulled back by the original chart
inverse, is smooth on that actual halfspace chart target. -/
theorem actualChartDefiner_smoothOn (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ContDiffOn ℝ ∞ (actualBoundaryDefiningCandidate x d n hn ∘ (extChartAt I p).symm)
      (extChartAt I p).target := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  exact ((actualBoundaryDefiningCandidate_smooth x d n hn).contMDiffOn (s := Set.univ) |>.comp
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p) (fun _ _ => mem_univ _)).contDiffOn

/-- Exact SAME original clock on positive collar coordinates, with the
zero-time initial point proved to lie on the original native boundary. -/
theorem actualCollarCoordinate_native_clock (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∀ (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (K : NNReal) (hv : LipschitzWith K v) (a : ℝ), 0 < a →
      (∀ y ∈ range I, dist y q < a → ∀ t ∈ Set.Ico 0 a,
        ODE.globalSolution v hv y t ∈ range I ∧
        I.symm (ODE.globalSolution v hv y t) ∈ actualInwardChartDomain x d n hn p ∧
        v (ODE.globalSolution v hv y t) =
          actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t)) →
      ∀ z : EuclideanSpace ℝ (Fin 4), dist (z - normalProjection4 z) q < a →
        z.ofLp 0 ∈ Set.Ico 0 a →
        actualBoundaryDefiningCandidate x d n hn ((extChartAt I p).symm (collarCoordinateFlow4 v hv z)) =
          z.ofLp 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro v K hv a ha hbox z hz ht
  let y := z - normalProjection4 z
  have hy0 : y.ofLp 0 = 0 := by
    change z.ofLp 0 - (normalProjection4 z).ofLp 0 = 0
    rw [normalProjection4_zero_coordinate,sub_self]
  have hyI : y ∈ range I := ⟨⟨y,hy0.ge⟩,rfl⟩
  have hmap : MapsTo (ODE.globalSolution v hv y) (Set.Ico 0 a) (extChartAt I p).target := by
    intro s hs
    have hb := hbox y hyI hz s hs
    have hpos : 0 ≤ (ODE.globalSolution v hv y s).ofLp 0 := by
      rcases hb.1 with ⟨u,hu⟩
      exact hu ▸ u.property
    exact ⟨hpos,hb.2.1.1⟩
  have hytarget : y ∈ (extChartAt I p).target := by
    have h := hmap (show (0 : ℝ) ∈ Set.Ico 0 a from ⟨le_rfl,ha⟩)
    simpa only [ODE.globalSolution_zero] using h
  have hyB := actualChart_normal_zero_boundary x d n hn p y hytarget hy0
  have hc := actualSpecifiedFlow_unitTime x d n hn p v K hv y a ha hmap
    (fun s hs => (hbox y hyI hz s hs).2.1.2)
    (fun s hs => (hbox y hyI hz s hs).2.2) (z.ofLp 0) ht
  rw [actualBoundaryDefiningCandidate_zero x d n hn _ hyB,zero_add] at hc
  exact hc

#print axioms actualChartDefiner_smoothOn
#print axioms actualCollarCoordinate_native_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleSeamFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Exact atlas factory. The seam family is kept as an EXPLICIT parameter,
so the eventual smooth-atlas proof can use the very same collar and its
already proved smoothness laws without an expensive witness-record wrapper. -/
def doubleAtlasFromSeam (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (c : actualBoundary x d n hn →
      OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ)) :
    Set (OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ)) :=
  range c ∪ range
    (fun q : Bool × CapFilledCarrier x d n => actualDoubleInteriorChart x d n hn q.1 q.2)

theorem doubleAtlasFromSeam_cover (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (c : actualBoundary x d n hn →
      OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ))
    (hc : ∀ (p : actualBoundary x d n hn) (side : Bool),
      inclusion (actualBoundary x d n hn) side p.val ∈ (c p).source)
    (z : ActualAuxiliaryDouble x d n hn) :
    ∃ e ∈ doubleAtlasFromSeam x d n hn c, z ∈ e.source := by
  classical
  obtain ⟨side,b,rfl⟩ := every_point_on_original_copy (actualBoundary x d n hn) z
  by_cases hb : b ∈ actualBoundary x d n hn
  · exact ⟨c ⟨b,hb⟩,Or.inl ⟨⟨b,hb⟩,rfl⟩,hc ⟨b,hb⟩ side⟩
  · exact ⟨actualDoubleInteriorChart x d n hn side b,
      Or.inr ⟨(side,b),rfl⟩,actualDoubleInteriorChart_center x d n hn side b hb⟩

def doubleChartedSpaceFromSeam (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (c : actualBoundary x d n hn →
      OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ))
    (hc : ∀ (p : actualBoundary x d n hn) (side : Bool),
      inclusion (actualBoundary x d n hn) side p.val ∈ (c p).source) :
    ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn) where
  atlas := doubleAtlasFromSeam x d n hn c
  chartAt z := Classical.choose (doubleAtlasFromSeam_cover x d n hn c hc z)
  mem_chart_source z := (Classical.choose_spec (doubleAtlasFromSeam_cover x d n hn c hc z)).2
  chart_mem_atlas z := (Classical.choose_spec (doubleAtlasFromSeam_cover x d n hn c hc z)).1

/-- Actual original-input constructor: no seam chart or collar is assumed.
This is the topological-atlas milestone only; smoothness and original
orientation are still separate remaining obligations. -/
def actualDoubleTopologicalChartedSpace (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ChartedSpace ((Fin 3 → ℝ) × ℝ) (ActualAuxiliaryDouble x d n hn) := Classical.choice (by
  obtain ⟨ε,hε,γ,c,hi,hr⟩ := actualDouble_Euclidean_seam_family x d n hn
  have hc : ∀ (p : actualBoundary x d n hn) (side : Bool),
      inclusion (actualBoundary x d n hn) side p.val ∈ (c p).source := by
    intro p side
    have h := (hr p p side 0 ⟨le_rfl,hε⟩).1.mpr
      (actualBoundaryPartialChart_center x d n hn p)
    rwa [hi p.val p.property] at h
  exact ⟨doubleChartedSpaceFromSeam x d n hn c hc⟩)

#print axioms doubleAtlasFromSeam_cover
#print axioms doubleChartedSpaceFromSeam
#print axioms actualDoubleTopologicalChartedSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

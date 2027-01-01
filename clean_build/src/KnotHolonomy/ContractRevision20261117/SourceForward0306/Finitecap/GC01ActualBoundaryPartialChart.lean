import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryEuclideanModel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01OpenSubsetChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def homeomorphRestrictedImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) : S ≃ₜ (e '' S) :=
  e.subtype (by
    intro x
    constructor
    · intro hx; exact ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,hxy⟩
      exact (e.injective hxy) ▸ hy)

/-- A genuine boundary chart on the literal original F boundary. Its target
is an OPEN subset of ordered Euclidean three-space, not a formal chart record
with desired continuity fields assumed. -/
def actualBoundaryPartialChart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    OpenPartialHomeomorph (actualBoundary x d n hn) (Fin 3 → ℝ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p.val
  let S : Set (actualBoundary x d n hn) := {b | b.val ∈ e.source}
  let T : Set nativeHalfBoundary4 := {z | z.val ∈ e.target}
  let J := nativeBoundaryEuclideanHomeomorph
  let E : S ≃ₜ (J '' T) :=
    (actualBoundaryChartHomeomorph x d n hn p.val).trans (homeomorphRestrictedImage J T)
  exact openSubsetChart S (J '' T)
    (boundaryChartRestriction_source_open (actualBoundary x d n hn) e)
    (J.isOpenMap T (boundaryChartRestriction_target_open nativeHalfBoundary4 e)) E p 0

theorem actualBoundaryPartialChart_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (actualBoundaryPartialChart x d n hn p).source =
      {b : actualBoundary x d n hn | b.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).source} := rfl

theorem actualBoundaryPartialChart_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    p ∈ (actualBoundaryPartialChart x d n hn p).source := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact mem_chart_source (EuclideanHalfSpace 4) p.val

#print axioms actualBoundaryPartialChart
#print axioms actualBoundaryPartialChart_source
#print axioms actualBoundaryPartialChart_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06PositiveWindowCohomology
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
variable {r : ℝ} (s t : positiveWindow r)
local notation "Ss" => windowSliceH (Y:=Y) (E:=E)
local notation "Pp" => windowProjectionH (Y:=Y) (E:=E) (r:=r)
theorem sliceH_independent (k : ℕ) : Ss s k = Ss t k := by
  calc
    Ss s k = (Ss s k).comp ((Pp k).comp (Ss t k)) := by rw [windowBackFromBoundary]; rfl
    _ = ((Ss s k).comp (Pp k)).comp (Ss t k) := rfl
    _ = Ss t k := by rw [windowOntoBoundary]; rfl
open GC01 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Bnd" => Boundary x d n hn
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IW" => (IB).prod 𝓘(ℝ,ℝ)
def actualWindowEquiv (k : ℕ) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact LinearEquiv.ofLinearMap (windowSliceH (Y:=Bnd) (E:=Fin 3 → ℝ) s k)
    (windowProjectionH (Y:=Bnd) (E:=Fin 3 → ℝ) (r:=r) k)
    (windowOntoBoundary (Y:=Bnd) (E:=Fin 3 → ℝ) s k)
    (windowBackFromBoundary (Y:=Bnd) (E:=Fin 3 → ℝ) s k)
theorem actualWindowEquiv_no_slice_choice (k : ℕ) :
    (actualWindowEquiv s x d n hn k).toLinearMap =
      (actualWindowEquiv t x d n hn k).toLinearMap := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact sliceH_independent (E:=Fin 3 → ℝ) (Y:=Bnd) s t k
#print axioms sliceH_independent
#print axioms actualWindowEquiv
#print axioms actualWindowEquiv_no_slice_choice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06

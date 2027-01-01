import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03LocalWedgeLeibnizOneTwo
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedOneWedge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ExactCoordinateDetermination
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn
local notation "D" => capComplexDLinear x d n hn
local notation "coord" => retainedCoordinate x d n hn

theorem retainedWedge₂₂_coordinate (a b : Forms 2) (p : M) (z : E4) :
    coord 4 (retainedWedge₂₂ x d n hn a b) p z =
      complexWedge₂₂ (coord 2 a p z) (coord 2 b p z) :=
  complexWedge₂₂_comp _ _ _

theorem retainedCoordinate_sub (k : ℕ) (a b : Forms k) (p : M) (z : E4) :
    coord k (a - b) p z = coord k a p z - coord k b p z := rfl

theorem retainedWedgeLeibniz₁₂ (a : Forms 1) (b : Forms 2) :
    D 3 (retainedWedge₁ x d n hn 2 a b) =
      retainedWedge₂₂ x d n hn (D 1 a) b - retainedWedge₁ x d n hn 3 a (D 2 b) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  apply retainedForm_eq_of_center_coordinates x d n hn 4
  intro p
  let z := C p p
  have hz : z ∈ (C p).target := (C p).map_source (mem_chart_source E4 p)
  rw [retainedCoordinate_sub,retainedD_coordinate _ _ _ _ 3 _ _ _ hz,
    retainedWedge₁_coordinate,retainedWedge₂₂_coordinate,retainedWedge₁_coordinate]
  change extDerivWithin (fun y => complexWedge₁ 2 (coord 1 a p y) (coord 2 b p y)) (C p).target z =
    complexWedge₂₂ (coord 2 (D 1 a) p z) (coord 2 b p z) -
      complexWedge₁ 3 (coord 1 a p z) (coord 3 (D 2 b) p z)
  rw [retainedD_coordinate x d n hn 1 a p z hz,retainedD_coordinate x d n hn 2 b p z hz]
  exact localWedgeLeibniz₁₂ (coord 1 a p) (coord 2 b p) (C p).target z
    (retainedCoordinate_smooth x d n hn 1 a p) (retainedCoordinate_smooth x d n hn 2 b p)
    hz ((C p).open_target.uniqueDiffWithinAt hz)

#print axioms retainedWedgeLeibniz₁₂
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

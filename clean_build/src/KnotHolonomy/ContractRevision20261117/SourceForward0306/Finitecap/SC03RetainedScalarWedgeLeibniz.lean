import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexScalarWedgeLeibniz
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
local notation "I4" => 𝓘(ℝ,E4)
local notation "coord" => retainedCoordinate x d n hn

def retainedWedge₀ (k : ℕ) (a : Forms 0) (b : Forms k) : Forms k := by
  refine ⟨fun p => complexWedge₀ (E := E4) k (a.val p) (b.val p), ?_⟩
  intro p
  have h := complexWedge₀_smooth (E := E4) k (coord 0 a p) (coord k b p) (C p).target
    (retainedCoordinate_smooth x d n hn 0 a p)
    (retainedCoordinate_smooth x d n hn k b p)
  apply h.congr
  intro z _
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := (mfderiv I4 I4 (C p).symm z ∘SL
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  change (complexWedge₀ (E := E4) k (a.val ((C p).symm z)) (b.val ((C p).symm z))).compContinuousLinearMap F
    = complexWedge₀ (E := E4) k ((a.val ((C p).symm z)).compContinuousLinearMap F)
      ((b.val ((C p).symm z)).compContinuousLinearMap F)
  exact complexWedge₀_comp (E := E4) (F := E4) _ _ _ _

theorem retainedWedge₀_coordinate (k : ℕ) (a : Forms 0) (b : Forms k) (p : M) :
    coord k (retainedWedge₀ x d n hn k a b) p =
      fun z => complexWedge₀ (E := E4) k (coord 0 a p z) (coord k b p z) := by
  funext z
  exact complexWedge₀_comp (E := E4) (F := E4) _ _ _ _

theorem retainedWedge₀_support (k : ℕ) (a : Forms 0) (b : Forms k) :
    retainedSupport x d n hn k (retainedWedge₀ x d n hn k a b) ⊆
      retainedSupport x d n hn 0 a ∩ retainedSupport x d n hn k b := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro p hp
  constructor <;> apply subset_closure <;> intro hz <;> apply hp <;>
    change complexWedge₀ (E := E4) k (a.val p) (b.val p) = 0 <;> rw [hz] <;> ext v
  · change (0 : ℂ) * b.val p v = 0
    exact zero_mul _
  · change (a.val p Fin.elim0) * (0 : ℂ) = 0
    exact mul_zero _

theorem retainedCoordinate_add (k : ℕ) (a b : Forms k) (p : M) (z : E4) :
    coord k (a + b) p z = coord k a p z + coord k b p z := rfl

theorem retainedWedgeLeibniz₀ (k : ℕ) (a : Forms 0) (b : Forms k) :
    D k (retainedWedge₀ x d n hn k a b) =
      retainedWedge₁ x d n hn k (D 0 a) b + retainedWedge₀ x d n hn (k+1) a (D k b) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  apply retainedForm_eq_of_center_coordinates x d n hn (k+1)
  intro p
  let z := C p p
  have hz : z ∈ (C p).target := (C p).map_source (mem_chart_source E4 p)
  rw [retainedCoordinate_add,retainedD_coordinate _ _ _ _ k _ _ _ hz,
    retainedWedge₀_coordinate,retainedWedge₁_coordinate,retainedWedge₀_coordinate]
  change extDerivWithin (fun y => complexWedge₀ k (coord 0 a p y) (coord k b p y)) (C p).target z =
    complexWedge₁ k (coord 1 (D 0 a) p z) (coord k b p z) +
    complexWedge₀ (k+1) (coord 0 a p z) (coord (k+1) (D k b) p z)
  rw [retainedD_coordinate x d n hn 0 a p z hz,retainedD_coordinate x d n hn k b p z hz]
  exact localWedgeLeibniz₀ k (coord 0 a p) (coord k b p) (C p).target z
    (retainedCoordinate_smooth x d n hn 0 a p) (retainedCoordinate_smooth x d n hn k b p)
    hz ((C p).open_target.uniqueDiffWithinAt hz)

#print axioms retainedWedge₀_support
#print axioms retainedWedgeLeibniz₀
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

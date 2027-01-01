import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexOneWedgeSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualSmoothMiddleWedge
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
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn
local notation "I4" => 𝓘(ℝ,E4)

def retainedWedge₁ (k : ℕ) (a : Forms 1) (b : Forms k) : Forms (k+1) := by
  refine ⟨fun p => complexWedge₁ (E := E4) k (a.val p) (b.val p), ?_⟩
  intro p
  let AA : E4 → CAM 1 := retainedCoordinate x d n hn 1 a p
  let BB : E4 → CAM k := retainedCoordinate x d n hn k b p
  let T : Set E4 := (C p).target
  have ha : ContDiffOn ℝ ∞ AA T := retainedCoordinate_smooth x d n hn 1 a p
  have hb : ContDiffOn ℝ ∞ BB T := retainedCoordinate_smooth x d n hn k b p
  have h := complexWedge₁_smooth ha hb
  apply h.congr
  intro z _
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := (mfderiv I4 I4 (C p).symm z ∘SL
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  change (complexWedge₁ (E := E4) k (a.val ((C p).symm z)) (b.val ((C p).symm z))).compContinuousLinearMap F
    = complexWedge₁ (E := E4) k ((a.val ((C p).symm z)).compContinuousLinearMap F)
      ((b.val ((C p).symm z)).compContinuousLinearMap F)
  exact complexWedge₁_comp (E := E4) (F := E4) _ _ _ _

theorem retainedWedge₁_coordinate (k : ℕ) (a : Forms 1) (b : Forms k) (p : M) :
    retainedCoordinate x d n hn (k+1) (retainedWedge₁ x d n hn k a b) p =
      fun z => complexWedge₁ (E := E4) k (retainedCoordinate x d n hn 1 a p z)
        (retainedCoordinate x d n hn k b p z) := by
  funext z
  exact complexWedge₁_comp (E := E4) (F := E4) _ _ _ _

theorem retainedWedge₁_support (k : ℕ) (a : Forms 1) (b : Forms k) :
    retainedSupport x d n hn (k+1) (retainedWedge₁ x d n hn k a b) ⊆
      retainedSupport x d n hn 1 a ∩ retainedSupport x d n hn k b := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro p hp
  have h₀ (j : ℕ) (v : Fin j → E4) : (0 : CAM j) v = (0 : ℂ) := rfl
  constructor <;> apply subset_closure <;> intro hz <;> apply hp <;>
    change complexWedge₁ (E := E4) k (a.val p) (b.val p) = 0 <;> rw [hz] <;>
    ext v <;> simp [complexWedge₁_apply (E := E4),h₀]

#print axioms retainedWedge₁_coordinate
#print axioms retainedWedge₁_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

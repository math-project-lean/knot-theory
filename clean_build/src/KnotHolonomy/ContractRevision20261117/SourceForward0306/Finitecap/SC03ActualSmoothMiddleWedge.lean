import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03WedgeCompositionSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ConjugationExactDCommutes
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

def retainedWedge₂₂ (a b : Forms 2) : Forms 4 := by
  refine ⟨fun p => complexWedge₂₂ (a.val p) (b.val p), ?_⟩
  intro p
  let AA : E4 → CAM 2 := retainedCoordinate x d n hn 2 a p
  let BB : E4 → CAM 2 := retainedCoordinate x d n hn 2 b p
  let T : Set E4 := (C p).target
  have ha : ContDiffOn ℝ ∞ AA T := retainedCoordinate_smooth x d n hn 2 a p
  have hb : ContDiffOn ℝ ∞ BB T := retainedCoordinate_smooth x d n hn 2 b p
  have h := complexWedge₂₂_smooth ha hb
  apply h.congr
  intro z _
  letI := capInteriorEuclideanChartedSpace x d n hn
  let F := (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (C p).symm z ∘SL
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  change ((complexWedge₂₂ (a.val ((C p).symm z)) (b.val ((C p).symm z))).compContinuousLinearMap F)
    = complexWedge₂₂ ((a.val ((C p).symm z)).compContinuousLinearMap F)
      ((b.val ((C p).symm z)).compContinuousLinearMap F)
  exact complexWedge₂₂_comp _ _ _

theorem retainedWedge₂₂_support (a b : Forms 2) :
    retainedSupport x d n hn 4 (retainedWedge₂₂ x d n hn a b) ⊆
      retainedSupport x d n hn 2 a ∩ retainedSupport x d n hn 2 b := by
  apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
  intro p hp
  constructor <;> apply subset_closure <;> intro hz <;> apply hp <;>
    change complexWedge₂₂ (a.val p) (b.val p) = 0 <;> rw [hz] <;>
    ext v <;> simp [complexWedge₂₂_apply]

theorem retainedWedge₂₂_hermitian (a b : Forms 2) :
    retainedConj x d n hn 4 (retainedWedge₂₂ x d n hn a (retainedConj x d n hn 2 b)) =
      retainedWedge₂₂ x d n hn b (retainedConj x d n hn 2 a) := by
  apply Subtype.ext
  funext p
  change Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap
      (complexWedge₂₂ (a.val p) ((retainedConj x d n hn 2 b).val p)) = _
  rw [complexWedge₂₂_conj]
  change complexWedge₂₂ ((retainedConj x d n hn 2 a).val p)
    ((retainedConj x d n hn 2 (retainedConj x d n hn 2 b)).val p) = _
  rw [retainedConj_involution]
  exact complexWedge₂₂_comm _ _

#print axioms retainedWedge₂₂_support
#print axioms retainedWedge₂₂_hermitian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

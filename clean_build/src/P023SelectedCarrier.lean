import DR01ActualIntersectionCarrier
import P013SelectedChartTransport
import P013ActualLocalToGlobal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open Set Function CategoryTheory Topology
open scoped Topology Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected
open GC01 GC12 DR01 P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "DF" => range (inclusion B true)

/-- Literal transport from the DR01 open carrier to AD04's original
selected-index carrier. It changes only the nested subtype presentation. -/
def openToSelected (S : DF → Set DM) (a : Finset DF) (hS : ∀ p, IsOpen (S p))
    (J : Set DF) (hJa : J ⊆ (↑a : Set DF)) :
    actualIntersectionOpen x d n hn S a hS J hJa ≃ₜ
      DR03.selectedLocal x d n hn S a J :=
  (actualIntersectionHomeomorph x d n hn S a hS J hJa).trans
    (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa)

theorem openToSelected_intoCap (S : DF → Set DM) (a : Finset DF)
    (hS : ∀ p, IsOpen (S p)) (J : Set DF) (hJa : J ⊆ (↑a : Set DF))
    (y : actualIntersectionOpen x d n hn S a hS J hJa) :
    DR03.localIntoCap x d n hn S a J (openToSelected x d n hn S a hS J hJa y) = y.val := by
  change projection B (inclusion B true y.val) = y.val
  exact projection_inclusion B true y.val

theorem openToSelected_symm_intoCap (S : DF → Set DM) (a : Finset DF)
    (hS : ∀ p, IsOpen (S p)) (J : Set DF) (hJa : J ⊆ (↑a : Set DF))
    (y : DR03.selectedLocal x d n hn S a J) :
    ((openToSelected x d n hn S a hS J hJa).symm y).val =
      DR03.localIntoCap x d n hn S a J y := rfl

theorem openToSelected_face (S : DF → Set DM) (a : Finset DF)
    (hS : ∀ p, IsOpen (S p)) (J : Set DF) (hJa : J ⊆ (↑a : Set DF))
    (y : actualIntersectionOpen x d n hn S a hS J hJa) :
    openToSelected x d n hn S a hS J hJa y ∈ selectedFace x d n hn S a J ↔
      y.val ∈ B := by
  change inclusion B true y.val ∈ DF \ range (actualInteriorInclusion x d n hn) ↔ y.val ∈ B
  exact actual_trueCopy_boundary_iff x d n hn y.val

/-- Increasing the label set restricts the open in the original
contravariant direction, without changing any physical point. -/
def openRestriction (S : DF → Set DM) (a : Finset DF) (hS : ∀ p, IsOpen (S p))
    (J K : Set DF) (hJa : J ⊆ (↑a : Set DF)) (hKa : K ⊆ (↑a : Set DF))
    (hJK : J ⊆ K) :
    C(actualIntersectionOpen x d n hn S a hS K hKa,
      actualIntersectionOpen x d n hn S a hS J hJa) := by
  refine ⟨fun y => ⟨y.val, ?_⟩, ?_⟩
  · change inclusion B true y.val ∈ ⋂ p ∈ J, S p
    exact mem_iInter₂.mpr (fun p hp => mem_iInter₂.mp y.property p (hJK hp))
  · exact continuous_subtype_val.subtype_mk _

theorem openToSelected_restriction (S : DF → Set DM) (a : Finset DF)
    (hS : ∀ p, IsOpen (S p)) (J K : Set DF)
    (hJa : J ⊆ (↑a : Set DF)) (hKa : K ⊆ (↑a : Set DF)) (hJK : J ⊆ K)
    (y : actualIntersectionOpen x d n hn S a hS K hKa) :
    openToSelected x d n hn S a hS J hJa (openRestriction x d n hn S a hS J K hJa hKa hJK y) =
      DR03.localRestriction x d n hn S a hJK
        (openToSelected x d n hn S a hS K hKa y) := rfl

#print axioms openToSelected_intoCap
#print axioms openToSelected_symm_intoCap
#print axioms openToSelected_face
#print axioms openToSelected_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected

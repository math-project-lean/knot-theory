import DR01ActualLocalContraction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

structure GC12GeometrySelectionCore
    {M : Type*} [TopologicalSpace M] (F U : Set M)
    (Local : (S : F → Set M) → (labels : Finset F) → (∀ p, IsOpen (S p)) →
      (J : Set F) → J ⊆ (↑labels : Set F) → Type*) where
  S : F → Set M
  labels : Finset F
  open_sets : ∀ p, IsOpen (S p)
  cover : F ⊆ ⋃ p ∈ labels, S p
  localGeometry : ∀ J : Set F, J.Nonempty → ∀ hJ : J ⊆ (↑labels : Set F),
    (∀ p ∈ J, p.val ∉ U) → ((⋂ p ∈ J, S p) ∩ F).Nonempty →
    Local S labels open_sets J hJ


abbrev ActualGC12Selection (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :=
  GC12GeometrySelectionCore
    (range (inclusion (actualBoundary x d n hn) true))
    (range (actualInteriorInclusion x d n hn))
    (fun S labels open_sets J hJ => ActualLocalContraction x d n hn
      (actualIntersectionOpen x d n hn S labels open_sets J hJ))

#print axioms ActualGC12Selection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

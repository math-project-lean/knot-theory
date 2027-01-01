import P026NativeRoute2ExceptionalOriginalEnds
import P026TrivialityAttachment

/-! The literal original closed ends and exceptional spheres form the one
closed carrier on which the distinguished frame block will be active. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option debug.skipKernelTC false
open Set Function Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
variable {K : Representative} (d : ImmersedDisk K)

def originalSpecialClosed : Set (Completion.Ambient d) :=
  (originalClosedEnd d true ∪ originalClosedEnd d false) ∪
    ⋃ y : ActualDoublePoint d,
      range (fun s : BlowupSphere => Completion.ambientCore d (globalExceptionalMap d y s))

theorem originalSpecialClosed_isClosed [T2Space (Completion.Ambient d)] :
    IsClosed (originalSpecialClosed d) := by
  classical
  letI : Fintype (ActualDoublePoint d) := Fintype.ofFinite _
  apply ((originalClosedEnd_isClosed d true).union (originalClosedEnd_isClosed d false)).union
  apply isClosed_iUnion_of_finite
  intro y
  exact (isCompact_range ((Completion.core_continuous (Completion.AmbientBoundary d)).comp
    (globalExceptionalMap_continuous d y))).isClosed

theorem originalSpecialClosed_ends :
    originalClosedEnd d true ∪ originalClosedEnd d false ⊆ originalSpecialClosed d :=
  fun _ h => Or.inl h

theorem originalSpecialClosed_exceptional (y : ActualDoublePoint d) (s : BlowupSphere) :
    Completion.ambientCore d (globalExceptionalMap d y s) ∈ originalSpecialClosed d :=
  Or.inr (mem_iUnion.mpr ⟨y, mem_range_self s⟩)

theorem originalCore_range_isCompact : IsCompact (range (Completion.ambientCore d)) :=
  isCompact_range (Completion.core_continuous (Completion.AmbientBoundary d))

#print axioms originalSpecialClosed_isClosed
#print axioms originalCore_range_isCompact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

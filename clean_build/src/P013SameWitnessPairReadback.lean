import P013LocalContraction
import P013SelectedChartTransport
import P013ActualLocalToGlobal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set CategoryTheory
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual
open GC01 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

variable (S : (range (inclusion (actualBoundary x d n hn) true)) → Set (ActualAuxiliaryDouble x d n hn)) (a : Finset (range (inclusion (actualBoundary x d n hn) true))) (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a)

abbrev clippedFace : Set ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true))) := {y | y.val ∈ (range (inclusion (actualBoundary x d n hn) true)) \ (range (actualInteriorInclusion x d n hn))}

variable (b : ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true)))) (H : (ContinuousMap.id ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true)))).Homotopy (ContinuousMap.const ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true))) b))
  (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true))), q.2.val ∈ (range (inclusion (actualBoundary x d n hn) true)) \ (range (actualInteriorInclusion x d n hn)) → (H q).val ∈ (range (inclusion (actualBoundary x d n hn) true)) \ (range (actualInteriorInclusion x d n hn)))

/-- Face restriction is the original GC12 face law, with its tuple arguments exposed. -/
def clippedFaceLaw : ∀ (t : unitInterval) (y : ↥((⋂ p ∈ J,S p) ∩ (range (inclusion (actualBoundary x d n hn) true)))),
    y ∈ clippedFace x d n hn S J → H (t,y) ∈ clippedFace x d n hn S J :=
  fun t y hy => hH (t,y) hy

/-- The selected face law has the identical underlying ambient point. -/
def selectedFaceLaw : ∀ (t : unitInterval) (y : DR03.selectedLocal x d n hn S a J),
    y ∈ selectedFace x d n hn S a J →
      actualSelectedIntersectionConjugateH x d n hn S a J hJa b H (t,y) ∈
        selectedFace x d n hn S a J := by
  intro t y hy
  exact hH (t,(actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa).symm y) hy

/-- The ordinary prism is literally the old clipped K. -/
theorem originalK_clipped :
    P013Local.originalK (clippedFace x d n hn S J) b H
      (clippedFaceLaw x d n hn S J b H hH) =
    clippedWitnessPairK (range (inclusion (actualBoundary x d n hn) true)) (range (actualInteriorInclusion x d n hn)) S J b H hH := rfl

/-- The ordinary selected prism is literally the old transported K'. -/
theorem originalK_selected (hb : b.val ∈ (range (inclusion (actualBoundary x d n hn) true)) \ (range (actualInteriorInclusion x d n hn))) :
    P013Local.originalK (selectedFace x d n hn S a J)
      (actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa b)
      (actualSelectedIntersectionConjugateH x d n hn S a J hJa b H)
      (selectedFaceLaw x d n hn S a J hJa b H hH) =
    actualSelectedIntersectionTransportedPairH x d n hn S a J hJa b H hb hH := rfl

#print axioms originalK_clipped
#print axioms originalK_selected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Actual

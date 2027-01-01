import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapCoverFiber001
import OriginalIncomingActualAxisDistance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingMetricDeck001
theorem actualIncomingBallProjection_fibre_int (n:ℕ) (hn:0<n) (a b:incomingCapBall) :
    incomingNativeBallMap n b=incomingNativeBallMap n a ↔ ∃ k:ℤ,b=incomingMetricDeck n k a := by
  constructor
  · intro eq
    have v : incomingNativeCover n b.val=incomingNativeCover n a.val := congrArg Subtype.val eq
    by_cases haz : incomingNormalCoordinate a.val=0
    · have hba : incomingNormalCoordinate b.val=0 :=
        (incomingNativeCover_axis_iff n b.val).mp (v.symm ▸ (incomingNativeCover_axis_iff n a.val).mpr haz)
      have hp : incomingPlaneProjection b.val=incomingPlaneProjection a.val := by
        simpa only [incomingNativeCover_plane] using congrArg incomingPlaneProjection v
      have ab : b=a := by
        apply Subtype.ext
        calc
          b.val=incomingPlaneProjection b.val+incomingNormalEmbedding (incomingNormalCoordinate b.val) := (incomingPlane_normal_split _).symm
          _=incomingPlaneProjection a.val+incomingNormalEmbedding (incomingNormalCoordinate a.val) := by rw [hp,hba,haz]
          _=a.val := incomingPlane_normal_split _
      exact ⟨0,by simpa only [incomingMetricDeck_zero,id_eq] using ab⟩
    · obtain ⟨k,hk⟩:=actualIncomingNativeCover_fiber n hn haz b.val v
      exact ⟨k,Subtype.ext hk⟩
  · rintro ⟨k,rfl⟩
    exact incomingMetricDeck_cover n hn k a
#print axioms actualIncomingBallProjection_fibre_int
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

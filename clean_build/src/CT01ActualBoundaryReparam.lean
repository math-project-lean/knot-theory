import CT01NativeOpenEdgeClock
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
open KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryParameter
namespace CT01ActualBoundaryReparam
/-- Reparametrize the exact source-facing whole intrinsic boundary by the
actual native finalized circle. No orientation or degree convention needed. -/
theorem original_boundary_factors_through_actual_native_circle
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    ∃ f : C(Circle,Circle), ∀ θ : Circle,
      positiveBoundaryCircleMap x.m (lt_of_lt_of_le (by decide : 0 < (2:ℕ)) x.hm) (f θ) =
      sourceCapBoundaryMap x d θ := by
  let hm : 0 < x.m := lt_of_lt_of_le (by decide : 0 < (2:ℕ)) x.hm
  let b := positiveBoundaryCircleMap x.m hm
  have hb : Continuous b := positiveBoundaryCircle_continuous x.m hm
  have hi : Injective b := by
    intro z w h
    exact positiveBoundaryCircle_injective x.m hm h
  have hf (θ : Circle) : ∃ z, b z = sourceCapBoundaryMap x d θ := by
    change sourceCapBoundaryMap x d θ ∈ range (positiveBoundaryCircleMap x.m hm)
    have e : range (positiveBoundaryCircleMap x.m hm) = range (sourceCapBoundaryMap x d) :=
      (positiveBoundaryCircleMap_range x.m hm).trans (sourceCapBoundaryMap_whole_range x d).symm
    rw [e]
    exact mem_range_self θ
  choose f hf using hf
  have hc : Continuous f := by
    apply (hb.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
    have e : b ∘ f = sourceCapBoundaryMap x d := funext hf
    exact e.symm ▸ (sourceCapBoundaryMap x d).contMDiff.continuous
  exact ⟨⟨f,hc⟩,hf⟩
#print axioms original_boundary_factors_through_actual_native_circle
end CT01ActualBoundaryReparam

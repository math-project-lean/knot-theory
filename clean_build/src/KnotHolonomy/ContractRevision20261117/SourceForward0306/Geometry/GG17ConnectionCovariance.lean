import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d)

theorem actual_B_deck_offAxis (k : ℤ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (v : Model 4) (a : AdjointModel) :
    actualReferenceCoverCoefficients S hS p (deckCoordinates nu k z.val)
      (deckCoordinateCLM nu k v) ((S.atlas.charts p).isotropy k a) =
    (S.atlas.charts p).isotropy k (actualReferenceCoverCoefficients S hS p z.val v a) := by
  obtain ⟨T,hT,hvalue⟩ := actual_localLift_value_exists S p z a
  have hn := actual_nativeDirection_deck S p hS k T hT z v
  unfold actualCoverDirection at hn
  rw [actual_localLift_deck_derivative S p k T hT z v,map_add] at hn
  have h := add_left_cancel hn
  simpa only [actual_localLift_deck S p k T z,hvalue] using h

/-- Full original uniformizer law, INCLUDING the branch axis. Both sides are
actual continuous selected-B expressions and the original off-axis source is
dense. Covariance is proved, never supplied as a desired SOURCE hypothesis. -/
theorem actualReferenceCoverCoefficients_deck (k : ℤ) (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v : Model 4) (a : AdjointModel) :
    actualReferenceCoverCoefficients S hS p (deckCoordinates nu k z)
      (deckCoordinateCLM nu k v) ((S.atlas.charts p).isotropy k a) =
    (S.atlas.charts p).isotropy k (actualReferenceCoverCoefficients S hS p z v a) := by
  let U := uniformizingSource S.completion nu (S.atlas.charts p).chart
  let I := ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap
  have hB := actualReferenceCoverCoefficients_smooth S hS p
  have hL : ContinuousOn (fun x => actualReferenceCoverCoefficients S hS p (deckCoordinates nu k x)
      (deckCoordinateCLM nu k v) ((S.atlas.charts p).isotropy k a)) U := by
    have hc := hB.comp (deckCoordinateCLM nu k).contDiff.contDiffOn
      (fun x hx => (S.atlas.charts p).deck_source k x hx)
    exact ((hc.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
  have hR : ContinuousOn (fun x => (S.atlas.charts p).isotropy k
      (actualReferenceCoverCoefficients S hS p x v a)) U := by
    exact (I.contDiff.comp_contDiffOn
      ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).continuousOn
  have he : EqOn
      (fun x => actualReferenceCoverCoefficients S hS p (deckCoordinates nu k x)
        (deckCoordinateCLM nu k v) ((S.atlas.charts p).isotropy k a))
      (fun x => (S.atlas.charts p).isotropy k (actualReferenceCoverCoefficients S hS p x v a))
      (OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :=
    fun x hx => actual_B_deck_offAxis S hS p k ⟨x,hx⟩ v a
  exact he.of_subset_closure hL hR (fun _ hx => hx.1)
    (actualUniformizingSource_subset_closure_offAxis S.completion nu (S.atlas.charts p).chart) hz

theorem actualReferenceCoverCoefficients_deck_operator (k : ℤ) (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart) (v : Model 4) :
    (actualReferenceCoverCoefficients S hS p (deckCoordinates nu k z) (deckCoordinateCLM nu k v)).comp
      ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap =
    ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (actualReferenceCoverCoefficients S hS p z v) := by
  apply ContinuousLinearMap.ext
  intro a
  exact actualReferenceCoverCoefficients_deck S hS p k z hz v a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actual_B_deck_offAxis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actualReferenceCoverCoefficients_deck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actualReferenceCoverCoefficients_deck_operator

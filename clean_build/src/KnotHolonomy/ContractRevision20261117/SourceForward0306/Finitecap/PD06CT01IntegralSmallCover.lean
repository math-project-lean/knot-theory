import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentMVShortExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits DifferentialGeometry.Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentMVShortExact
open KnotHolonomy.Geometry.SurfaceHomology
open CurrentSphereMVPushout

private abbrev ZChains := (SSet.chainComplexFunctor (ModuleCat ℤ)).obj integralSingularCoefficients

private theorem zChainColimit :
    PreservesColimitsOfShape WalkingSpan ZChains :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k =>
    inferInstanceAs (PreservesColimitsOfShape WalkingSpan
      ((evaluation SimplexCategoryᵒᵖ Type).obj (Opposite.op ⦋k⦌) ⋙ sigmaConst.obj integralSingularCoefficients))

private theorem zChainMono {A B : SSet} (a : A ⟶ B) [Mono a] :
    Mono (ZChains.map a) :=
  HomologicalComplex.mono_of_mono_f _ fun _ =>
    inferInstanceAs (Mono ((sigmaConst.obj integralSingularCoefficients).map (a.app _)))

/-- The genuine unnormalized integral chains on the two subsets and
their intersection, with small chains on their union. The exact signs
are plus on the first inclusion and minus on the second. -/
abbrev currentIntegralSmallCoverChainPushout {X : TopCat} (U V : Set X) :=
  letI := zChainColimit
  (currentSmallCoverPushout U V).map ZChains

theorem currentIntegralSmallCoverChainShortExact {X : TopCat} (U V : Set X) :
    (signedPushoutComplex (currentIntegralSmallCoverChainPushout U V).toCommSq).ShortExact := by
  have hm : Mono (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))) := inferInstance
  letI : Mono (ZChains.map (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))) := zChainMono _
  exact signedPushoutComplex_shortExact (currentIntegralSmallCoverChainPushout U V)

#print axioms currentIntegralSmallCoverChainShortExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentMVShortExact

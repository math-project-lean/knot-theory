import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualCompactRelativeCut
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02 PD06
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def sigmaCT08RetainedSourceContinuous :
    C(sigmaCT08RetainedSourceOpen x d G,originalSurfacePortion x d G) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ⟨sigmaCT08RetainedSourceLift x d G,
    (G.surfaceCore_smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩

def sigmaCT08RetainedSourceToSigma :
    C(sigmaCT08RetainedSourceOpen x d G,OriginalSigma x d G) :=
  (sigmaCT08RetainedMap x d G).comp (sigmaCT08RetainedSourceContinuous x d G)

private theorem change_native_chain_support_image {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y]
    (n : ℕ) (f : C(V,Y)) (K : Set V) (z : Chain n V) (s : SupportedIn n K z) :
    SupportedIn n (f '' K) ((integralSingularChainMap f).f n z) := by
  have maps : MapsTo f K (f '' K) := fun q hq => mem_image_of_mem f hq
  obtain ⟨b,hb⟩ := s
  refine ⟨(integralSingularChainMap (singularPairRestriction f maps)).f n b,?_⟩
  have e := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.Hom.f m n)
      (integralSingularChainMap_pair_square f maps)) b
  -- Source and target carry the same unnormalized functor.
  change (integralSingularChainMap f).f n
      (((integralSingularChainMap (singularSubspaceInclusion K)).f n).hom b) =
    ((integralSingularChainMap (singularSubspaceInclusion (f '' K))).f n).hom
      ((integralSingularChainMap (singularPairRestriction f maps)).f n b) at e
  rw [hb] at e
  exact e.symm

/-- The literal compact source cut is pushed into the actual retained
physical part of Sigma. Its differential is literally the push of the
same denominator one-chain; compactness is preserved on the actual image. -/
theorem original_CT08_compact_cut_literal_push
    (z : Chain 2 (PuncturedSource d.disk)) (orig : SourceFundamentalCycle d.disk z)
    (K : Set (PuncturedSource d.disk)) (ck : IsCompact K)
    (tk : K ⊆ sigmaCT08RetainedSourceOpen x d G)
    (kb : Disjoint K ((modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d.disk))) :
    let U : Set (PuncturedSource d.disk) := sigmaCT08RetainedSourceOpen x d G
    let A := subspaceIntersection Kᶜ U
    let f := sigmaCT08RetainedSourceToSigma x d G
    let i := singularSubspaceInclusion U
    ∃ h : SupportedIn 1 Kᶜ ((integralSingularChains (PuncturedSource d.disk)).d 2 1 z),
    ∃ c : Chain 2 U, ∃ b : Chain 1 A,
    ∃ hb : ((integralSingularChainMap (singularSubspaceInclusion A)).f 1).hom b =
      (integralSingularChains U).d 2 1 c,
      integralRelativeHomologyMap 2 i (subspaceIntersection_mapsTo Kᶜ U)
        (originalRelativeTwoClass A c ⟨b,hb⟩) = originalRelativeTwoClass Kᶜ z h ∧
      (integralSingularChains (OriginalSigma x d G)).d 2 1 ((integralSingularChainMap f).f 2 c) =
        (integralSingularChainMap (f.comp (singularSubspaceInclusion A))).f 1 b ∧
      ∃ C₀ : Set (OriginalSigma x d G), IsCompact C₀ ∧
        C₀ ⊆ range (sigmaCT08RetainedMap x d G) ∧
        SupportedIn 2 C₀ ((integralSingularChainMap f).f 2 c) := by
  dsimp only
  let f := sigmaCT08RetainedSourceToSigma x d G
  obtain ⟨h,c,L,lc,ls,b,hb,cut⟩ := original_CT08_source_relative_compact_cut x d G z orig K ck tk kb
  refine ⟨h,c,b,hb,cut,?_,f '' L, lc.image f.continuous,?_,change_native_chain_support_image 2 f L c ls⟩
  · have step :
        (integralSingularChainMap f).f 1 ((integralSingularChains _).d 2 1 c) =
          (integralSingularChains _).d 2 1 ((integralSingularChainMap f).f 2 c) := by
      exact (ConcreteCategory.congr_hom ((integralSingularChainMap f).comm 2 1) c).symm
    exact step.symm.trans ((congrArg ((integralSingularChainMap f).f 1).hom hb).symm.trans
      (ConcreteCategory.congr_hom
      (congrArg (fun m => HomologicalComplex.Hom.f m 1)
        (integralSingularChainMap_comp (singularSubspaceInclusion _) f)) b).symm)
  · rintro y ⟨p,_,rfl⟩
    exact ⟨sigmaCT08RetainedSourceLift x d G p,rfl⟩

#print axioms original_CT08_compact_cut_literal_push
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

abbrev sigmaCT08IntegralProjection (A : Set (OriginalSigma x d G)) :=
  cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))

private theorem original_projection_kills_map_into_set
    {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    (A : Set X) (f : C(V,X)) (inside : ∀ y, f y ∈ A) (j : ℕ)
    (u : (integralSingularChains V).X j) :
    ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f j).hom
      ((integralSingularChainMap f).f j u) = 0 := by
  let F : C(V,A) := ⟨fun y => ⟨f y,inside y⟩,f.continuous.subtype_mk _⟩
  let i := singularSubspaceInclusion A
  have h : i.comp F = f := by ext y; rfl
  let a := integralSingularChainMap F
  let b := integralSingularChainMap i
  have e : a ≫ b = integralSingularChainMap f := (integralSingularChainMap_comp F i).symm.trans
    (congrArg (fun g : C(V,X) => integralSingularChainMap g) h)
  have fe := ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.Hom.f q j) e) u
  change (b.f j).hom ((a.f j).hom u) = (integralSingularChainMap f).f j u at fe
  rw [←fe]
  exact ConcreteCategory.congr_hom
    (congrArg (fun q => HomologicalComplex.Hom.f q j) (cokernel.condition b)) ((a.f j).hom u)

/-- The exact pointed quotient of the signed closure reads only the
retained original chain wherever both actual cap maps avoid the point.
This is an equality of actual chains before taking homology. -/
theorem sigmaCT08RetainedProjection
    (p : OriginalSigma x d G)
    (hi : ∀ y, sigmaCT08IncomingMap x d G y ≠ p)
    (ho : ∀ y, sigmaCT08OutgoingMap x d G y ≠ p)
    (z : (integralSingularChains (originalSurfacePortion x d G)).X 2)
    (a : (integralSingularChains physicalIncomingDisk).X 2)
    (b : (integralSingularChains (outgoingParameterOpen x d)).X 2) :
    ((sigmaCT08IntegralProjection x d G ({p}ᶜ)).f 2).hom
      (sigmaCT08ClosedChain x d G z a b) =
    ((sigmaCT08IntegralProjection x d G ({p}ᶜ)).f 2).hom
      ((integralSingularChainMap (sigmaCT08RetainedMap x d G)).f 2 z) := by
  have hI := original_projection_kills_map_into_set ({p}ᶜ) (sigmaCT08IncomingMap x d G) hi 2 a
  have hO := original_projection_kills_map_into_set ({p}ᶜ) (sigmaCT08OutgoingMap x d G) ho 2 b
  unfold sigmaCT08ClosedChain sigmaCT08IntegralProjection
  rw [map_sub,map_add,hI,hO,add_zero,sub_zero]
#print axioms sigmaCT08RetainedProjection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

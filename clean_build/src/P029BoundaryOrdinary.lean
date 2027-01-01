import P029BoundaryIntegration
import P029OrdinaryMaps
import P029CategoricalNaturality

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q,AddCommGroup (OmegaB x d n hn q) := boundaryGroups x d n hn
local instance : ∀q,Module ℂ (OmegaB x d n hn q) := boundaryMods x d n hn

abbrev ordinaryBoundaryChains :=
  (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).left.chainComplex rationalCoeff

def admissibleEquiv (q : ℕ) : BoundaryCohomology x d n hn q ≃ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (boundaryChains x d n hn)).homology q :=
  P029Categorical.cohomologyEquiv
    (coefficientDualComplex ℂ complexCoeff (boundaryChains x d n hn)) q

/-- The boundary part of the same fixed AD06 comparison, retaining rational
chains and the original pointwise complex coefficient module. -/
def ordinaryIso (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (ordinaryBoundaryChains x d n hn)).homology q ≅
      (coefficientDualComplex ℂ complexCoeff (boundaryChains x d n hn)).homology q :=
  letI := AD06.boundary_quasiIso x d n hn raw
  coefficientCohomologyIsoFromSplitCone ℂ complexCoeff (AD06.boundaryMap x d n hn) q

def ordinaryH (q : ℕ) : HB x d n hn q →ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (ordinaryBoundaryChains x d n hn)).homology q :=
  (ordinaryIso x d n hn raw q).inv.hom.comp
    ((admissibleEquiv x d n hn q).toLinearMap.comp (integrationH x d n hn q))

def admissibleRestrictionH (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (boundaryChains x d n hn)).homology q :=
  (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff)) q).hom

def ordinaryRestrictionH (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (ordinaryBoundaryChains x d n hn)).homology q :=
  (HomologicalComplex.homologyMap (coefficientDualMap ℂ complexCoeff
    (SSet.chainComplexMap (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).hom rationalCoeff)) q).hom

theorem original_inclusion_square :
    AD06.boundaryMap x d n hn ≫
        SSet.chainComplexMap (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).hom rationalCoeff =
      SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff ≫
        AD06.absoluteMap x d n hn := by
  let T := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  change T.map _ ≫ T.map _ = T.map _ ≫ T.map _
  rw [←Functor.map_comp,←Functor.map_comp]
  exact congrArg T.map (filledSmoothBoundaryInclusion x d n hn).w

theorem original_cohomology_inclusion_square (q : ℕ) :
    (ordinaryIso x d n hn raw q).hom.hom.comp (ordinaryRestrictionH x d n hn q) =
      (admissibleRestrictionH x d n hn q).comp
        (AD06.absoluteComplexCohomologyIso x d n hn raw q).hom.hom := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap
      (coefficientDualMap ℂ complexCoeff f) q) (original_inclusion_square x d n hn)
  simp only [coefficientDualMap_comp,HomologicalComplex.homologyMap_comp] at h
  exact ModuleCat.hom_ext_iff.mp h

theorem admissibleEquiv_restriction (q : ℕ) (a : P029Global.AbsoluteCohomology x d n hn q) :
    admissibleEquiv x d n hn q (restrictionH x d n hn q a) =
      admissibleRestrictionH x d n hn q (P029Ordinary.absoluteAdmissibleEquiv x d n hn q a) :=
  P029Categorical.cohomologyEquiv_natural (coefficientDualMap ℂ complexCoeff
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff)) q a

/-- The ordinary boundary square uses the literal native inclusion on both
sides of AD06, and the actual SC01 tangential trace. -/
theorem ordinaryH_trace (q : ℕ) (a : HF x d n hn q) :
    ordinaryH x d n hn raw q (traceCohomology x d n hn q a) =
      ordinaryRestrictionH x d n hn q (P029Ordinary.absoluteH x d n hn raw q a) := by
  apply (ordinaryIso x d n hn raw q).toLinearEquiv.injective
  change (ordinaryIso x d n hn raw q).hom.hom
      ((ordinaryIso x d n hn raw q).inv.hom
        (admissibleEquiv x d n hn q (integrationH x d n hn q (traceCohomology x d n hn q a)))) = _
  have hl : ∀ b, (ordinaryIso x d n hn raw q).hom.hom
      ((ordinaryIso x d n hn raw q).inv.hom b)=b := by
    intro b
    exact ConcreteCategory.congr_hom (ordinaryIso x d n hn raw q).inv_hom_id b
  rw [hl,integrationH_trace,admissibleEquiv_restriction]
  have hs := LinearMap.congr_fun (original_cohomology_inclusion_square x d n hn raw q)
    (P029Ordinary.absoluteH x d n hn raw q a)
  change (ordinaryIso x d n hn raw q).hom.hom
      (ordinaryRestrictionH x d n hn q (P029Ordinary.absoluteH x d n hn raw q a)) =
    admissibleRestrictionH x d n hn q
      ((AD06.absoluteComplexCohomologyIso x d n hn raw q).hom.hom
        (P029Ordinary.absoluteH x d n hn raw q a)) at hs
  change _ = (ordinaryIso x d n hn raw q).hom.hom
    (ordinaryRestrictionH x d n hn q (P029Ordinary.absoluteH x d n hn raw q a))
  rw [hs]
  congr 1
  change _ = (AD06.absoluteComplexCohomologyIso x d n hn raw q).hom.hom
    ((AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom _)
  symm
  exact ConcreteCategory.congr_hom (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv_hom_id _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary

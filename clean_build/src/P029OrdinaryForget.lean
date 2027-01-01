import P029OrdinaryMaps
import P029GlobalForget
import P029CategoricalNaturality

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological P029Compatibility
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

/-- Inversion of an already proved comparison square. -/
theorem inverse_square {U V U' V' : ModuleCat ℂ} (e : U ≅ V) (e' : U' ≅ V')
    (a : U ⟶ U') (b : V ⟶ V') (h : a ≫ e'.hom = e.hom ≫ b) :
    e.inv ≫ a = b ≫ e'.inv := by
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
    Category.assoc,e'.hom_inv_id,Category.comp_id]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn

abbrev ordinaryForget := coefficientDualMap ℂ complexCoeff
  ((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff)
abbrev admissibleForget := coefficientDualMap ℂ complexCoeff
  ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff)

def ordinaryForgetH (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q :=
  (HomologicalComplex.homologyMap (ordinaryForget x d n hn) q).hom

theorem admissibleEquiv_forget (q : ℕ) (a : P029Global.RelativeCohomology x d n hn q) :
    absoluteAdmissibleEquiv x d n hn q (P029Compatibility.relativeForgetH x d n hn q a) =
      (HomologicalComplex.homologyMap (admissibleForget x d n hn) q).hom
        (relativeAdmissibleEquiv x d n hn q a) :=
  P029Categorical.cohomologyEquiv_natural (admissibleForget x d n hn) q a

theorem AD06_inverse_forget (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)).homology q) :
    (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
      ((HomologicalComplex.homologyMap (admissibleForget x d n hn) q).hom a) =
    ordinaryForgetH x d n hn q
      ((AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom a) := by
  have hs : ordinaryForget x d n hn ≫ coefficientDualMap ℂ complexCoeff (AD06.absoluteMap x d n hn) =
      coefficientDualMap ℂ complexCoeff (AD06.relativeMap x d n hn) ≫ admissibleForget x d n hn := by
    change coefficientDualMap ℂ complexCoeff _ ≫ coefficientDualMap ℂ complexCoeff _ =
      coefficientDualMap ℂ complexCoeff _ ≫ coefficientDualMap ℂ complexCoeff _
    rw [←coefficientDualMap_comp,←coefficientDualMap_comp,AD06.original_quotient]
  have hh := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map f) hs
  simp only [Functor.map_comp] at hh
  have hi := inverse_square (AD06.relativeComplexCohomologyIso x d n hn raw q)
    (AD06.absoluteComplexCohomologyIso x d n hn raw q)
    (HomologicalComplex.homologyMap (ordinaryForget x d n hn) q)
    (HomologicalComplex.homologyMap (admissibleForget x d n hn) q) hh
  exact (ConcreteCategory.congr_hom hi a).symm

/-- Literal original forget commutativity on ordinary cohomology. -/
theorem relativeH_forget (q : ℕ) (a : HRel x d n hn q) :
    absoluteH x d n hn raw q (SC01.forgetRelative x d n hn q a) =
      ordinaryForgetH x d n hn q (relativeH x d n hn raw q a) := by
  change (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
    (absoluteAdmissibleEquiv x d n hn q
      (P029Global.absoluteIntegrationH x d n hn q (SC01.forgetRelative x d n hn q a))) = _
  rw [←P029Compatibility.relativeIntegrationH_forget,admissibleEquiv_forget,AD06_inverse_forget]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary

import P029ConnectingAlgebra
import P029CategoricalNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
open Function CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029PairConnecting
open SC01 SC20Actual P022Homological

abbrev Cochains (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) := C.X q ⟶ complexCoeff
abbrev differential (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :=
  coefficientPrecompose ℂ complexCoeff (C.d (q+1) q)
theorem square (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    (differential C (q+1)).comp (differential C q)=0 :=
  P029Categorical.differential_sq (coefficientDualComplex ℂ complexCoeff C) q
abbrev HC (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) := Cohomology (differential C) (square C) q

abbrev cochainMap {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (q : ℕ) :=
  coefficientPrecompose ℂ complexCoeff (f.f q)
theorem cochainMap_chain {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (q : ℕ) :
    (differential C q).comp (cochainMap f q) =
      (cochainMap f (q+1)).comp (differential D q) :=
  P029Categorical.map_chain (coefficientDualMap ℂ complexCoeff f) q
def mapH {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (q : ℕ) :
    HC D q →ₗ[ℂ] HC C q :=
  inducedCohomologyMap (differential D) (differential C) (square D) (square C)
    (cochainMap f) (cochainMap_chain f) q

variable (P : SSetPair.{0})
abbrev leftChains := P.left.chainComplex rationalCoeff
abbrev rightChains := P.right.chainComplex rationalCoeff
abbrev relativeChains := P.chainComplex rationalCoeff
abbrev relativeForget (q : ℕ) := cochainMap (P.chainComplexπ rationalCoeff) q
abbrev restriction (q : ℕ) := cochainMap (SSet.chainComplexMap P.hom rationalCoeff) q

def relativeToKernel (q : ℕ) : Cochains (relativeChains P) q →ₗ[ℂ]
    LinearMap.ker (restriction P q) :=
  (relativeForget P q).codRestrict _ (by
    intro a
    change (SSet.chainComplexMap P.hom rationalCoeff).f q ≫
      ((P.chainComplexπ rationalCoeff).f q ≫ a)=0
    rw [←Category.assoc,SSetPair.chainComplex_condition_f,zero_comp])

def relativeKernelIso (q : ℕ) : Cochains (relativeChains P) q ≃ₗ[ℂ]
    LinearMap.ker (restriction P q) :=
  LinearEquiv.ofBijective (relativeToKernel P q) ⟨by
    intro a b h
    apply (cancel_epi ((P.chainComplexπ rationalCoeff).f q)).mp
    exact congrArg Subtype.val h,by
    intro a
    refine ⟨SC22.relativeDesc P q a.val a.property,?_⟩
    exact Subtype.ext (SC22.relativeDesc_forget _ _ _ _)⟩

def chainRetraction (q : ℕ) : (rightChains P).X q ⟶ (leftChains P).X q :=
  ModuleCat.ofHom ((SSet.chainComplexMap P.hom rationalCoeff).f q).hom.leftInverse

theorem chainRetraction_left (q : ℕ) :
    (SSet.chainComplexMap P.hom rationalCoeff).f q ≫ chainRetraction P q=𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.leftInverse_comp_of_inj
  exact (ModuleCat.mono_iff_ker_eq_bot _).mp inferInstance

def sectionMap (q : ℕ) : Cochains (leftChains P) q →ₗ[ℂ] Cochains (rightChains P) q :=
  coefficientPrecompose ℂ complexCoeff (chainRetraction P q)

theorem section_right (q : ℕ) : (restriction P q).comp (sectionMap P q)=LinearMap.id := by
  apply LinearMap.ext
  intro a
  change _ ≫ (chainRetraction P q ≫ a)=a
  rw [←Category.assoc,chainRetraction_left]
  rfl

/-- Genuine coefficient-dual short exact sequence of the supplied original
simplicial pair. It uses its own native cokernel, not an alternate relative chain model. -/
def data : P029Connecting.ExactData (Cochains (relativeChains P))
    (Cochains (rightChains P)) (Cochains (leftChains P)) where
  dR := differential (relativeChains P)
  dA := differential (rightChains P)
  dB := differential (leftChains P)
  squareR := square (relativeChains P)
  squareA := square (rightChains P)
  squareB := square (leftChains P)
  projection := restriction P
  projection_chain := cochainMap_chain (SSet.chainComplexMap P.hom rationalCoeff)
  kernelIso := relativeKernelIso P
  kernel_chain q a := LinearMap.congr_fun (cochainMap_chain (P.chainComplexπ rationalCoeff) q) a
  sectionMap := sectionMap P
  section_right := section_right P

def connecting (q : ℕ) : HC (leftChains P) q →ₗ[ℂ] HC (relativeChains P) (q+1) :=
  P029Connecting.cohomology (data P) q

theorem connecting_mk_of_lift (q : ℕ) (b : Cycles (differential (leftChains P)) q)
    (a : Cochains (rightChains P) q) (ha : restriction P q a=b.val)
    (r : Cycles (differential (relativeChains P)) (q+1))
    (hr : relativeForget P (q+1) r.val=differential (rightChains P) q a) :
    connecting P q ((Boundaries (differential (leftChains P)) (square (leftChains P)) q).mkQ b)=
      (Boundaries (differential (relativeChains P)) (square (relativeChains P)) (q+1)).mkQ r :=
  P029Connecting.cohomology_mk_of_lift (data P) q b a ha r hr

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029PairConnecting

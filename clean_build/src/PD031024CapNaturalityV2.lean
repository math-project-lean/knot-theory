import PD031024PairNaturalityV4
import PD031024CapBoundaryV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable {Y Z : TopCat.{0}} {A B : Set Y} {A' B' : Set Z}
variable (f : Y ⟶ Z) (hA : MapsTo f A A') (hB : MapsTo f B B')

def subsetChainsMap := SSetPair.chainComplexMap (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hA)) coeff

theorem subsetπ_natural (k : ℕ) :
    (qPush f).f k ≫ pairπ (subsetPair Z A') k =
      pairπ (subsetPair Y A) k ≫ (subsetChainsMap f hA).f k := by
  have h := SSetPair.chainComplexπ_naturality coeff (TopPair.toSSetPair.map (TopPair.ofSubsetMap f hA))
  exact congrArg (fun m => m.f k) h

variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
include S

theorem outputCap_natural (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).X p ⟶ coeff) :
    (qPush f).f (p+q) ≫ outputCap Z A' B' D C p q a =
      outputCap Y A B D C p q ((subsetChainsMap f hA).f p ≫ a) ≫ (subsetChainsMap f hB).f q := by
  have h := S.natural f p q (pairπ (subsetPair Z A') p ≫ a)
  have hp := subsetπ_natural f hA p
  have hq := subsetπ_natural f hB q
  have he : (qPush f).f p ≫ (pairπ (subsetPair Z A') p ≫ a) =
      pairπ (subsetPair Y A) p ≫ ((subsetChainsMap f hA).f p ≫ a) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ a) hp).trans (Category.assoc _ _ _))
  rw [he] at h
  change (qPush f).f (p+q) ≫ (C.cap Z p q (pairπ (subsetPair Z A') p ≫ a) ≫ pairπ (subsetPair Z B') q) = _
  rw [← Category.assoc,h,Category.assoc,hq]
  simp only [outputCap,Category.assoc]

theorem unionCap_natural (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).X p ⟶ coeff) :
    (SSetPair.chainComplexMap (unionSmallMap f hA hB) coeff).f (p+q) ≫ unionCap Z A' B' D C S p q a =
      unionCap Y A B D C S p q ((subsetChainsMap f hA).f p ≫ a) ≫ (subsetChainsMap f hB).f q := by
  apply (cancel_epi (degreeπ (unionSmallPair Y A B) (p+q))).mp
  have h := congrArg (fun m => m.f (p+q))
    (SSetPair.chainComplexπ_naturality coeff (unionSmallMap f hA hB))
  change (qPush f).f (p+q) ≫ degreeπ (unionSmallPair Z A' B') (p+q) =
    degreeπ (unionSmallPair Y A B) (p+q) ≫ (SSetPair.chainComplexMap (unionSmallMap f hA hB) coeff).f (p+q) at h
  rw [← Category.assoc,← h,Category.assoc,unionCap_readback,outputCap_natural f hA hB D C S,
    ← Category.assoc,unionCap_readback]
#print axioms unionCap_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

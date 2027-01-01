import PD021012CochainBoundaryV2
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012
open DG01 DG01.RationalCap

def chainCast (X : TopCat.{0}) {a b : ℕ} (h : a=b) : (awQChains X).X a ⟶ (awQChains X).X b :=
 eqToHom (congrArg (awQChains X).X h)
def simplexCast (X : TopCat.{0}) {a b : ℕ} (h : a=b) (s : simplex X a) : simplex X b := h ▸ s

theorem generator_cast (X : TopCat.{0}) {a b : ℕ} (h : a=b) (s : simplex X a) :
 (TopCat.toSSet.obj X).ιChainComplex s ≫ chainCast X h =
 (TopCat.toSSet.obj X).ιChainComplex (simplexCast X h s) := by
 subst b
 simp [chainCast,simplexCast]

theorem select_cast (X : TopCat.{0}) {a b k : ℕ} (h : a=b) (s : simplex X a)
 (f : ⦋k⦌ ⟶ ⦋b⦌) :
 awSelect X f (simplexCast X h s) =
 awSelect X (f ≫ eqToHom (congrArg (fun t => ⦋t⦌) h.symm)) s := by
 subst b
 simp [simplexCast]

theorem ordinal_cast_value {a b : ℕ} (h : a=b) (j : Fin (a+1)) :
 ((eqToHom (congrArg (fun t => ⦋t⦌) h)).toOrderHom j).val = j.val := by
 subst b
 rfl

theorem cast_front (p q : ℕ) (h : (p+1)+q=p+q+1) :
 awFront (p+1) q ≫ eqToHom (congrArg (fun t => ⦋t⦌) h) = raisedFront p q := by
 apply SimplexCategory.Hom.ext
 ext j
 change ((eqToHom (congrArg (fun t => ⦋t⦌) h)).toOrderHom ((awFront (p+1) q).toOrderHom j)).val = j.val
 rw [ordinal_cast_value h]
 rfl

theorem cast_back (p q : ℕ) (h : (p+1)+q=p+q+1) :
 awBack (p+1) q ≫ eqToHom (congrArg (fun t => ⦋t⦌) h) = raisedBack p q := by
 apply SimplexCategory.Hom.ext
 ext j
 change ((eqToHom (congrArg (fun t => ⦋t⦌) h)).toOrderHom ((awBack (p+1) q).toOrderHom j)).val = p+1+j.val
 rw [ordinal_cast_value h]
 rfl

/-- Arithmetic rebracketing only: the same original cap on the cochain differential. -/
theorem raised_original_cap (X : TopCat.{0}) (p q : ℕ)
 (B : (awQChains X).X (p+1) ⟶ coeff) (s : simplex X (p+q+1)) :
 (TopCat.toSSet.obj X).ιChainComplex s ≫ chainCast X (by omega : p+q+1=(p+1)+q) ≫
 rationalAWChains X (p+1) q B =
 (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedFront p q) s) ≫ B ≫
 (TopCat.toSSet.obj X).ιChainComplex (awSelect X (raisedBack p q) s) := by
 rw [←Category.assoc,generator_cast,rationalAWChains_onSimplex]
 change (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awFront (p+1) q) (simplexCast X _ s)) ≫ B ≫
   (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awBack (p+1) q) (simplexCast X _ s)) = _
 rw [select_cast,select_cast,cast_front p q (by omega),cast_back p q (by omega)]
#print axioms raised_original_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1012

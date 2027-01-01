import P022ActualChainComparison
import P022HomologicalClasses
import Mathlib.LinearAlgebra.Pi

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological

variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
variable (A : Type) [CommRing A] (E : ModuleCat ℚ)
variable [Module A E] [SMulCommClass ℚ A E]

/-- Cochains of one literal ordered intersection row. -/
abbrev RowCochains (p q : ℕ) :=
  (l : actualOrderedLabels (ι:=ι) (p+1)) →
    (chains (actualIntersectionSpecies K U l)).X q ⟶ E

/-- Evaluation and assembly through the actual categorical coproduct, with
the original ordered labels and original chain objects retained. -/
def rowCochainEquiv (p q : ℕ) :
    (actualOrderedRow K U (p+1) q ⟶ E) ≃ₗ[A] RowCochains K U E p q where
  toFun f l := Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (p+1) =>
    (chains (actualIntersectionSpecies K U e)).X q) l ≫ f
  invFun f := Sigma.desc f
  left_inv f := by
    apply Sigma.hom_ext
    intro l
    simp only [Sigma.ι_comp_desc]
  right_inv f := by
    funext l
    exact Sigma.ι_comp_desc f l
  map_add' f g := by
    funext l
    apply ModuleCat.hom_ext
    ext z
    rfl
  map_smul' r f := by
    funext l
    apply ModuleCat.hom_ext
    ext z
    rfl

@[simp] theorem rowCochainEquiv_apply (p q : ℕ)
    (f : actualOrderedRow K U (p+1) q ⟶ E)
    (l : actualOrderedLabels (ι:=ι) (p+1)) :
    rowCochainEquiv K U A E p q f l =
      Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (p+1) =>
        (chains (actualIntersectionSpecies K U e)).X q) l ≫ f := rfl

@[simp] theorem rowCochainEquiv_symm (p q : ℕ) (f : RowCochains K U E p q) :
    (rowCochainEquiv K U A E p q).symm f = Sigma.desc f := rfl

/-- Horizontal precomposition is the original alternating face sum. -/
theorem row_horizontal (p q : ℕ) (f : actualOrderedRow K U (p+1) q ⟶ E)
    (l : actualOrderedLabels (ι:=ι) (p+2)) :
    rowCochainEquiv K U A E (p+1) q (actualHorizontalBoundary K U (p+1) q ≫ f) l =
      ∑ j : Fin (p+2), ((-1 : ℤ)^j.val) •
        ((SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q ≫
          rowCochainEquiv K U A E p q f (actualDeleteLabel l j)) := by
  change Sigma.ι _ l ≫ (actualHorizontalBoundary K U (p+1) q ≫ f) = _
  rw [← Category.assoc, actualHorizontalBoundary, Sigma.ι_comp_desc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  rfl

/-- Vertical precomposition is the actual local chain differential. -/
theorem row_vertical (p q r : ℕ) (f : actualOrderedRow K U (p+1) r ⟶ E)
    (l : actualOrderedLabels (ι:=ι) (p+1)) :
    rowCochainEquiv K U A E p q (actualVertical K U (p+1) q r ≫ f) l =
      (chains (actualIntersectionSpecies K U l)).d q r ≫
        rowCochainEquiv K U A E p r f l := by
  change Sigma.ι _ l ≫ (actualVertical K U (p+1) q r ≫ f) = _
  rw [← Category.assoc, actualVertical, Sigma.ι_comp_desc, Category.assoc]
  rfl

/-- The nonnegative finite diagonal of local cochains, on the same AD05 rows. -/
abbrev TotalRowCochains (N : ℕ) :=
  (a : actualDiagonal N) → RowCochains K U E a.val.1 a.val.2

def diagonalι (N : ℕ) (a : actualDiagonal N) :
    actualOrderedRow K U (a.val.1+1) a.val.2 ⟶ (actualTotalChain K U).X N :=
  ModuleCat.ofHom (LinearMap.single ℚ
    (fun b : actualDiagonal N => actualOrderedRow K U (b.val.1+1) b.val.2) a)

/-- Exact duality of the finite product diagonal and the ordered coproduct
rows. This changes coordinates only; it retains every original chain. -/
def totalRowCochainEquiv (N : ℕ) :
    ((actualTotalChain K U).X N ⟶ E) ≃ₗ[A] TotalRowCochains K U E N :=
  (ModuleCat.homLinearEquiv (S:=A)).trans
    (((LinearMap.lsum ℚ
      (fun a : actualDiagonal N => actualOrderedRow K U (a.val.1+1) a.val.2) A).symm).trans
      ((LinearEquiv.piCongrRight (fun _ => (ModuleCat.homLinearEquiv (S:=A)).symm)).trans
        (LinearEquiv.piCongrRight (fun a => rowCochainEquiv K U A E a.val.1 a.val.2))))

@[simp] theorem totalRowCochainEquiv_apply (N : ℕ)
    (f : (actualTotalChain K U).X N ⟶ E) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=ι) (a.val.1+1)) :
    totalRowCochainEquiv K U A E N f a l =
      Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (a.val.1+1) =>
        (chains (actualIntersectionSpecies K U e)).X a.val.2) l ≫
        diagonalι K U N a ≫ f := rfl

theorem totalRowCochainEquiv_symm_apply (N : ℕ)
    (f : TotalRowCochains K U E N) (c : actualTotal K U N) :
    ((totalRowCochainEquiv K U A E N).symm f).hom c =
      ∑ a : actualDiagonal N, (Sigma.desc (f a)).hom (c a) := by
  change (LinearMap.lsum ℚ
    (fun a : actualDiagonal N => actualOrderedRow K U (a.val.1+1) a.val.2) A
    (fun a => (Sigma.desc (f a)).hom)) c = _
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem totalRowCochainEquiv_symm_single (N : ℕ)
    (f : TotalRowCochains K U E N) (a : actualDiagonal N)
    (c : actualOrderedRow K U (a.val.1+1) a.val.2) :
    ((totalRowCochainEquiv K U A E N).symm f).hom (Pi.single a c) =
      (Sigma.desc (f a)).hom c := by
  exact LinearMap.lsum_piSingle ℚ
    (fun b : actualDiagonal N => actualOrderedRow K U (b.val.1+1) b.val.2) A
    (fun b => (Sigma.desc (f b)).hom) a c

/-- The actual dual differential in local diagonal coordinates is the
signed AD05 rule: horizontal plus (-1)^p vertical. -/
theorem total_coboundary_formula (N : ℕ) (f : TotalRowCochains K U E N)
    (c : actualTotal K U (N+1)) :
    ((actualTotalChain K U).d (N+1) N ≫
      (totalRowCochainEquiv K U A E N).symm f).hom c =
      (∑ a : actualDiagonal N, (Sigma.desc (f a)).hom
        ((actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom (c (actualDiagonalH a)))) +
      (∑ a : actualDiagonal N, ((-1 : ℤ)^a.val.1) • (Sigma.desc (f a)).hom
        ((actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom (c (actualDiagonalV a)))) := by
  rw [actual_total_chain_d]
  change ((totalRowCochainEquiv K U A E N).symm f).hom (actualTotalD K U N c) = _
  rw [totalRowCochainEquiv_symm_apply]
  simp only [actualTotalD, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
    map_add, map_zsmul, Finset.sum_add_distrib]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual

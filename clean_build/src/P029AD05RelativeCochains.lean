import P029AD05DualRows
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Homology.HomologicalComplexLimits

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

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (h : K ≤ L)
variable (A : Type) [CommRing A] (E : ModuleCat ℚ)
variable [Module A E] [SMulCommClass ℚ A E]

instance relativeTotalπ_epi : Epi (relativeTotalπ U h) := by
  unfold relativeTotalπ
  infer_instance

/-- Literal cochain descent through the degree of the original total
cokernel; the map is built from its existing universal property. -/
def relativeTotalCochainDesc (q : ℕ) (f : (actualTotalChain L U).X q ⟶ E)
    (hf : (totalInclusion U h).f q ≫ f = 0) :
    (P009Relative.relativeTotal U h).X q ⟶ E :=
  (PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) q)
    (totalInclusion U h)).hom ≫ cokernel.desc ((totalInclusion U h).f q) f hf

theorem relativeTotalCochainDesc_π (q : ℕ) (f : (actualTotalChain L U).X q ⟶ E)
    (hf : (totalInclusion U h).f q ≫ f = 0) :
    (relativeTotalπ U h).f q ≫ relativeTotalCochainDesc U h E q f hf = f := by
  change (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) q).map
    (cokernel.π (totalInclusion U h)) ≫ (_ ≫ _) = f
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc ((totalInclusion U h).f q) f hf

theorem relativeTotal_cochain_ext (q : ℕ)
    (f g : (P009Relative.relativeTotal U h).X q ⟶ E)
    (he : (relativeTotalπ U h).f q ≫ f = (relativeTotalπ U h).f q ≫ g) : f = g :=
  (cancel_epi ((relativeTotalπ U h).f q)).mp he

theorem totalBoundary_coboundary_vanish (q : ℕ)
    (f : (actualTotalChain L U).X q ⟶ E)
    (hf : (totalInclusion U h).f q ≫ f = 0) :
    (totalInclusion U h).f (q+1) ≫ ((actualTotalChain L U).d (q+1) q ≫ f) = 0 := by
  rw [← Category.assoc, (totalInclusion U h).comm, Category.assoc, hf, comp_zero]

/-- Descending commutes with the unchanged signed total differential. -/
theorem relativeTotalCochainDesc_d (q : ℕ) (f : (actualTotalChain L U).X q ⟶ E)
    (hf : (totalInclusion U h).f q ≫ f = 0) :
    (P009Relative.relativeTotal U h).d (q+1) q ≫ relativeTotalCochainDesc U h E q f hf =
      relativeTotalCochainDesc U h E (q+1) ((actualTotalChain L U).d (q+1) q ≫ f)
        (totalBoundary_coboundary_vanish U h E q f hf) := by
  apply relativeTotal_cochain_ext U h E (q+1)
  rw [← Category.assoc, (relativeTotalπ U h).comm, Category.assoc,
    relativeTotalCochainDesc_π, relativeTotalCochainDesc_π]

theorem relativeTotalCochainDesc_closed (q : ℕ) (f : (actualTotalChain L U).X q ⟶ E)
    (hf : (totalInclusion U h).f q ≫ f = 0)
    (hc : (actualTotalChain L U).d (q+1) q ≫ f = 0) :
    (P009Relative.relativeTotal U h).d (q+1) q ≫ relativeTotalCochainDesc U h E q f hf = 0 := by
  apply (cancel_epi ((relativeTotalπ U h).f (q+1))).mp
  rw [← Category.assoc, (relativeTotalπ U h).comm, Category.assoc,
    relativeTotalCochainDesc_π, hc, comp_zero]

def totalBoundaryAnnihilator (q : ℕ) : Submodule A ((actualTotalChain L U).X q ⟶ E) :=
  (coefficientPrecompose A E ((totalInclusion U h).f q)).ker

theorem relativeTotalπ_boundary_zero (q : ℕ)
    (f : (P009Relative.relativeTotal U h).X q ⟶ E) :
    (totalInclusion U h).f q ≫ ((relativeTotalπ U h).f q ≫ f) = 0 := by
  have hc := congrArg (fun z => z.f q) (cokernel.condition (totalInclusion U h))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hc
  rw [← Category.assoc]
  exact (congrArg (fun z => z ≫ f) hc).trans (zero_comp)

/-- The original quotient cochains are exactly the absolute total cochains
annihilating the original boundary total, with coefficient linearity retained. -/
def relativeTotalCochainEquiv (q : ℕ) :
    ((P009Relative.relativeTotal U h).X q ⟶ E) ≃ₗ[A]
      totalBoundaryAnnihilator U h A E q where
  toFun f := ⟨(relativeTotalπ U h).f q ≫ f, relativeTotalπ_boundary_zero U h E q f⟩
  invFun f := relativeTotalCochainDesc U h E q f.val f.property
  left_inv f := by
    apply relativeTotal_cochain_ext U h E q
    exact relativeTotalCochainDesc_π U h E q _ _
  right_inv f := by
    apply Subtype.ext
    exact relativeTotalCochainDesc_π U h E q _ _
  map_add' f g := by
    apply Subtype.ext
    apply ModuleCat.hom_ext
    ext z
    rfl
  map_smul' r f := by
    apply Subtype.ext
    apply ModuleCat.hom_ext
    ext z
    rfl

theorem diagonalι_inclusion (N : ℕ) (a : actualDiagonal N) :
    diagonalι K U N a ≫ (totalInclusion U h).f N =
      rowInclusion U h (a.val.1+1) a.val.2 ≫ diagonalι L U N a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext b
  change (rowInclusion U h (b.val.1+1) b.val.2).hom ((Pi.single a z : actualTotal K U N) b) =
    (Pi.single a ((rowInclusion U h (a.val.1+1) a.val.2).hom z) : actualTotal L U N) b
  by_cases hb : b = a
  · subst b
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hb, map_zero]

/-- Restricting total cochains to the boundary is componentwise restriction
on the same ordered simplex labels and finite diagonal. -/
theorem totalRowCochainEquiv_inclusion (N : ℕ)
    (f : (actualTotalChain L U).X N ⟶ E) (a : actualDiagonal N)
    (l : actualOrderedLabels (ι:=ι) (a.val.1+1)) :
    totalRowCochainEquiv K U A E N ((totalInclusion U h).f N ≫ f) a l =
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U h l)) rationalCoeff).f a.val.2 ≫
        totalRowCochainEquiv L U A E N f a l := by
  simp only [totalRowCochainEquiv_apply]
  rw [← Category.assoc (diagonalι K U N a), diagonalι_inclusion]
  simp only [← Category.assoc, rowInclusion, Sigma.ι_comp_desc]

theorem totalBoundary_vanish_iff_cells (N : ℕ)
    (f : (actualTotalChain L U).X N ⟶ E) :
    (totalInclusion U h).f N ≫ f = 0 ↔
      ∀ (a : actualDiagonal N) (l : actualOrderedLabels (ι:=ι) (a.val.1+1)),
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U h l)) rationalCoeff).f a.val.2 ≫
          totalRowCochainEquiv L U A E N f a l = 0 := by
  constructor
  · intro hf a l
    rw [← totalRowCochainEquiv_inclusion U h A E N f a l, hf, map_zero]
    rfl
  · intro hf
    apply (totalRowCochainEquiv K U A E N).injective
    rw [map_zero]
    funext a l
    exact (totalRowCochainEquiv_inclusion U h A E N f a l).trans (hf a l)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual

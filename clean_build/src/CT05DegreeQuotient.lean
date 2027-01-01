import CT05ActualOpenRelativeSmall
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace CT05DegreeQuotient

variable {C : Type*} [Category C] [Preadditive C]
variable {A B Q : ChainComplex C ℕ} (a : A ⟶ B) (q : B ⟶ Q)
variable (z : a ≫ q = 0)
variable (hq : ∀ i, IsColimit (CokernelCofork.ofπ (q.f i)
    (show a.f i ≫ q.f i = 0 from congrArg (fun f => f.f i) z)))
variable {f g : B ⟶ B} {f' g' : Q ⟶ Q}
variable (h : Homotopy f g) (support : ∀ i j, a.f i ≫ h.hom i j = 0)

private def degreeDesc (i j : ℕ) : Q.X i ⟶ Q.X j :=
  (hq i).desc (CokernelCofork.ofπ (h.hom i j ≫ q.f j) (by
    rw [← Category.assoc, support, zero_comp]))

@[reassoc]
theorem quotientHomotopy_component (i j : ℕ) :
    q.f i ≫ degreeDesc a q z hq h support i j = h.hom i j ≫ q.f j :=
  (hq i).fac _ WalkingParallelPair.one

def quotientHomotopy_descends (hf : q ≫ f' = f ≫ q)
    (hg : q ≫ g' = g ≫ q) : Homotopy f' g' := by
  have epi (i : ℕ) : Epi (q.f i) := ⟨fun _ _ hh => Cofork.IsColimit.hom_ext (hq i) hh⟩
  refine ⟨degreeDesc a q z hq h support, ?_, ?_⟩
  · intro i j hij
    let _ := epi i
    apply (cancel_epi (q.f i)).mp
    rw [quotientHomotopy_component, h.zero i j hij, zero_comp, comp_zero]
  · intro i
    let _ := epi i
    apply (cancel_epi (q.f i)).mp
    rw [show q.f i ≫ f'.f i = f.f i ≫ q.f i from congrArg (fun k => k.f i) hf]
    rw [Preadditive.comp_add,
      show q.f i ≫ g'.f i = g.f i ≫ q.f i from congrArg (fun k => k.f i) hg]
    cases i with
    | zero =>
      simpa only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, q.comm, q.comm_assoc,
        quotientHomotopy_component, quotientHomotopy_component_assoc,
        comp_zero, zero_comp] using congrArg (fun t => t ≫ q.f 0) (h.comm 0)
    | succ i =>
      simpa only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, q.comm, q.comm_assoc,
        quotientHomotopy_component, quotientHomotopy_component_assoc,
        comp_zero, zero_comp] using congrArg (fun t => t ≫ q.f (i+1)) (h.comm (i+1))

#print axioms quotientHomotopy_component
#print axioms quotientHomotopy_descends
end CT05DegreeQuotient

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Rational chain groups split into their actual boundaries, homology
representatives and a complement of cycles. Every complement is constructed
over the coefficient field; none is an additional geometric hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05

section LinearSplitting
variable {V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

def kernelComplement (f : V →ₗ[ℚ] W) : Submodule ℚ V :=
  Classical.choose (LinearMap.ker f).exists_isCompl

theorem kernelComplement_isCompl (f : V →ₗ[ℚ] W) :
    IsCompl (LinearMap.ker f) (kernelComplement f) :=
  Classical.choose_spec (LinearMap.ker f).exists_isCompl

def complementToRange (f : V →ₗ[ℚ] W) :
    kernelComplement f →ₗ[ℚ] LinearMap.range f :=
  f.rangeRestrict.comp (kernelComplement f).subtype

theorem complementToRange_injective (f : V →ₗ[ℚ] W) :
    Function.Injective (complementToRange f) := by
  intro a b hab
  apply Subtype.ext
  have hzero : f ((a : V) - (b : V)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hab)
  have hz : (a : V) - (b : V) ∈ LinearMap.ker f := hzero
  have hl : (a : V) - (b : V) ∈ kernelComplement f :=
    (kernelComplement f).sub_mem a.property b.property
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
    (kernelComplement_isCompl f).disjoint) _ hz hl)

theorem complementToRange_surjective (f : V →ₗ[ℚ] W) :
    Function.Surjective (complementToRange f) := by
  rintro ⟨w, v, rfl⟩
  let e := Submodule.prodEquivOfIsCompl (LinearMap.ker f)
    (kernelComplement f) (kernelComplement_isCompl f)
  let z := e.symm v
  refine ⟨z.2, ?_⟩
  apply Subtype.ext
  have hv : (z.1 : V) + (z.2 : V) = v := e.apply_symm_apply v
  change f (z.2 : V) = f v
  rw [← hv, map_add, LinearMap.mem_ker.mp z.1.property, zero_add]

def complementRangeEquiv (f : V →ₗ[ℚ] W) :
    kernelComplement f ≃ₗ[ℚ] LinearMap.range f :=
  LinearEquiv.ofBijective (complementToRange f)
    ⟨complementToRange_injective f, complementToRange_surjective f⟩

def differentialSection (f : V →ₗ[ℚ] W) : LinearMap.range f →ₗ[ℚ] V :=
  (kernelComplement f).subtype.comp (complementRangeEquiv f).symm.toLinearMap

theorem differentialSection_rightInverse (f : V →ₗ[ℚ] W)
    (b : LinearMap.range f) : f (differentialSection f b) = b := by
  exact congrArg Subtype.val ((complementRangeEquiv f).apply_symm_apply b)

def cycleRetraction (f : V →ₗ[ℚ] W) : V →ₗ[ℚ] LinearMap.ker f :=
  (LinearMap.ker f).projectionOnto (kernelComplement f) (kernelComplement_isCompl f)

theorem cycleRetraction_subtype (f : V →ₗ[ℚ] W) (z : LinearMap.ker f) :
    cycleRetraction f z = z :=
  Submodule.projectionOnto_apply_left _ z

theorem cycleRetraction_decomposition (f : V →ₗ[ℚ] W) (v : V) :
    (cycleRetraction f v : V) + differentialSection f (f.rangeRestrict v) = v := by
  let e := Submodule.prodEquivOfIsCompl (LinearMap.ker f)
    (kernelComplement f) (kernelComplement_isCompl f)
  have hc : (complementRangeEquiv f) (e.symm v).2 = f.rangeRestrict v := by
    apply Subtype.ext
    have hv : ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := e.apply_symm_apply v
    change f ((e.symm v).2 : V) = f v
    calc
      f ((e.symm v).2 : V) = f (((e.symm v).1 : V) + ((e.symm v).2 : V)) := by
        rw [map_add, LinearMap.mem_ker.mp (e.symm v).1.property, zero_add]
      _ = f v := congrArg f hv
  have hl : (complementRangeEquiv f).symm (f.rangeRestrict v) = (e.symm v).2 :=
    (LinearEquiv.symm_apply_eq _).mpr hc.symm
  change ((e.symm v).1 : V) + ((complementRangeEquiv f).symm (f.rangeRestrict v) : V) = v
  rw [hl]
  exact e.apply_symm_apply v

end LinearSplitting

section BoundaryHomologyComplement
variable {V : Type} [AddCommGroup V] [Module ℚ V]

def boundaryInCycles (B Z : Submodule ℚ V) : Submodule ℚ Z :=
  B.comap Z.subtype

def homologyRepresentatives (B Z : Submodule ℚ V) : Submodule ℚ Z :=
  Classical.choose (boundaryInCycles B Z).exists_isCompl

theorem homologyRepresentatives_isCompl (B Z : Submodule ℚ V) :
    IsCompl (boundaryInCycles B Z) (homologyRepresentatives B Z) :=
  Classical.choose_spec (boundaryInCycles B Z).exists_isCompl

def homologyRepresentativeEquiv (B Z : Submodule ℚ V) :
    (Z ⧸ boundaryInCycles B Z) ≃ₗ[ℚ] homologyRepresentatives B Z :=
  Submodule.quotientEquivOfIsCompl _ _ (homologyRepresentatives_isCompl B Z)

def cyclesBHLEquiv (B Z : Submodule ℚ V) :
    (boundaryInCycles B Z × homologyRepresentatives B Z) ≃ₗ[ℚ] Z :=
  Submodule.prodEquivOfIsCompl _ _ (homologyRepresentatives_isCompl B Z)

def boundaryProjection (B Z : Submodule ℚ V) : Z →ₗ[ℚ] boundaryInCycles B Z :=
  (boundaryInCycles B Z).projectionOnto _ (homologyRepresentatives_isCompl B Z)

def homologyProjection (B Z : Submodule ℚ V) : Z →ₗ[ℚ] homologyRepresentatives B Z :=
  (homologyRepresentatives B Z).projectionOnto _ (homologyRepresentatives_isCompl B Z).symm

theorem boundary_homology_sum (B Z : Submodule ℚ V) (z : Z) :
    (boundaryProjection B Z z : Z) + (homologyProjection B Z z : Z) = z :=
  Submodule.projection_add_projection_eq_self (homologyRepresentatives_isCompl B Z) z

theorem boundaryProjection_boundary (B Z : Submodule ℚ V) (z : boundaryInCycles B Z) :
    boundaryProjection B Z z = z := Submodule.projectionOnto_apply_left _ z

theorem homologyProjection_boundary (B Z : Submodule ℚ V) (z : boundaryInCycles B Z) :
    homologyProjection B Z z = 0 := Submodule.projectionOnto_apply_right _ z

end BoundaryHomologyComplement

abbrev RationalChains := ChainComplex (ModuleCat.{0} ℚ) ℕ

def previousDifferential (C : RationalChains) (n : ℕ) : C.X n →ₗ[ℚ] C.X (n-1) :=
  (C.d n (n-1)).hom

def chainCycles (C : RationalChains) (n : ℕ) : Submodule ℚ (C.X n) :=
  LinearMap.ker (previousDifferential C n)

def chainBoundaries (C : RationalChains) (n : ℕ) : Submodule ℚ (C.X n) :=
  LinearMap.range (C.d (n+1) n).hom

theorem chainBoundaries_le_cycles (C : RationalChains) (n : ℕ) :
    chainBoundaries C n ≤ chainCycles C n := by
  rintro z ⟨v, rfl⟩
  exact congrArg (fun f : C.X (n+1) ⟶ C.X (n-1) => f v) (C.d_comp_d (n+1) n (n-1))

/-- The actual degreewise B⊕H⊕L decomposition of the original rational
chain group; H is explicitly identified with its cycles/boundaries quotient. -/
def chainBHLEquiv (C : RationalChains) (n : ℕ) :
    ((boundaryInCycles (chainBoundaries C n) (chainCycles C n) ×
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) ×
      kernelComplement (previousDifferential C n)) ≃ₗ[ℚ] C.X n :=
  (LinearEquiv.prodCongr (cyclesBHLEquiv (chainBoundaries C n) (chainCycles C n))
    (LinearEquiv.refl ℚ _)).trans
    (Submodule.prodEquivOfIsCompl _ _ (kernelComplement_isCompl (previousDifferential C n)))

theorem chainBHLEquiv_formula (C : RationalChains) (n : ℕ)
    (z : (boundaryInCycles (chainBoundaries C n) (chainCycles C n) ×
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) ×
      kernelComplement (previousDifferential C n)) :
    chainBHLEquiv C n z = (z.1.1 : C.X n) + (z.1.2 : C.X n) + (z.2 : C.X n) := rfl

#print axioms chainBHLEquiv
#print axioms differentialSection_rightInverse

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05

import P032TE05Splitting
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05

def boundaryCycleToBoundary (C : RationalChains) (n : ℕ) :
    boundaryInCycles (chainBoundaries C n) (chainCycles C n) →ₗ[ℚ] chainBoundaries C n where
  toFun b := ⟨b.val.val, b.property⟩
  map_add' a b := rfl
  map_smul' a b := rfl

def chainBoundaryPart (C : RationalChains) (n : ℕ) : C.X n →ₗ[ℚ] chainBoundaries C n :=
  (boundaryCycleToBoundary C n).comp
    ((boundaryProjection (chainBoundaries C n) (chainCycles C n)).comp
      (cycleRetraction (previousDifferential C n)))

def chainHomologyPart (C : RationalChains) (n : ℕ) : C.X n →ₗ[ℚ] C.X n :=
  (chainCycles C n).subtype.comp
    ((homologyRepresentatives (chainBoundaries C n) (chainCycles C n)).subtype.comp
      ((homologyProjection (chainBoundaries C n) (chainCycles C n)).comp
        (cycleRetraction (previousDifferential C n))))

theorem chainBoundaryPart_boundary (C : RationalChains) (n : ℕ)
    (b : chainBoundaries C n) : chainBoundaryPart C n b = b := by
  let bz : chainCycles C n := ⟨b.val, chainBoundaries_le_cycles C n b.property⟩
  let bc : boundaryInCycles (chainBoundaries C n) (chainCycles C n) := ⟨bz, b.property⟩
  have hq : cycleRetraction (previousDifferential C n) b.val = bz :=
    cycleRetraction_subtype (previousDifferential C n) bz
  change boundaryCycleToBoundary C n
    (boundaryProjection (chainBoundaries C n) (chainCycles C n)
      (cycleRetraction (previousDifferential C n) b.val)) = b
  rw [hq]
  change boundaryCycleToBoundary C n
    (boundaryProjection (chainBoundaries C n) (chainCycles C n) bc.val) = b
  rw [boundaryProjection_boundary]
  rfl

theorem chainHomologyPart_boundary (C : RationalChains) (n : ℕ)
    (b : chainBoundaries C n) : chainHomologyPart C n b = 0 := by
  let bz : chainCycles C n := ⟨b.val, chainBoundaries_le_cycles C n b.property⟩
  let bc : boundaryInCycles (chainBoundaries C n) (chainCycles C n) := ⟨bz, b.property⟩
  have hq : cycleRetraction (previousDifferential C n) b.val = bz :=
    cycleRetraction_subtype (previousDifferential C n) bz
  change (((homologyProjection (chainBoundaries C n) (chainCycles C n)
    (cycleRetraction (previousDifferential C n) b.val) :
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) : chainCycles C n) : C.X n) = 0
  rw [hq]
  change (((homologyProjection (chainBoundaries C n) (chainCycles C n) bc.val :
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) : chainCycles C n) : C.X n) = 0
  rw [homologyProjection_boundary]
  rfl

theorem chainBH_sum (C : RationalChains) (n : ℕ) (z : C.X n) :
    (chainBoundaryPart C n z : C.X n) + chainHomologyPart C n z =
      (cycleRetraction (previousDifferential C n) z : C.X n) :=
  congrArg Subtype.val (boundary_homology_sum (chainBoundaries C n) (chainCycles C n)
    (cycleRetraction (previousDifferential C n) z))

theorem chainHomologyPart_mem_cycles (C : RationalChains) (n : ℕ) (z : C.X n) :
    chainHomologyPart C n z ∈ chainCycles C n :=
  (homologyProjection (chainBoundaries C n) (chainCycles C n)
    (cycleRetraction (previousDifferential C n) z)).val.property

theorem chainHomologyPart_d (C : RationalChains) (n : ℕ) (z : C.X (n+1)) :
    chainHomologyPart C n (C.d (n+1) n z) = 0 :=
  chainHomologyPart_boundary C n ⟨C.d (n+1) n z, ⟨z,rfl⟩⟩

theorem d_chainHomologyPart (C : RationalChains) (n : ℕ) (z : C.X (n+1)) :
    C.d (n+1) n (chainHomologyPart C (n+1) z) = 0 := by
  have h := chainHomologyPart_mem_cycles C (n+1) z
  change C.d (n+1) n (chainHomologyPart C (n+1) z) = 0 at h
  exact h

theorem chainHomologyPart_representative (C : RationalChains) (n : ℕ)
    (z : homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) :
    chainHomologyPart C n (z : C.X n) = z := by
  have hq := cycleRetraction_subtype (previousDifferential C n) z.val
  change (((homologyProjection (chainBoundaries C n) (chainCycles C n)
    (cycleRetraction (previousDifferential C n) z.val.val) :
      homologyRepresentatives (chainBoundaries C n) (chainCycles C n)) : chainCycles C n) : C.X n) = z.val.val
  rw [hq]
  unfold homologyProjection
  rw [Submodule.projectionOnto_apply_left]

theorem chainHomologyPart_idempotent (C : RationalChains) (n : ℕ) (z : C.X n) :
    chainHomologyPart C n (chainHomologyPart C n z) = chainHomologyPart C n z :=
  chainHomologyPart_representative C n
    (homologyProjection (chainBoundaries C n) (chainCycles C n)
      (cycleRetraction (previousDifferential C n) z))

def homologyP (C : RationalChains) : C ⟶ C :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (chainHomologyPart C n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change C.d (n+1) n (chainHomologyPart C (n+1) z) =
      chainHomologyPart C n (C.d (n+1) n z)
    rw [d_chainHomologyPart, chainHomologyPart_d])

theorem homologyP_idempotent (C : RationalChains) : homologyP C ≫ homologyP C = homologyP C := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact chainHomologyPart_idempotent C n

def chainHAdj (C : RationalChains) (n : ℕ) : C.X n →ₗ[ℚ] C.X (n+1) :=
  (differentialSection (C.d (n+1) n).hom).comp (chainBoundaryPart C n)

theorem chainHAdj_up (C : RationalChains) (n : ℕ) (z : C.X n) :
    C.d (n+1) n (chainHAdj C n z) = (chainBoundaryPart C n z : C.X n) :=
  differentialSection_rightInverse (C.d (n+1) n).hom (chainBoundaryPart C n z)

theorem chainHAdj_down (C : RationalChains) (n : ℕ) (z : C.X (n+1)) :
    chainHAdj C n (C.d (n+1) n z) =
      differentialSection (C.d (n+1) n).hom ((C.d (n+1) n).hom.rangeRestrict z) := by
  exact congrArg (differentialSection (C.d (n+1) n).hom)
    (chainBoundaryPart_boundary C n ⟨C.d (n+1) n z, ⟨z,rfl⟩⟩)

theorem chainContraction_succ (C : RationalChains) (n : ℕ) (z : C.X (n+1)) :
    chainHAdj C n (C.d (n+1) n z) + C.d (n+2) (n+1) (chainHAdj C (n+1) z) =
      z - chainHomologyPart C (n+1) z := by
  rw [chainHAdj_up, chainHAdj_down]
  have hd : (cycleRetraction (previousDifferential C (n+1)) z : C.X (n+1)) +
      differentialSection (C.d (n+1) n).hom ((C.d (n+1) n).hom.rangeRestrict z) = z :=
    cycleRetraction_decomposition (previousDifferential C (n+1)) z
  have hb := chainBH_sum C (n+1) z
  rw [← hb] at hd
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (chainBoundaryPart C (n+1) z : C.X (n+1)) + chainHomologyPart C (n+1) z +
        differentialSection (C.d (n+1) n).hom ((C.d (n+1) n).hom.rangeRestrict z) := by abel
    _ = z := hd

theorem chainCycles_zero (C : RationalChains) (z : C.X 0) : z ∈ chainCycles C 0 := by
  change C.d 0 0 z = 0
  rw [C.shape 0 0 (by decide)]
  rfl

theorem chainContraction_zero (C : RationalChains) (z : C.X 0) :
    C.d 1 0 (chainHAdj C 0 z) = z - chainHomologyPart C 0 z := by
  rw [chainHAdj_up]
  have hb := chainBH_sum C 0 z
  have hq := cycleRetraction_subtype (previousDifferential C 0) ⟨z, chainCycles_zero C z⟩
  rw [hq] at hb
  exact eq_sub_iff_add_eq.mpr hb

def chainH (C : RationalChains) (i j : ℕ) : C.X i ⟶ C.X j :=
  if h : i+1=j then ModuleCat.ofHom (chainHAdj C i) ≫ eqToHom (congrArg C.X h) else 0

@[simp] theorem chainH_succ (C : RationalChains) (i : ℕ) :
    chainH C i (i+1) = ModuleCat.ofHom (chainHAdj C i) := by simp [chainH]

/-- The constructed B⊕H⊕L splitting gives the actual chain contraction,
in every degree, with the genuine zero-degree edge equation. -/
def chainContraction (C : RationalChains) : Homotopy (𝟙 C) (homologyP C) where
  hom := chainH C
  zero i j h := by simp [chainH, show i+1≠j from h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, chainH_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (eq_sub_iff_add_eq.mp (chainContraction_zero C z)).symm
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, chainH_succ, chainH_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact (eq_sub_iff_add_eq.mp (chainContraction_succ C i z)).symm

#print axioms homologyP
#print axioms chainContraction

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05

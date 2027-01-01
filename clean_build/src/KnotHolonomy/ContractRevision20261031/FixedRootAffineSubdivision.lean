import KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision
import Mathlib.RepresentationTheory.Basic

/-!
The linear and translation parts of the already defined finite endpoint
transport. The linear part uses only the ORIGINAL phase word, and does
not depend on the potential F. The final two algebra consumers extract a
representation and its affine cocycle from a genuine loop action. These
consumers introduce no physical inputs in the actual caller. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Function
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedRootAffineSubdivision
open FixedRootAffineOverlap FixedRootEndpointTransport FixedRootEndpointGrid FixedRootPathSubdivision

abbrev RootCoordinates := Fin 3 → ℝ

def rootPhaseLinear (delta : ℝ) : RootCoordinates →ₗ[ℝ] RootCoordinates where
  toFun := rootPhaseRotate delta
  map_add' v w := by
    funext c
    fin_cases c <;> simp [rootPhaseRotate] <;> ring
  map_smul' r v := by
    funext c
    fin_cases c <;> simp [rootPhaseRotate] <;> ring

universe u v
variable {X : Type u} {J : Type v}

/-- The original scalar phase word, independent of eta and its potentials. -/
def rootSubdivisionLinear (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) : ℕ → (RootCoordinates →ₗ[ℝ] RootCoordinates)
  | 0 => LinearMap.id
  | n+1 => (rootPhaseLinear (psi (chart n) (gamma (t n))-
      psi (chart n) (gamma (t (n+1))))).comp (rootSubdivisionLinear gamma t chart psi n)

/-- The translation may depend on F; the linear part is the same phase
word for every F. -/
theorem rootSubdivisionTransport_affine (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ) (N : ℕ) (v : RootCoordinates) :
    rootSubdivisionTransport gamma t chart psi F N v =
      rootSubdivisionLinear gamma t chart psi N v +
        rootSubdivisionTransport gamma t chart psi F N 0 := by
  induction N with
  | zero => simp only [rootSubdivisionTransport,rootGridRow,rootSubdivisionLinear,
      LinearMap.id_apply,id_eq,add_zero]
  | succ n ih =>
    let delta := psi (chart n) (gamma (t n))-psi (chart n) (gamma (t (n+1)))
    let c := rootPhaseRotate (-psi (chart n) (gamma (t (n+1))))
      (fun a => F (chart n) a (gamma (t (n+1)))-F (chart n) a (gamma (t n)))
    change rootPhaseLinear delta (rootSubdivisionTransport gamma t chart psi F n v)+c =
      rootPhaseLinear delta (rootSubdivisionLinear gamma t chart psi n v)+
        (rootPhaseLinear delta (rootSubdivisionTransport gamma t chart psi F n 0)+c)
    rw [ih,map_add,add_assoc]

theorem rootSubdivisionTransport_linearPart (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ) (N : ℕ) (v : RootCoordinates) :
    rootSubdivisionTransport gamma t chart psi F N v-
        rootSubdivisionTransport gamma t chart psi F N 0 =
      rootSubdivisionLinear gamma t chart psi N v := by
  rw [rootSubdivisionTransport_affine,add_sub_cancel_right]

universe w
variable {G : Type w} [Monoid G]

/-- Only the algebra needed to extract the original phase representation
from the internally constructed affine loop action. -/
def linearRepresentationOfAffineAction
    (A : G →* Function.End RootCoordinates)
    (L : G → (RootCoordinates →ₗ[ℝ] RootCoordinates))
    (hAffine : ∀ g v, A g v = L g v+A g 0) :
    Representation ℝ G RootCoordinates where
  toFun := L
  map_one' := by
    apply LinearMap.ext
    intro v
    have h := hAffine 1 v
    have hA : A 1 = id := A.map_one
    rw [hA] at h
    simpa only [id_eq,add_zero,Module.End.one_apply] using h.symm
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    have hmul (w : RootCoordinates) : A (g*h) w = A g (A h w) :=
      congrArg (fun f : Function.End RootCoordinates => f w) (A.map_mul g h)
    have he : L (g*h) v+A (g*h) 0 = L g (L h v)+A (g*h) 0 := by
      calc
        L (g*h) v+A (g*h) 0 = A (g*h) v := (hAffine (g*h) v).symm
        _ = A g (A h v) := hmul v
        _ = L g (L h v+A h 0)+A g 0 := by rw [hAffine g,hAffine h]
        _ = L g (L h v)+(L g (A h 0)+A g 0) := by rw [map_add,add_assoc]
        _ = L g (L h v)+A g (A h 0) :=
          congrArg (fun w : RootCoordinates => L g (L h v)+w)
            (hAffine g (A h 0)).symm
        _ = L g (L h v)+A (g*h) 0 := by rw [hmul 0]
    exact add_right_cancel he

/-- The exact cocycle order is the original left-action convention. -/
theorem affineAction_translation_cocycle
    (A : G →* Function.End RootCoordinates)
    (L : G → (RootCoordinates →ₗ[ℝ] RootCoordinates))
    (hAffine : ∀ g v, A g v = L g v+A g 0) (g h : G) :
    A (g*h) 0 = L g (A h 0)+A g 0 := by
  have hm := congrArg (fun f : Function.End RootCoordinates => f 0) (A.map_mul g h)
  exact hm.trans (hAffine g (A h 0))

#print axioms rootPhaseLinear
#print axioms rootSubdivisionTransport_affine
#print axioms rootSubdivisionTransport_linearPart
#print axioms linearRepresentationOfAffineAction
#print axioms affineAction_translation_cocycle
end KnotHolonomy.ContractRevision20261031.FixedRootAffineSubdivision
end

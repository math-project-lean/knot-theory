import KnotHolonomy.ContractRevision20261031.FixedRootAffineOverlap

/-!
One finite path edge for the actual local potentials: endpoint affine
transport composes inside one patch and agrees on a connected overlap.
The phase convention is the unchanged root rotation by 2*psi. Only values
of the SAME supplied continuous local potentials are used; no rough L2
field is evaluated on a curve.

The overlap hypotheses are exactly the conclusion fields of
`exists_actualBoundaryLocalPotential_affine_overlap`, with its ball centre
as x0. This file does not construct a global path quotient, homotopy
descent, original A-to-holonomy, or genuine-group cocycle. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function

namespace KnotHolonomy.ContractRevision20261031.FixedRootEndpointTransport
open FixedRootAffineOverlap

private theorem rootPhaseRotate_map_add (delta : ℝ) (v w : Fin 3 → ℝ) :
    rootPhaseRotate delta (v+w) = rootPhaseRotate delta v+rootPhaseRotate delta w := by
  funext c
  fin_cases c <;> simp [rootPhaseRotate] <;> ring

private theorem rootPhaseRotate_map_sub (delta : ℝ) (v w : Fin 3 → ℝ) :
    rootPhaseRotate delta (v-w) = rootPhaseRotate delta v-rootPhaseRotate delta w := by
  funext c
  fin_cases c <;> simp [rootPhaseRotate] <;> ring

universe u
variable {X : Type u}

/-- Local transport from x to y for dF=Rroot(psi)*eta. The output is in
the original root frame at y, so the final untwist is Rroot(-psi y). -/
def rootEndpointTransport (psi : X → ℝ) (F : Fin 3 → X → ℝ)
    (x y : X) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rootPhaseRotate (psi x-psi y) v +
    rootPhaseRotate (-psi y) (fun c => F c y-F c x)

theorem rootEndpointTransport_refl (psi : X → ℝ) (F : Fin 3 → X → ℝ)
    (x : X) (v : Fin 3 → ℝ) : rootEndpointTransport psi F x x v = v := by
  funext c
  fin_cases c <;> simp [rootEndpointTransport,rootPhaseRotate]

/-- Chronological composition: first x to y, then y to z. -/
theorem rootEndpointTransport_comp (psi : X → ℝ) (F : Fin 3 → X → ℝ)
    (x y z : X) (v : Fin 3 → ℝ) :
    rootEndpointTransport psi F y z (rootEndpointTransport psi F x y v) =
      rootEndpointTransport psi F x z v := by
  have ha : (psi y-psi z)+(psi x-psi y) = psi x-psi z := by ring
  have hb : (psi y-psi z)+(-psi y) = -psi z := by ring
  have hF : (fun c => F c y-F c x)+(fun c => F c z-F c y) =
      (fun c => F c z-F c x) := by
    funext c
    simp only [Pi.add_apply]
    ring
  unfold rootEndpointTransport
  rw [rootPhaseRotate_map_add,← rootPhaseRotate_add,← rootPhaseRotate_add,ha,hb]
  rw [add_assoc,← rootPhaseRotate_map_add,hF]

/-- Direct consumption of the same phase-difference and affine-potential
fields produced by the actual overlap supplier. No extra constant or
transition map is supplied as an original input. -/
theorem rootEndpointTransport_overlap
    (U : Set X) (psiP psiQ : X → ℝ) (FP FQ : Fin 3 → X → ℝ) (x0 : X)
    (hphase : ∀ z ∈ U, psiP z-psiQ z = psiP x0-psiQ x0)
    (haffine : ∀ c z, z ∈ U →
      FP c z-rootPhaseRotate (psiP x0-psiQ x0) (fun d => FQ d z) c =
        FP c x0-rootPhaseRotate (psiP x0-psiQ x0) (fun d => FQ d x0) c)
    (x y : X) (hx : x ∈ U) (hy : y ∈ U) :
    rootEndpointTransport psiP FP x y = rootEndpointTransport psiQ FQ x y := by
  have hlinear : psiP x-psiP y = psiQ x-psiQ y := by
    linarith [hphase x hx,hphase y hy]
  have hlast : (-psiP y)+(psiP x0-psiQ x0) = -psiQ y := by
    linarith [hphase y hy]
  have hF : (fun c => FP c y-FP c x) =
      rootPhaseRotate (psiP x0-psiQ x0) (fun c => FQ c y-FQ c x) := by
    rw [show (fun c => FQ c y-FQ c x) =
      (fun c => FQ c y)-(fun c => FQ c x) from rfl,rootPhaseRotate_map_sub]
    funext c
    simp only [Pi.sub_apply]
    linarith [haffine c x hx,haffine c y hy]
  funext v
  unfold rootEndpointTransport
  rw [hlinear,hF,← rootPhaseRotate_add,hlast]

#print axioms rootPhaseRotate_map_add
#print axioms rootPhaseRotate_map_sub
#print axioms rootEndpointTransport_refl
#print axioms rootEndpointTransport_comp
#print axioms rootEndpointTransport_overlap
end KnotHolonomy.ContractRevision20261031.FixedRootEndpointTransport
end

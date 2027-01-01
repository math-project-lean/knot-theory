import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import LocalPair

noncomputable section

open Set Filter Function Manifold
open scoped Topology Manifold ContDiff

set_option autoImplicit false

namespace Knot036.Chart

local notation "I₄" => 𝓘(ℝ, Plane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

private theorem germ_id_derivative (f : X → X) (p : X)
    (h : f =ᶠ[𝓝 p] id) (v : TangentSpace I₄ p) :
    mfderiv I₄ I₄ f p v = v := by
  have hderiv := h.mfderiv_eq (I := I₄) (I' := I₄)
  rw [mfderiv_id] at hderiv
  exact DFunLike.congr_fun hderiv v

private theorem coarse_deriv_left (e : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (p : X) (hp : p ∈ e.target) (v : TangentSpace I₄ p) :
    mfderiv I₄ I₄ e (e.symm p) (mfderiv I₄ I₄ e.symm p v) = v := by
  have hs : e.symm p ∈ e.source := e.toPartialEquiv.map_target hp
  have he := e.mdifferentiableAt (by simp) hs
  have hi := e.symm.mdifferentiableAt (by simp) hp
  have hloc : ((e : Plane → X) ∘ (e.symm : X → Plane)) =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_target.eventually_mem hp] with q hq
    exact e.toPartialEquiv.right_inv hq
  exact (DFunLike.congr_fun (mfderiv_comp p he hi) v).symm.trans (germ_id_derivative _ p hloc v)

private theorem coarse_deriv_right (e : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (p : X) (hp : p ∈ e.target) (v : TangentSpace I₄ (e.symm p)) :
    mfderiv I₄ I₄ e.symm p (mfderiv I₄ I₄ e (e.symm p) v) = v := by
  have hs : e.symm p ∈ e.source := e.toPartialEquiv.map_target hp
  have he := e.mdifferentiableAt (by simp) hs
  have hi := e.symm.mdifferentiableAt (by simp) hp
  have hbase : e (e.symm p) = p := e.toPartialEquiv.right_inv hp
  have hloc : ((e.symm : X → Plane) ∘ (e : Plane → X)) =ᶠ[𝓝 (e.symm p)] id := by
    filter_upwards [e.open_source.eventually_mem hs] with q hq
    exact e.toPartialEquiv.left_inv hq
  have hchain := DFunLike.congr_fun (mfderiv_comp_of_eq hi he hbase) v
  have hmove := congrArg
    (fun q : X => (show Plane from mfderiv I₄ I₄ e.symm q (mfderiv I₄ I₄ e (e.symm p) v)))
    hbase.symm
  exact hmove.trans (hchain.symm.trans (germ_id_derivative _ (e.symm p) hloc v))

theorem coarse_deriv_bijective (e : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (p : X) (hp : p ∈ e.target) :
    Function.Bijective (mfderiv I₄ I₄ e.symm p) := by
  have hl : Function.LeftInverse (mfderiv I₄ I₄ e (e.symm p)) (mfderiv I₄ I₄ e.symm p) :=
    coarse_deriv_left e p hp
  have hr : Function.RightInverse (mfderiv I₄ I₄ e (e.symm p)) (mfderiv I₄ I₄ e.symm p) :=
    coarse_deriv_right e p hp
  exact ⟨hl.injective, hr.surjective⟩

theorem coarse_deriv_transition (e g : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (p : X) (hp : p ∈ e.target) (hg : p ∈ g.target) (v : TangentSpace I₄ p) :
    fderiv ℝ (g.symm ∘ e) (e.symm p) (mfderiv I₄ I₄ e.symm p v) =
      mfderiv I₄ I₄ g.symm p v := by
  have hs : e.symm p ∈ e.source := e.toPartialEquiv.map_target hp
  have he := e.mdifferentiableAt (by simp) hs
  have hgi := g.symm.mdifferentiableAt (by simp) hg
  have hbase : e (e.symm p) = p := e.toPartialEquiv.right_inv hp
  let w := mfderiv I₄ I₄ e.symm p v
  have hstd := DFunLike.congr_fun
    (mfderiv_eq_fderiv (f := (g.symm : X → Plane) ∘ (e : Plane → X)) (x := e.symm p)) w
  have hchain := DFunLike.congr_fun (mfderiv_comp_of_eq hgi he hbase) w
  have hmove := congrArg
    (fun q : X => (show Plane from mfderiv I₄ I₄ g.symm q (mfderiv I₄ I₄ e (e.symm p) w)))
    hbase
  have hleft := congrArg (fun z : TangentSpace I₄ p => mfderiv I₄ I₄ g.symm p z)
    (coarse_deriv_left e p hp v)
  exact hstd.symm.trans (hchain.trans (hmove.trans hleft))

#print axioms coarse_deriv_bijective
#print axioms coarse_deriv_transition

end Knot036.Chart

end

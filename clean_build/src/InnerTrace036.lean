import DiracData036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open Function
open scoped ContDiff RealInnerProductSpace

namespace Knot036.Chart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def pairedOne (f : Plane → V) (s : Plane → Plane →L[ℝ] V) : ScalarForm :=
  fun z => (innerSL ℝ (f z)).comp (s z)

theorem pairedOne_read (f : Plane → V) (s : Plane → Plane →L[ℝ] V)
    (z v : Plane) : pairedOne f s z v = inner ℝ (f z) (s z v) :=
  rfl

theorem pairedOne_smooth {W : Set Plane} (f : Plane → V) (s : Plane → Plane →L[ℝ] V)
    (hf : ContDiffOn ℝ ∞ f W) (hs : ContDiffOn ℝ ∞ s W) :
    ContDiffOn ℝ ∞ (pairedOne f s) W := by
  let J : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hJ : ContDiffOn ℝ ∞ (fun z => J (f z)) W :=
    hf.continuousLinearMap_comp J
  exact hJ.clm_comp hs

theorem pairedOne_support (f : Plane → V) (s : Plane → Plane →L[ℝ] V) :
    tsupport (pairedOne f s) ⊆ tsupport s := by
  apply closure_mono
  intro z hz
  change pairedOne f s z ≠ 0 at hz
  change s z ≠ 0
  intro h
  exact hz (by simp [pairedOne, h])

theorem pairedOne_derivative (f : Plane → V) (s : Plane → Plane →L[ℝ] V) (z : Plane)
    (hf : DifferentiableAt ℝ f z) (hs : DifferentiableAt ℝ s z) (u v r : Plane) :
    fderiv ℝ (pairedOne f s) z u v - pairedOne f s z r =
      inner ℝ (fderiv ℝ f z u) (s z v) + inner ℝ (f z) (fderiv ℝ s z u v - s z r) := by
  let J : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hJ : HasFDerivAt (fun y => J (f y)) (J.comp (fderiv ℝ f z)) z :=
    J.hasFDerivAt.comp z hf.hasFDerivAt
  have hD := hJ.clm_comp hs.hasFDerivAt
  have h := congrArg (fun L : Plane →L[ℝ] Plane →L[ℝ] ℝ => L u v) hD.fderiv
  change fderiv ℝ (pairedOne f s) z u v =
    inner ℝ (f z) (fderiv ℝ s z u v) + inner ℝ (fderiv ℝ f z u) (s z v) at h
  rw [h, pairedOne_read, inner_sub_right]
  ring

#print axioms pairedOne
#print axioms pairedOne_read
#print axioms pairedOne_smooth
#print axioms pairedOne_support
#print axioms pairedOne_derivative

end Knot036.Chart
end

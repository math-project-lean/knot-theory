import LocalPair
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function Topology
open scoped ContDiff Topology BigOperators Matrix


open Manifold
open scoped Manifold
variable {E L B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H J K : Type*} [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace K]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace J Y] [ChartedSpace K Z]
  (I : ModelWithCorners ℝ E H) (A : ModelWithCorners ℝ L J) (D : ModelWithCorners ℝ B K)

def vel (f : X → Y) (x : X) : E →L[ℝ] L := mfderiv I A f x

theorem vel_same {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    vel I A f x = vel I A g x := by
  unfold vel
  rw [h.mfderiv_eq]
  rfl

theorem vel_id (x : X) : vel I I id x = ContinuousLinearMap.id ℝ E := by
  unfold vel
  rw [mfderiv_id]
  rfl

theorem vel_space (f : E → L) (x : E) : vel 𝓘(ℝ,E) 𝓘(ℝ,L) f x = fderiv ℝ f x := by
  unfold vel
  rw [mfderiv_eq_fderiv]
  rfl

theorem vel_comp {f : X → Y} {g : Y → Z} {x : X}
    (hg : MDifferentiableAt A D g (f x)) (hf : MDifferentiableAt I A f x) :
    vel I D (g ∘ f) x = (vel A D g (f x)).comp (vel I A f x) :=
  mfderiv_comp x hg hf

theorem vel_prod {f : X → Y} {g : X → Z} {x : X}
    (hf : MDifferentiableAt I A f x) (hg : MDifferentiableAt I D g x) :
    vel I (A.prod D) (fun y => (f y,g y)) x = (vel I A f x).prod (vel I D g x) :=
  mfderiv_prodMk hf hg

theorem vel_left (c : PartialDiffeomorph I A X Y ∞) {x : X} (hx : x ∈ c.source) (v : E) :
    vel A I c.symm (c x) (vel I A c x v) = v := by
  have he : ((c.symm : Y → X) ∘ (c : X → Y)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with p hp
    exact c.toPartialEquiv.left_inv hp
  have hl := vel_same I I he
  rw [vel_comp I A I (c.symm.mdifferentiableAt (by simp) (c.toPartialEquiv.map_source hx))
    (c.mdifferentiableAt (by simp) hx),vel_id] at hl
  exact DFunLike.congr_fun hl v

theorem vel_right (c : PartialDiffeomorph I A X Y ∞) {y : Y} (hy : y ∈ c.target) (v : L) :
    vel I A c (c.symm y) (vel A I c.symm y v) = v :=
  vel_left A I c.symm hy v

theorem vel_surj (c : PartialDiffeomorph I A X Y ∞) {x : X} (hx : x ∈ c.source) :
    Surjective (vel I A c x) := by
  intro v
  refine ⟨vel A I c.symm (c x) v,?_⟩
  have he := vel_right I A c (c.toPartialEquiv.map_source hx) v
  rw [show c.symm (c x) = x from c.toPartialEquiv.left_inv hx] at he
  exact he

#print axioms vel
#print axioms vel_same
#print axioms vel_id
#print axioms vel_space
#print axioms vel_comp
#print axioms vel_prod
#print axioms vel_left
#print axioms vel_right
#print axioms vel_surj
end Knot036.Tail
end

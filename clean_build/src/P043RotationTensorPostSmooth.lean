import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Smooth variable colour postcomposition in the literal ordered tensors. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set
open scoped ContDiff
namespace KnotHolonomy.P043RotationTensorPostSmooth
universe u v w z
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type z} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {r : ℕ} {U : Set X} {A : X→V→L[ℝ]W} {f : X→ContinuousMultilinearMap ℝ (fun _:Fin r=>E) V}

theorem post_smooth (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x=>(A x).compContinuousMultilinearMap (f x)) U :=
  (isBoundedBilinearMap_compMultilinear (𝕜:=ℝ) (E:=fun _:Fin r=>E) (F:=V) (G:=W)).contDiff.comp_contDiffOn
    (hA.prodMk hf)

end KnotHolonomy.P043RotationTensorPostSmooth

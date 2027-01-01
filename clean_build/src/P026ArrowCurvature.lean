import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature

universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Coefficients (X : Type u) (V : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  X → X →L[ℝ] (V →L[ℝ] V)

def curvatureValue (A : Coefficients X V) (x v w : X) (a : V) : V :=
  fderiv ℝ A x v w a - fderiv ℝ A x w v a +
    A x v (A x w a) - A x w (A x v a)

/-- Differentiate the all-slot original connection change equation. This is
an internal calculus lemma; the actual GG30 arrow identity supplies hchange. -/
theorem coefficient_change_derivative
    (A : Coefficients X V) (B : Coefficients X W)
    (f : X → X) (E : X → V →L[ℝ] W) (x : X)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hE : ContDiffAt ℝ ∞ E x)
    (hchange : ∀ᶠ y in 𝓝 x, ∀ w a,
      B (f y) (fderiv ℝ f y w) (E y a) =
        E y (A y w a) - fderiv ℝ E y w a)
    (v w : X) (a : V) :
    fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) (E x a) =
      E x (fderiv ℝ A x v w a) + fderiv ℝ E x v (A x w a) -
      fderiv ℝ (fderiv ℝ E) x v w a -
      B (f x) (fderiv ℝ f x w) (fderiv ℝ E x v a) -
      B (f x) (fderiv ℝ (fderiv ℝ f) x v w) (E x a) := by
  have hf1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have hf2 := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hE1 := (hE.differentiableAt (by simp)).hasFDerivAt
  have hE2 := ((hE.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hdfw := (ContinuousLinearMap.apply ℝ X w).hasFDerivAt.comp x hf2
  have hEa := (ContinuousLinearMap.apply ℝ W a).hasFDerivAt.comp x hE1
  have hBf : HasFDerivAt (fun y => B (f y))
      ((fderiv ℝ B (f x)).comp (fderiv ℝ f x)) x := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := f) (g := B) x hB.hasFDerivAt hf1
  have hBfw := hBf.clm_apply hdfw
  have hleft := hBfw.clm_apply hEa
  have hAw : HasFDerivAt (fun y => A y w)
      ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w).comp (fderiv ℝ A x)) x := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := A)
      (g := (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w)) x
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w).hasFDerivAt hA.hasFDerivAt
  have hAwa := (ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp x hAw
  have hdEw := (ContinuousLinearMap.apply ℝ (V →L[ℝ] W) w).hasFDerivAt.comp x hE2
  have hdEwa := (ContinuousLinearMap.apply ℝ W a).hasFDerivAt.comp x hdEw
  have hright := (hE1.clm_apply hAwa).sub hdEwa
  have heq : (fun y => B (f y) (fderiv ℝ f y w) (E y a)) =ᶠ[𝓝 x]
      fun y => E y (A y w a) - fderiv ℝ E y w a := by
    filter_upwards [hchange] with y hy
    exact hy w a
  have he := congrArg (fun L : X →L[ℝ] W => L v)
    ((hleft.congr_of_eventuallyEq heq.symm).unique hright)
  change B (f x) (fderiv ℝ f x w) (fderiv ℝ E x v a) +
      (B (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
        fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) (E x a) =
      E x (fderiv ℝ A x v w a) + fderiv ℝ E x v (A x w a) -
        fderiv ℝ (fderiv ℝ E) x v w a at he
  simp only [ContinuousLinearMap.add_apply] at he
  calc
    _ = (B (f x) (fderiv ℝ f x w) (fderiv ℝ E x v a) +
      (B (f x) (fderiv ℝ (fderiv ℝ f) x v w) (E x a) +
        fderiv ℝ B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) (E x a))) -
      B (f x) (fderiv ℝ f x w) (fderiv ℝ E x v a) -
      B (f x) (fderiv ℝ (fderiv ℝ f) x v w) (E x a) := by abel
    _ = _ := by rw [he]

/-- Actual two-slot curvature naturality follows from the connection change
law by ordinary differentiation; both true df slots are preserved. This works
for chart-indexed different fibres and a variable original fibre transition. -/
theorem curvature_change
    (A : Coefficients X V) (B : Coefficients X W)
    (f : X → X) (E : X → V →L[ℝ] W) (x : X)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hE : ContDiffAt ℝ ∞ E x)
    (hchange : ∀ᶠ y in 𝓝 x, ∀ w a,
      B (f y) (fderiv ℝ f y w) (E y a) =
        E y (A y w a) - fderiv ℝ E y w a)
    (v w : X) (a : V) :
    curvatureValue B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) (E x a) =
      E x (curvatureValue A x v w a) := by
  have hvw := coefficient_change_derivative A B f E x hA hB hf hE hchange v w a
  have hwv := coefficient_change_derivative A B f E x hA hB hf hE hchange w v a
  have hc := hchange.self_of_nhds
  unfold curvatureValue
  rw [hvw, hwv, hc w a, hc v a]
  simp only [map_sub]
  rw [hc v, hc w,
    (hf.isSymmSndFDerivAt (by simp)).eq v w,
    (hE.isSymmSndFDerivAt (by simp)).eq v w]
  simp only [map_add, map_sub]
  abel

#print axioms curvature_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature

import LocalPair

noncomputable section

open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "End" => (E →L[ℝ] E)

private theorem cayley_add_fderiv {f g : Plane → End} (x w : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun z => f z + g z) x w = fderiv ℝ f x w + fderiv ℝ g x w := by
  rw [fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

private theorem cayley_mul_fderiv {f g : Plane → End} (x w : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun z => f z * g z) x w =
      f x * fderiv ℝ g x w + fderiv ℝ f x w * g x := by
  rw [fderiv_fun_mul' hf hg] <;> rfl

theorem cayley_derivatives [FiniteDimensional ℝ E] (P T : Plane → End)
    (hp : ContDiff ℝ ∞ P) (ht : ContDiff ℝ ∞ T) (he : ∀ x, (1 - P x) * T x = 1 + P x)
    (y : Plane) (hy : P y = 0) (hty : T y = 1) :
    (∀ w, fderiv ℝ T y w = (2 : ℝ) • fderiv ℝ P y w) ∧
      (∀ v w, fderiv ℝ (fun x => fderiv ℝ T x w) y v =
        (2 : ℝ) • fderiv ℝ (fun x => fderiv ℝ P x w) y v +
          (fderiv ℝ P y v * fderiv ℝ T y w + fderiv ℝ P y w * fderiv ℝ T y v)) := by
  have hSolved : T = fun x => 1 + P x + P x * T x := by
    funext x
    have hx := he x
    rw [sub_mul, one_mul] at hx
    exact sub_eq_iff_eq_add.mp hx
  have hP (x : Plane) := hp.differentiable (by simp) x
  have hT (x : Plane) := ht.differentiable (by simp) x
  have hDeriv (w : Plane) :
      (fun x => fderiv ℝ T x w) =
        fun x => fderiv ℝ P x w + (P x * fderiv ℝ T x w + fderiv ℝ P x w * T x) := by
    funext x
    have hOne : DifferentiableAt ℝ (fun _ : Plane => (1 : End)) x :=
      differentiableAt_const (1 : End)
    calc
      _ = fderiv ℝ (fun z => 1 + P z + P z * T z) x w :=
        congrArg (fun f : Plane → End => fderiv ℝ f x w) hSolved
      _ = _ := by
        rw [cayley_add_fderiv (f:=fun z => 1 + P z) (g:=fun z => P z * T z) x w (hOne.add (hP x)) ((hP x).mul (hT x)),
          cayley_add_fderiv x w hOne (hP x), fderiv_const_apply,
          ContinuousLinearMap.zero_apply, zero_add, cayley_mul_fderiv x w (hP x) (hT x)]
  constructor
  · intro w
    simpa only [hy, hty, zero_mul, mul_one, zero_add, two_smul] using congrFun (hDeriv w) y
  · intro v w
    let pW : Plane → End := fun x => fderiv ℝ P x w
    let tW : Plane → End := fun x => fderiv ℝ T x w
    have hpW : DifferentiableAt ℝ pW y :=
      ((hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y
    have htW : DifferentiableAt ℝ tW y :=
      ((ht.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) y
    have hpProduct : DifferentiableAt ℝ (fun x => P x * tW x) y := (hP y).mul htW
    have htProduct : DifferentiableAt ℝ (fun x => pW x * T x) y := hpW.mul (hT y)
    calc
      fderiv ℝ (fun x => fderiv ℝ T x w) y v =
          fderiv ℝ (fun x => pW x + (P x * tW x + pW x * T x)) y v :=
        congrArg (fun f : Plane → End => fderiv ℝ f y v) (hDeriv w)
      _ = _ := by
        rw [cayley_add_fderiv (g:=fun x => P x * tW x + pW x * T x) y v hpW (hpProduct.add htProduct),
          cayley_add_fderiv y v hpProduct htProduct,
          cayley_mul_fderiv y v (hP y) htW, cayley_mul_fderiv y v hpW (hT y)]
        simp only [hy, hty, zero_mul, mul_one, zero_add, two_smul, pW, tW]
        abel

#print axioms cayley_derivatives

end Knot036.Chart
end

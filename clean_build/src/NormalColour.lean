import CayleyFrame
import CayleyJet
import RadialSeed
import GaugeConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "End" => (E →L[ℝ] E)

def turn (C : Connection E) (y x : Plane) : End := cayley (radialSeed C y x)
def connectionField (C : Connection E) (y v w : Plane) : End :=
  (fderiv ℝ C y v w - fderiv ℝ C y w v) +
    (C y v * C y w - C y w * C y v)

theorem turn_self (C : Connection E) (y : Plane) : turn C y y = 1 := by
  rw [turn,seed_zero,cayley_zero]

variable (C : Connection E) (y : Plane)
  (h : ∀ᶠ x in 𝓝 y, ∀ u, (C x u).adjoint = -C x u)
  (hc : DifferentiableAt ℝ C y)
include h hc

theorem turn_ortho (x : Plane) :
    (turn C y x).adjoint * turn C y x = 1 ∧ turn C y x * (turn C y x).adjoint = 1 :=
  cayley_ortho _ (seed_skew C y h hc x)

theorem turn_smooth : ContDiff ℝ ∞ (turn C y) :=
  cayley_smooth _ (seed_smooth C y) (seed_skew C y h hc)

private theorem turn_jet :
    (∀ w, fderiv ℝ (turn C y) y w = -C y w) ∧
    (∀ v w, fderiv ℝ (fun x => fderiv ℝ (turn C y) x w) y v =
      (-1/2:ℝ) • (fderiv ℝ C y v w + fderiv ℝ C y w v) +
        (1/2:ℝ) • (C y v * C y w + C y w * C y v)) := by
  obtain ⟨ht,hk⟩ := cayley_derivatives (radialSeed C y) (turn C y) (seed_smooth C y)
    (turn_smooth C y h hc) (fun x => cayley_left _ (seed_skew C y h hc x))
    y (seed_zero C y) (turn_self C y)
  have hi (v : Plane) : fderiv ℝ (turn C y) y v = -C y v := by
    rw [ht,seed_first,smul_smul]
    norm_num
  refine ⟨hi,?_⟩
  intro v w
  rw [hk,seed_second,hi,hi,seed_first,seed_first,smul_smul,smul_mul_assoc,
    smul_mul_assoc,mul_neg,mul_neg,smul_neg,smul_neg,← neg_smul,← neg_smul,← smul_add]
  norm_num

theorem turn_deriv (v : Plane) : fderiv ℝ (turn C y) y v = - C y v :=
  (turn_jet C y h hc).1 v

theorem turn_centre (w : Plane) : gauged C (turn C y) y w = 0 := by
  rw [gauged,turn_deriv C y h hc,turn_self,mul_one,neg_add_cancel,mul_zero]

private theorem conn_slot (w v : Plane) :
    fderiv ℝ (fun x => C x w) y v = fderiv ℝ C y v w := by
  have h0 := hc.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  have e : (fun x => C x w) = fun x => C x ((fun _ => w) x) := rfl
  rw [e,h0.fderiv]
  simp

theorem turn_curvature (v w : Plane) :
    fderiv ℝ (fun x => gauged C (turn C y) x w) y v =
      (1/2:ℝ) • connectionField C y v w := by
  let T := turn C y
  let M := fun x => fderiv ℝ T x w + C x w * T x
  have hT : ContDiff ℝ ∞ T := turn_smooth C y h hc
  have h0 : T y = 1 := turn_self C y
  have h1 : ∀ u, fderiv ℝ T y u = - C y u := turn_deriv C y h hc
  have hm : M y = 0 := by simp only [M,h1,h0,mul_one,neg_add_cancel]
  have hd : DifferentiableAt ℝ T y := hT.differentiable (by simp) _
  have hdw : DifferentiableAt ℝ (fun x => fderiv ℝ T x w) y :=
    ((hT.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) _
  have hc' : DifferentiableAt ℝ (fun x => C x w) y :=
    hc.clm_apply (differentiableAt_const w)
  have hm' : DifferentiableAt ℝ M y := hdw.add (hc'.mul hd)
  let J : End ≃ₗᵢ[ℝ] End := ContinuousLinearMap.adjoint
  have had : DifferentiableAt ℝ (fun x => (T x).adjoint) y :=
    (J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hT).differentiable (by simp) _
  have he : fderiv ℝ (fun x => gauged C T x w) y v = fderiv ℝ M y v := by
    change fderiv ℝ (fun x => (T x).adjoint * M x) y v = _
    rw [fderiv_fun_mul' had hm']
    change (T y).adjoint * fderiv ℝ M y v +
      fderiv ℝ (fun x => (T x).adjoint) y v * M y = _
    rw [hm,h0,ContinuousLinearMap.adjoint_one,mul_zero,one_mul,add_zero]
  have he' : fderiv ℝ M y v = fderiv ℝ (fun x => fderiv ℝ T x w) y v +
      (C y w * fderiv ℝ T y v + fderiv ℝ (fun x => C x w) y v * T y) := by
    unfold M
    have hprod : DifferentiableAt ℝ (fun x => C x w * T x) y := hc'.mul hd
    rw [fderiv_fun_add hdw hprod,fderiv_fun_mul' hc' hd]
    rfl
  change fderiv ℝ (fun x => gauged C T x w) y v = _
  rw [he,he',h1,h0,mul_one,conn_slot C y h hc]
  unfold T
  rw [(turn_jet C y h hc).2]
  unfold connectionField
  rw [mul_neg]
  module

#print axioms turn
#print axioms connectionField
#print axioms turn_self
#print axioms turn_ortho
#print axioms turn_smooth
#print axioms turn_deriv
#print axioms turn_centre
#print axioms turn_curvature
end Knot036.Chart
end

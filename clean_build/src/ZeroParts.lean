import PartialColour
import BlockJet

noncomputable section

open Filter
open Topology
open scoped ContDiff BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

def onePart (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (k : Fin 4) (x : Plane) : FlatOp :=
  oneField A (coupled A B c) a (coupled a b c) k x - oneField A B a b k x

def zeroPart (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (x : Plane) : FlatOp :=
  zeroField A (coupled A B c) (coupled a b c) x - zeroField A B b x

private theorem extra_smooth (A : FirstMatrix) (c : Colours) (W : Set Plane)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) W) (hc : ∀ j, ContDiffOn ℝ ∞ (c j) W) :
    ContDiffOn ℝ ∞ (extra A c) W := by
  unfold extra
  exact ContDiffOn.sum (fun j _ => (hA j).mul (spread.contDiff.comp_contDiffOn (hc j)))

private theorem extra_colour (A : FirstMatrix) (c : Colours) (x : Plane)
    (hA : ∀ j, IsSpin (A j x)) (hc : ∀ j, (c j x).adjoint = -c j x) :
    ColourZero (extra A c x) :=
  ColourZero.sum Finset.univ _ (fun j _ => ColourZero.spin_mul_spread (hA j) (hc j))

private theorem extra_center (A : FirstMatrix) (c : Colours) (hc : ∀ k, c k 0 = 0) :
    extra A c 0 = 0 := by
  simp [extra, hc]

theorem onePart_formula (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (c : Colours) (k : Fin 4) (x : Plane) :
    onePart A B a b c k x = extra A c x * a k x + A k x * extra a c x := by
  simp only [onePart, oneField, coupled_eq, add_mul, mul_add] <;> abel

variable {W : Set Plane} {A a : FirstMatrix} {B b : ZeroMatrix} {c : Colours}

theorem onePart_colour (hAB : regularSpin A B W) (hab : regularSpin a b W)
    (hc : regularColour c W) (k : Fin 4) (x : Plane) (hx : x ∈ W) :
    ColourZero (onePart A B a b c k x) := by
  have hA := extra_colour A c x (fun j => hAB.2.2.1 j x hx) (fun j => hc.2 j x hx)
  have ha := extra_colour a c x (fun j => hab.2.2.1 j x hx) (fun j => hc.2 j x hx)
  rw [onePart_formula]
  exact (hA.mul_spin (hab.2.2.1 k x hx)).add (ha.spin_mul (hAB.2.2.1 k x hx))

theorem zeroPart_formula (hW : IsOpen W) (hab : regularSpin a b W)
    (hc : regularColour c W) (x : Plane) (hx : x ∈ W) :
    zeroPart A B a b c x =
      extra A c x * b x + B x * extra a c x +
      (∑ j, A j x * fderiv ℝ (extra a c) x (unit j)) + extra A c x * extra a c x := by
  have hb : DifferentiableAt ℝ b x :=
    (hab.2.1.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (extra a c) x :=
    ((extra_smooth a c W hab.1 hc.1).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hf : coupled a b c = (fun y => b y + extra a c y) := funext (coupled_eq a b c)
  have hj (j : Fin 4) : fderiv ℝ (coupled a b c) x (unit j) =
      fderiv ℝ b x (unit j) + fderiv ℝ (extra a c) x (unit j) := by
    rw [hf, fderiv_fun_add hb he, ContinuousLinearMap.add_apply]
  simp only [zeroPart, zeroField, coupled_eq, hj, add_mul, mul_add, Finset.sum_add_distrib] <;> abel

theorem zeroPart_linear_colour (hW : IsOpen W) (hAB : regularSpin A B W)
    (hab : regularSpin a b W) (hc : regularColour c W) (x : Plane) (hx : x ∈ W) :
    ColourZero (zeroPart A B a b c x - extra A c x * extra a c x) := by
  have hA := extra_colour A c x (fun j => hAB.2.2.1 j x hx) (fun j => hc.2 j x hx)
  have ha := extra_colour a c x (fun j => hab.2.2.1 j x hx) (fun j => hc.2 j x hx)
  have hDer (j : Fin 4) : ColourZero (fderiv ℝ (extra a c) x (unit j)) := by
    have hd : DifferentiableAt ℝ (extra a c) x :=
      ((extra_smooth a c W hab.1 hc.1).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    exact ColourZero.deriv_on (extra a c) W hW x (unit j) hx hd (fun y hy =>
      extra_colour a c y (fun k => hab.2.2.1 k y hy) (fun k => hc.2 k y hy))
  rw [zeroPart_formula (A := A) (B := B) hW hab hc x hx, add_sub_cancel_right]
  exact ((hA.mul_spin (hab.2.2.2 x hx)).add (ha.spin_mul (hAB.2.2.2 x hx))).add
    (ColourZero.sum Finset.univ _ (fun j _ => (hDer j).spin_mul (hAB.2.2.1 j x hx)))

private theorem zeroField_smooth (A : FirstMatrix) (B b : ZeroMatrix) (W : Set Plane)
    (hW : IsOpen W) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) W) (hB : ContDiffOn ℝ ∞ B W)
    (hb : ContDiffOn ℝ ∞ b W) : ContDiffOn ℝ ∞ (zeroField A B b) W := by
  have hdb := hb.fderiv_of_isOpen (m := ∞) hW (by simp)
  unfold zeroField
  exact (hB.mul hb).add (ContDiffOn.sum (fun j _ =>
    (hA j).mul (hdb.clm_apply contDiffOn_const)))

theorem zeroPart_deriv_colour (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (hAB : regularSpin A B W) (hab : regularSpin a b W) (hc : regularColour c W)
    (hcentre : ∀ k, c k 0 = 0) (v : Plane) :
    ColourZero (fderiv ℝ (zeroPart A B a b c) 0 v) := by
  have hA0 : DifferentiableAt ℝ (extra A c) 0 :=
    ((extra_smooth A c W hAB.1 hc.1).contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)
  have ha0 : DifferentiableAt ℝ (extra a c) 0 :=
    ((extra_smooth a c W hab.1 hc.1).contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)
  have hDs : ContDiffOn ℝ ∞ (zeroPart A B a b c) W :=
    (zeroField_smooth A _ _ W hW hAB.1 (coupled_smooth A B c W hAB.1 hAB.2.1 hc.1)
      (coupled_smooth a b c W hab.1 hab.2.1 hc.1)).sub
        (zeroField_smooth A B b W hW hAB.1 hAB.2.1 hab.2.1)
  have hD := (hDs.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)
  have hProd : fderiv ℝ (fun x => extra A c x * extra a c x) 0 v = 0 := by
    rw [fderiv_fun_mul' hA0 ha0]
    change extra A c 0 * fderiv ℝ (extra a c) 0 v +
      fderiv ℝ (extra A c) 0 v * extra a c 0 = 0
    rw [extra_center A c hcentre, extra_center a c hcentre, zero_mul, mul_zero, add_zero]
  have h := ColourZero.deriv_on (fun x => zeroPart A B a b c x - extra A c x * extra a c x)
    W hW 0 v h0 (hD.sub (hA0.mul ha0)) (zeroPart_linear_colour hW hAB hab hc)
  have hp : DifferentiableAt ℝ (fun x => extra A c x * extra a c x) 0 := hA0.mul ha0
  rw [fderiv_fun_sub hD hp, ContinuousLinearMap.sub_apply, hProd, sub_zero] at h
  exact h

theorem ColourZero.trace {L : FlatOp} (h : ColourZero L) : Matrix.trace (fibreMatrix L) = 0 := by
  unfold ColourZero at h
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, h, Finset.sum_const_zero]

theorem zeroPart_trace (hW : IsOpen W) (hAB : regularSpin A B W) (hab : regularSpin a b W)
    (hc : regularColour c W) (x : Plane) (hx : x ∈ W) :
    Matrix.trace (fibreMatrix (zeroPart A B a b c x)) =
      Matrix.trace (fibreMatrix (extra A c x * extra a c x)) := by
  have h := (zeroPart_linear_colour hW hAB hab hc x hx).trace
  rw [fibreMatrix_sub, Matrix.trace_sub] at h
  exact sub_eq_zero.mp h

theorem zeroPart_trace_swap (hW : IsOpen W) (hAB : regularSpin A B W) (hab : regularSpin a b W)
    (hc : regularColour c W) (x : Plane) (hx : x ∈ W) :
    Matrix.trace (fibreMatrix (zeroPart A B a b c x)) =
      Matrix.trace (fibreMatrix (zeroPart a b A B c x)) := by
  rw [zeroPart_trace hW hAB hab hc x hx, zeroPart_trace hW hab hAB hc x hx,
    fibreMatrix_mul, fibreMatrix_mul]
  exact Matrix.trace_mul_comm _ _

#print axioms onePart
#print axioms zeroPart
#print axioms onePart_formula
#print axioms onePart_colour
#print axioms zeroPart_formula
#print axioms zeroPart_linear_colour
#print axioms zeroPart_deriv_colour
#print axioms ColourZero.trace
#print axioms zeroPart_trace
#print axioms zeroPart_trace_swap

end Knot036.Chart

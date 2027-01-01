import PartialColour
import BlockJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


def fieldJet (r : ℕ) (M : ZeroMatrix) (i l : Row) : Poly :=
  homogeneous r (fun z => fibreMatrix (M (rectPlane z)) i l)

variable {M N : ZeroMatrix} {W : Set Plane}

private theorem entry_smooth (h : ContDiffAt ℝ ∞ M 0) (i l : Row) :
    ContDiffAt ℝ ∞ (fun z => fibreMatrix (M (rectPlane z)) i l) 0 := by
  have ht : ContDiffAt ℝ ∞ M (rectPlane 0) := by rwa [map_zero]
  exact (fibre_entry i l).contDiff.contDiffAt.comp 0
    (ht.comp 0 rectPlane.toContinuousLinearMap.contDiff.contDiffAt)

theorem fieldJet_sub (r : ℕ) (hM : ContDiffAt ℝ ∞ M 0) (hN : ContDiffAt ℝ ∞ N 0)
    (i l : Row) :
    fieldJet r M i l - fieldJet r N i l = fieldJet r (fun x => M x - N x) i l := by
  rw [fieldJet,fieldJet,fieldJet,← homogeneous_sub r _ _ (entry_smooth hM i l)
    (entry_smooth hN i l)]
  simp only [fibreMatrix_sub, Matrix.sub_apply]

theorem fieldJet_zero (M : ZeroMatrix) (i l : Row) :
    fieldJet 0 M i l = MvPolynomial.C (fibreMatrix (M 0) i l) := by
  rw [fieldJet,homogeneous_zero,map_zero]

theorem rect_unit (j : Fin 4) : rectPlane (Pi.single j 1) = unit j := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  change (Pi.single j (1:ℝ) : Fin 4 → ℝ) i = (EuclideanSpace.single j (1:ℝ)) i
  simp [Pi.single_apply,EuclideanSpace.single_apply,eq_comm]

theorem fieldJet_one (hM : ContDiffAt ℝ ∞ M 0) (i l : Row) :
    fieldJet 1 M i l = ∑ j, MvPolynomial.C
      (fibreMatrix (fderiv ℝ M 0 (unit j)) i l) * MvPolynomial.X j := by
  rw [fieldJet,homogeneous_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : DifferentiableAt ℝ (fun y => fibreMatrix (M y) i l) (rectPlane 0) := by
    rw [map_zero]
    exact (fibre_entry i l).differentiableAt.comp 0 (hM.differentiableAt (by simp))
  have e := congrArg (fun D : Rect →L[ℝ] ℝ => D (Pi.single j 1))
    (hm.hasFDerivAt.comp 0 rectPlane.toContinuousLinearMap.hasFDerivAt).fderiv
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_zero,rect_unit] at e
  rw [fibre_deriv M 0 _ (hM.differentiableAt (by simp)),e]

theorem fieldJet_colour (r : ℕ) (hM : ContDiffAt ℝ ∞ M 0)
    (hc : ∀ᶠ x in 𝓝 0, ColourZero (M x)) (s t : Fin 4) :
    ∑ i, fieldJet r M (s,i) (t,i) = 0 := by
  unfold fieldJet
  rw [← homogeneous_sum r (fun i x => fibreMatrix (M (rectPlane x)) (s,i) (t,i))
    (fun i => entry_smooth hM (s,i) (t,i)), ← homogeneous_zero_fun r]
  apply homogeneous_congr
  have ht : Tendsto rectPlane (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using rectPlane.continuous.tendsto 0
  exact (ht.eventually hc).mono (fun x hx => hx s t)

theorem fieldJet_deriv_colour (hM : ContDiffAt ℝ ∞ M 0)
    (hc : ∀ v, ColourZero (fderiv ℝ M 0 v)) (s t : Fin 4) :
    ∑ i, fieldJet 1 M (s,i) (t,i) = 0 := by
  simp only [fieldJet_one hM]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul,← map_sum, hc (unit j) s t, map_zero,zero_mul]

theorem fieldJet_trace (r : ℕ) (hM : ContDiffAt ℝ ∞ M 0) :
    ∑ i, fieldJet r M i i =
      homogeneous r (fun x => (fibreMatrix (M (rectPlane x))).trace) := by
  unfold fieldJet
  exact (homogeneous_sum r (fun i x => fibreMatrix (M (rectPlane x)) i i)
    (fun i => entry_smooth hM i i)).symm

theorem fieldJet_trace_eq (r : ℕ) (hM : ContDiffAt ℝ ∞ M 0) (hN : ContDiffAt ℝ ∞ N 0)
    (hc : ∀ᶠ x in 𝓝 0, (fibreMatrix (M x)).trace = (fibreMatrix (N x)).trace) :
    ∑ i, fieldJet r M i i = ∑ i, fieldJet r N i i := by
  rw [fieldJet_trace _ hM,fieldJet_trace _ hN]
  apply homogeneous_congr
  have ht : Tendsto rectPlane (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using rectPlane.continuous.tendsto 0
  exact ht.eventually hc

theorem fieldJet_first (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix)
    (b : ZeroMatrix) (r : ℕ) (i l : Row) (k : Fin 4) :
    (blockJet A B a b).first r i l k = fieldJet r (oneField A B a b k) i l := by
  simp only [blockJet,smoothJet,fieldJet,oneField_entry]

theorem fieldJet_potential (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix)
    (b : ZeroMatrix) (r : ℕ) (i l : Row) :
    (blockJet A B a b).potential r i l = fieldJet r (zeroField A B b) i l := by
  simp only [blockJet,smoothJet,fieldJet,zeroField_entry]
#print axioms fieldJet
#print axioms fieldJet_sub
#print axioms fieldJet_zero
#print axioms rect_unit
#print axioms fieldJet_one
#print axioms fieldJet_colour
#print axioms fieldJet_deriv_colour
#print axioms fieldJet_trace
#print axioms fieldJet_trace_eq
#print axioms fieldJet_first
#print axioms fieldJet_potential
end Knot036.Chart
end

import LaplaceData036
import FieldJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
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


variable {W : Set Plane} {A a : FirstMatrix} {B b : ZeroMatrix}
  {G : MetricArray} {β : DriftArray} {C : FibreConn} {V : FlatOp}

theorem metricJet_symm (hW : IsOpen W) (h0 : (0:Plane) ∈ W)
    (h : ∀ x ∈ W, ∀ j k, G j k x = G k j x) (m : ℕ) (j k : Fin 4) :
    metricJet G m j k = metricJet G m k j := by
  have hz : (0 : Rect) ∈ rectPlane ⁻¹' W := by
    simpa only [mem_preimage, map_zero] using h0
  apply homogeneous_congr
  filter_upwards [(hW.preimage rectPlane.continuous).eventually_mem hz] with y hy
  simp only [h _ hy j k, show (j = k) = (k = j) from propext eq_comm]

theorem sqTwo_scalar (h : scalarSecond A a G W)
    (x : Plane) (hx : x ∈ W) (i l : Row) (j k : Fin 4) :
    sqTwo A a (pack i) (pack l) j k x =
      if i=l then (G j k x - if j=k then 1 else 0) else 0 := by
  have he := congrArg (fun L : FlatOp => fibreMatrix L i l) (h x hx j k)
  simp only [fibreMatrix_add, Matrix.add_apply,fibreMatrix_smul,fibreMatrix_one,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at he
  change -(fibreMatrix (A j x * a k x) i l + fibreMatrix (A k x * a j x) i l) / 2 -
     (if pack i = pack l ∧ j=k then (1:ℝ) else 0) = _
  simp only [he,Equiv.apply_eq_iff_eq]
  by_cases hl : i=l <;> simp [hl] <;> ring

theorem jet_second (hW : IsOpen W) (h0 : (0:Plane) ∈ W)
    (h : scalarSecond A a G W) (B b : ZeroMatrix)
    (r : ℕ) (i l : Row) (j k : Fin 4) :
    (blockJet A B a b).second r i l j k = diagP (metricJet G (r+1) j k) i l := by
  have hz : (0 : Rect) ∈ rectPlane ⁻¹' W := by
    simpa only [mem_preimage, map_zero] using h0
  have hn := (hW.preimage rectPlane.continuous).eventually_mem hz
  unfold diagP
  by_cases hi : i=l
  · rw [if_pos hi]
    apply homogeneous_congr
    exact hn.mono fun z he => (sqTwo_scalar h (rectPlane z) he i l j k).trans (if_pos hi)
  · rw [if_neg hi, ← homogeneous_zero_fun (r+1)]
    apply homogeneous_congr
    exact hn.mono fun z he => (sqTwo_scalar h (rectPlane z) he i l j k).trans (if_neg hi)

theorem jet_value (a : FirstMatrix) (h : scalarValue A B b β C V) (i l : Row) :
    (blockJet A B a b).potential 0 i l =
      MvPolynomial.C (connValue (driftVal β) (connMatrix C) (connDerivative C) (fibreMatrix V) i l) := by
  rw [fieldJet_potential,fieldJet_zero,h,fibreMatrix_sub,fibreMatrix_sub,fibreMatrix_add]
  simp only [fibreMatrix_sum,fibreMatrix_smul,fibreMatrix_mul,connValue,wdrift,wdiag,wprod,
    connMatrix,driftVal,connDerivative]

theorem fieldJet_diag (f : Plane → ℝ) (r : ℕ) (i l : Row) :
    fieldJet r (fun x => f x • (1:FlatOp)) i l =
      diagP (homogeneous r (fun z => f (rectPlane z))) i l := by
  simp only [fieldJet,diagP,fibreMatrix_smul,fibreMatrix_one,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply]
  by_cases h : i=l <;> simp [h,homogeneous_zero_fun]

theorem fieldJet_twice (M : ZeroMatrix) (h : ContDiffAt ℝ ∞ M 0) (r : ℕ) (i l : Row) :
    fieldJet r (fun x => (2:ℝ) • M x) i l =
      MvPolynomial.C (2:ℝ) * fieldJet r M i l := by
  have hs : ContDiffAt ℝ ∞ (fun z => fibreMatrix (M (rectPlane z)) i l) 0 := by
    have ht : ContDiffAt ℝ ∞ M (rectPlane 0) := by rwa [map_zero]
    exact (fibre_entry i l).contDiff.contDiffAt.comp 0
      (ht.comp 0 rectPlane.toContinuousLinearMap.contDiff.contDiffAt)
  simp only [fibreMatrix_smul,Matrix.smul_apply,smul_eq_mul,fieldJet,homogeneous_add r _ _ hs hs,
    map_ofNat,two_mul]

theorem jet_first_eq (hW : IsOpen W) (h0 : (0:Plane) ∈ W)
    (h : scalarFirst A B a b G β C W) (hs : smoothData G β C W)
    (k : Fin 4) (ht : ContDiffAt ℝ ∞ (connLine G C k) 0)
    (r : ℕ) (i l : Row) :
    (blockJet A B a b).first r i l k =
      diagP (homogeneous r (fun z => β k (rectPlane z))) i l -
      MvPolynomial.C (2:ℝ) * fieldJet r (connLine G C k) i l := by
  have hz : (0 : Rect) ∈ rectPlane ⁻¹' W := by
    simpa only [mem_preimage, map_zero] using h0
  have hβ : ContDiffAt ℝ ∞ (fun x => β k x • (1:FlatOp)) 0 :=
    ((hs.2.1 k).contDiffAt (hW.mem_nhds h0)).smul contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun x => (2:ℝ) • connLine G C k x) 0 :=
    (show ContDiffAt ℝ ∞ (fun _ : Plane => (2:ℝ)) 0 from contDiffAt_const).smul ht
  rw [fieldJet_first,← fieldJet_diag,← fieldJet_twice _ ht,fieldJet_sub r hβ h₂]
  apply homogeneous_congr
  filter_upwards [(hW.preimage rectPlane.continuous).eventually_mem hz] with z he
  exact congrArg (fun M : FlatOp => fibreMatrix M i l) (h (rectPlane z) he k)
#print axioms metricJet_symm
#print axioms sqTwo_scalar
#print axioms jet_second
#print axioms jet_value
#print axioms fieldJet_diag
#print axioms fieldJet_twice
#print axioms jet_first_eq
end Knot036.Chart
end

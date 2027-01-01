import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option linter.unusedVariables false

open Set Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)

def slotD (j : Fin 4) (f : Plane → Fibre) (z : Plane) : Fibre :=
  fderiv ℝ f z (e j)

def oppA (A : FirstMatrix) : FirstMatrix :=
  fun j z => -(A j z).adjoint

def oppB (A : FirstMatrix) (B : ZeroMatrix) : ZeroMatrix :=
  fun z => (B z).adjoint - ∑ j, fderiv ℝ (fun x => (A j x).adjoint) z (e j)

private theorem adjoint_smooth (C : ZeroMatrix) (U : Set Plane)
    (hC : ContDiffOn ℝ ∞ C U) : ContDiffOn ℝ ∞ (fun z => (C z).adjoint) U := by
  let J : (Fibre →L[ℝ] Fibre) ≃ₗᵢ[ℝ] (Fibre →L[ℝ] Fibre) := ContinuousLinearMap.adjoint
  exact J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hC

private theorem slot_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Plane → W) (U : Set Plane) (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (e j)) U := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (hu.mem_nhds hz)).fderiv_right (by simp)
  exact (hd.clm_apply contDiffAt_const).contDiffWithinAt

private theorem slot_action {C : ZeroMatrix} {f : Plane → Fibre} {z : Plane}
    (hC : DifferentiableAt ℝ C z) (hf : DifferentiableAt ℝ f z) (j : Fin 4) :
    slotD j (fun x => C x (f x)) z =
      C z (slotD j f z) + fderiv ℝ C z (e j) (f z) := by
  unfold slotD
  rw [fderiv_clm_apply hC hf] <;> rfl

theorem oppA_smooth (A : FirstMatrix) (U : Set Plane) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) : ∀ j, ContDiffOn ℝ ∞ (oppA A j) U := by
  intro j
  exact (adjoint_smooth (A j) U (hA j)).neg

theorem oppB_smooth (A : FirstMatrix) (B : ZeroMatrix) (U : Set Plane) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (oppB A B) U := by
  refine (adjoint_smooth B U hB).sub (ContDiffOn.sum (fun j _ => ?_))
  exact slot_smooth (fun z => (A j z).adjoint) U hu (adjoint_smooth (A j) U (hA j)) j

theorem reverse_apply (A : FirstMatrix) (B : ZeroMatrix) (U : Set Plane) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U) (z : Plane) (hz : z ∈ U) :
    reverseOp A B f z = operate (oppA A) (oppB A B) f z := by
  have hNear := hu.mem_nhds hz
  have hfAt := (hf.contDiffAt hNear).differentiableAt (by simp)
  have hRead (j : Fin 4) :
      slotD j (fun x => (A j x).adjoint (f x)) z =
        (A j z).adjoint (slotD j f z) +
          fderiv ℝ (fun x => (A j x).adjoint) z (e j) (f z) :=
    slot_action (((adjoint_smooth (A j) U (hA j)).contDiffAt hNear).differentiableAt (by simp))
      hfAt j
  change (B z).adjoint (f z) - ∑ j, slotD j (fun x => (A j x).adjoint (f x)) z =
    ((B z).adjoint - ∑ j, fderiv ℝ (fun x => (A j x).adjoint) z (e j)) (f z) +
      ∑ j, (-(A j z).adjoint) (slotD j f z)
  simp only [hRead, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem operate_operate (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (U : Set Plane) (hu : IsOpen U) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) U)
    (hb : ContDiffOn ℝ ∞ b U) (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f U)
    (z : Plane) (hz : z ∈ U) :
    operate A B (operate a b f) z =
      (B z (b z (f z)) + ∑ j, A j z (fderiv ℝ b z (e j) (f z))) +
      (∑ k, (B z (a k z (slotD k f z)) + A k z (b z (slotD k f z)) +
        ∑ j, A j z (fderiv ℝ (a k) z (e j) (slotD k f z)))) +
      ∑ j, ∑ k, A j z (a k z (slotD j (slotD k f) z)) := by
  let p : Plane → Fibre := fun x => b x (f x)
  let q (k : Fin 4) : Plane → Fibre := fun x => a k x (slotD k f x)
  have hNear := hu.mem_nhds hz
  have hfAt := (hf.contDiffAt hNear).differentiableAt (by simp)
  have hbAt := (hb.contDiffAt hNear).differentiableAt (by simp)
  have haAt (k : Fin 4) := ((ha k).contDiffAt hNear).differentiableAt (by simp)
  have hfSlot (k : Fin 4) : DifferentiableAt ℝ (slotD k f) z :=
    ((slot_smooth f U hu hf k).contDiffAt hNear).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ p z := hbAt.clm_apply hfAt
  have hq : ∀ k ∈ (Finset.univ : Finset (Fin 4)), DifferentiableAt ℝ (q k) z :=
    fun k _ => (haAt k).clm_apply (hfSlot k)
  have hD (j : Fin 4) :
      slotD j (operate a b f) z = slotD j p z + ∑ k, slotD j (q k) z := by
    change (fderiv ℝ (fun x => p x + ∑ k, q k x) z) (e j) = _
    rw [fderiv_fun_add hp (DifferentiableAt.fun_sum hq), fderiv_fun_sum hq] <;>
      simp only [slotD, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  have hReadP (j : Fin 4) :
      slotD j p z = b z (slotD j f z) + fderiv ℝ b z (e j) (f z) :=
    slot_action hbAt hfAt j
  have hReadQ (j k : Fin 4) :
      slotD j (q k) z = a k z (slotD j (slotD k f) z) +
        fderiv ℝ (a k) z (e j) (slotD k f z) :=
    slot_action (haAt k) (hfSlot k) j
  have hMix :
      (∑ j, ∑ k, A j z (fderiv ℝ (a k) z (e j) (slotD k f z))) =
        ∑ k, ∑ j, A j z (fderiv ℝ (a k) z (e j) (slotD k f z)) :=
    Finset.sum_comm
  change B z (p z + ∑ k, q k z) + ∑ j, A j z (slotD j (operate a b f) z) = _
  simp only [hD, hReadP, hReadQ]
  simp only [p, q, map_add, map_sum, Finset.sum_add_distrib]
  rw [hMix] <;> abel

#print axioms slotD
#print axioms oppA
#print axioms oppB
#print axioms oppA_smooth
#print axioms oppB_smooth
#print axioms reverse_apply
#print axioms operate_operate

end Knot036.Chart

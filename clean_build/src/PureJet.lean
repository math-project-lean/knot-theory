import BlockJet

noncomputable section

open Set
open Filter
open Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart
open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private theorem two_entries_spin (A a : FirstMatrix) (z : Plane)
    (hA : ∀ k, IsSpin (A k z)) (ha : ∀ k, IsSpin (a k z))
    (s t : Fin 4) (i j : Fin 3) (k l : Fin 4) :
    sqTwo A a (pack (s, i)) (pack (t, j)) k l z =
      if i = j then sqTwo A a (pack (s, 0)) (pack (t, 0)) k l z else 0 := by
  have h₁ := ((hA k).mul (ha l)).blocks s t i j
  have h₂ := ((hA l).mul (ha k)).blocks s t i j
  simp only [fibreMatrix, Matrix.of_apply, ContinuousLinearMap.mul_apply] at h₁ h₂
  simp only [sqTwo, h₁, h₂, pack.injective.eq_iff, Prod.mk.injEq]
  by_cases hij : i = j <;> simp [hij]

private theorem one_field_spin (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (b : ZeroMatrix) {W : Set Plane} (hW : IsOpen W)
    (hA : regularSpin A B W) (ha : regularSpin a b W)
    (z : Plane) (hz : z ∈ W) (k : Fin 4) :
    IsSpin (oneField A B a b k z) := by
  unfold oneField
  apply (((hA.2.2.2 z hz).mul (ha.2.2.1 k z hz)).add
    ((hA.2.2.1 k z hz).mul (ha.2.2.2 z hz))).add
  refine IsSpin.sum Finset.univ _ (fun j _ => (hA.2.2.1 j z hz).mul ?_)
  exact IsSpin.deriv (a k) z (unit j)
    (((ha.1 k).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hW.eventually_mem hz).mono (fun x hx => ha.2.2.1 k x hx))

private theorem zero_field_spin (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (b : ZeroMatrix) {W : Set Plane} (hW : IsOpen W)
    (hA : regularSpin A B W) (ha : regularSpin a b W)
    (z : Plane) (hz : z ∈ W) :
    IsSpin (zeroField A B b z) := by
  unfold zeroField
  apply ((hA.2.2.2 z hz).mul (ha.2.2.2 z hz)).add
  refine IsSpin.sum Finset.univ _ (fun j _ => (hA.2.2.1 j z hz).mul ?_)
  exact IsSpin.deriv b z (unit j)
    ((ha.2.1.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hW.eventually_mem hz).mono (fun x hx => ha.2.2.2 x hx))

private theorem homogeneous_blocks (r : ℕ) {f g : Rect → ℝ} {i j : Fin 3}
    (h : ∀ᶠ x in 𝓝 (0 : Rect), f x = if i = j then g x else 0) :
    homogeneous r f = if i = j then homogeneous r g else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact homogeneous_congr r (h.mono (fun x hx => by simpa only [if_pos hij] using hx))
  · rw [if_neg hij, ← homogeneous_zero_fun r]
    exact homogeneous_congr r (h.mono (fun x hx => by simpa only [if_neg hij] using hx))

theorem pure_jet (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (W : Set Plane) (hW : IsOpen W) (h0 : 0 ∈ W) (hA : regularSpin A B W)
    (ha : regularSpin a b W) :
    ∃ J : Jet (Fin 4), ∀ r : ℕ,
      (∀ (s t : Fin 4) (i j : Fin 3) (k l : Fin 4),
        (blockJet A B a b).second r (s, i) (t, j) k l =
          if i = j then J.second r s t k l else 0) ∧
      (∀ (s t : Fin 4) (i j : Fin 3) (k : Fin 4),
        (blockJet A B a b).first r (s, i) (t, j) k =
          if i = j then J.first r s t k else 0) ∧
      (∀ (s t : Fin 4) (i j : Fin 3),
        (blockJet A B a b).potential r (s, i) (t, j) =
          if i = j then J.potential r s t else 0) := by
  let J : Jet (Fin 4) := {
    second := fun r s t k l => (blockJet A B a b).second r (s, 0) (t, 0) k l
    first := fun r s t k => (blockJet A B a b).first r (s, 0) (t, 0) k
    potential := fun r s t => (blockJet A B a b).potential r (s, 0) (t, 0) }
  have hNear : ∀ᶠ x : Rect in 𝓝 (0 : Rect), rectPlane x ∈ W := by
    have hz : (0 : Rect) ∈ rectPlane ⁻¹' W := by
      simpa only [mem_preimage, map_zero] using h0
    exact (hW.preimage rectPlane.continuous).eventually_mem hz
  refine ⟨J, fun r => ⟨?_, ?_, ?_⟩⟩
  · intro s t i j k l
    change homogeneous (r + 1) (fun x => sqTwo A a (pack (s, i)) (pack (t, j)) k l (rectPlane x)) =
      if i = j then
        homogeneous (r + 1) (fun x => sqTwo A a (pack (s, 0)) (pack (t, 0)) k l (rectPlane x))
      else 0
    apply homogeneous_blocks
    exact hNear.mono (fun x hx => two_entries_spin A a (rectPlane x)
      (fun u => hA.2.2.1 u _ hx) (fun u => ha.2.2.1 u _ hx) s t i j k l)
  · intro s t i j k
    change homogeneous r (fun x => sqOne A B a b (pack (s, i)) (pack (t, j)) k (rectPlane x)) =
      if i = j then
        homogeneous r (fun x => sqOne A B a b (pack (s, 0)) (pack (t, 0)) k (rectPlane x))
      else 0
    apply homogeneous_blocks
    refine hNear.mono (fun x hx => ?_)
    rw [oneField_entry, oneField_entry]
    exact (one_field_spin A B a b hW hA ha (rectPlane x) hx k).blocks s t i j
  · intro s t i j
    change homogeneous r (fun x => sqZero A B b (pack (s, i)) (pack (t, j)) (rectPlane x)) =
      if i = j then
        homogeneous r (fun x => sqZero A B b (pack (s, 0)) (pack (t, 0)) (rectPlane x))
      else 0
    apply homogeneous_blocks
    refine hNear.mono (fun x hx => ?_)
    rw [zeroField_entry, zeroField_entry]
    exact (zero_field_spin A B a b hW hA ha (rectPlane x) hx).blocks s t i j

#print axioms pure_jet

end Knot036.Chart
end

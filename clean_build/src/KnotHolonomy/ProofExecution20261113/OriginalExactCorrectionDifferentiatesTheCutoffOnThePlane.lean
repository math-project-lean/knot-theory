import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import LocalPair
import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Function Knot036.Chart
open KnotHolonomy.FullContracts20261013 ASDGeometry
open scoped ContDiff Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalExactCorrectionDifferentiatesTheCutoffOnThePlane

/- On an open set we can take the unrestricted Fréchet derivative.
   The alternation operator is a fixed continuous linear map, so
   differentiating a smooth form preserves smoothness here. -/
private theorem smooth_exterior {k : ℕ}
    {F : Plane → Plane [⋀^Fin k]→L[ℝ] ℂ}
    {U : Set Plane} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (extDeriv F) U := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ Plane ℂ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  change ContDiffOn ℝ ∞ (L ∘ fderiv ℝ F) U
  exact L.contDiff.comp_contDiffOn hd

/- Apply the scalar product rule before specializing the arity.
   The sign here acts on the complex target by integer multiplication,
   and this action commutes with real scalar multiplication. -/
private theorem product_at_slots {k : ℕ}
    {l : Plane → ℝ} {F : Plane → Plane [⋀^Fin k]→L[ℝ] ℂ}
    {x : Plane} (hl : DifferentiableAt ℝ l x) (hF : DifferentiableAt ℝ F x)
    (v : Fin (k + 1) → Plane) :
    extDeriv (fun y => l y • F y) x v =
      l x • extDeriv F x v +
        ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
          (fderiv ℝ l x (v i) • F x (i.removeNth v)) := by
  have hp : DifferentiableAt ℝ (l • F) x := hl.smul hF
  change extDeriv (l • F) x v = _
  rw [extDeriv_apply hp, extDeriv_apply hF, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_continuousAlternatingMap_apply_const_apply hp,
    fderiv_continuousAlternatingMap_apply_const_apply hF,
    fderiv_smul hl hF, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply]
  change (-1 : ℤ) ^ i.val •
    (l x • (fderiv ℝ F x (v i)) (i.removeNth v) +
      fderiv ℝ l x (v i) • F x (i.removeNth v)) = _
  rw [smul_add, smul_comm ((-1 : ℤ) ^ i.val) (l x)]

/- The two omissions leave the opposite entries. In the correction
   d(l B) this gives a positive term on the first slot and a negative
   one on the second. The remaining l dB cancels pointwise. -/
private theorem correction_at_pair
    {l : Plane → ℝ} {B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ}
    {x : Plane} (hl : DifferentiableAt ℝ l x) (hB : DifferentiableAt ℝ B x)
    (Z : Plane [⋀^Fin 2]→L[ℝ] ℂ) (u v : Plane) :
    (l x • (Z - extDeriv B x) + extDeriv (fun y => l y • B y) x) ![u,v] =
      l x • Z ![u,v] + fderiv ℝ l x u • B x ![v] -
        fderiv ℝ l x v • B x ![u] := by
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  have correction :
      extDeriv (fun y => l y • B y) x ![u,v] =
        l x • extDeriv B x ![u,v] +
          (fderiv ℝ l x u • B x ![v] - fderiv ℝ l x v • B x ![u]) := by
    rw [product_at_slots hl hB, Fin.sum_univ_two, h₀, h₁]
    change _ + ((-1 : ℤ) ^ 0 • (fderiv ℝ l x u • B x ![v]) +
      (-1 : ℤ) ^ 1 • (fderiv ℝ l x v • B x ![u])) = _
    simp only [pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  change l x • (Z ![u,v] - extDeriv B x ![u,v]) +
    extDeriv (fun y => l y • B y) x ![u,v] = _
  rw [correction, smul_sub]
  abel

/- Restore cyclic order in the middle summand by one transposition.
   This is the sign convention for a two-form evaluated on the
   ordered inputs (u,v,w), without an extra factorial. -/
private theorem product_at_triple
    {l : Plane → ℝ} {F : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ}
    {x : Plane} (hl : DifferentiableAt ℝ l x) (hF : DifferentiableAt ℝ F x)
    (u v w : Plane) :
    extDeriv (fun y => l y • F y) x ![u,v,w] =
      l x • extDeriv F x ![u,v,w] +
        fderiv ℝ l x u • F x ![v,w] +
        fderiv ℝ l x v • F x ![w,u] +
        fderiv ℝ l x w • F x ![u,v] := by
  have h₀ : (0 : Fin 3).removeNth ![u,v,w] = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have sw : (![w,u] : Fin 2 → Plane) ∘ Equiv.swap 0 1 = ![u,w] := by
    funext i
    fin_cases i <;> rfl
  have alt : F x ![u,w] = -F x ![w,u] := by
    rw [← sw]
    exact (F x).map_swap (v := ![w,u]) (i := 0) (j := 1) (by decide)
  rw [product_at_slots hl hF, Fin.sum_univ_three, h₀, h₁, h₂, alt]
  change _ + ((-1 : ℤ) ^ 0 • (fderiv ℝ l x u • F x ![v,w]) +
    (-1 : ℤ) ^ 1 • (fderiv ℝ l x v • -F x ![w,u]) +
    (-1 : ℤ) ^ 2 • (fderiv ℝ l x w • F x ![u,v])) = _
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_smul, smul_neg,
    neg_neg, add_assoc]

/-- The cutoff with its exact correction is smooth on the given open
set. Its derivative only involves the first derivatives of the data.
The two constant germs preserve respectively the zero form and Z,
with the same assertion for their exterior derivatives. -/
theorem exact_correction_differentiates_the_cutoff_on_the_plane :
  ∀ (U : Set Plane), IsOpen U →
    ∀ (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
      (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ Z U → ContDiffOn ℝ ∞ B U →
    let α := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    ContDiffOn ℝ ∞ α U ∧
    ∀ x ∈ U,
      (∀ u v : Plane, α x ![u,v] =
        l x • Z x ![u,v] + fderiv ℝ l x u • B x ![v] -
          fderiv ℝ l x v • B x ![u]) ∧
      (∀ f : Fin 4 → Plane, ∀ j : Fin 6,
        let u := f (ASDGeometry.pairFirst j)
        let v := f (ASDGeometry.pairSecond j)
        α x ![u,v] = l x • Z x ![u,v] +
          fderiv ℝ l x u • B x ![v] - fderiv ℝ l x v • B x ![u]) ∧
      (∀ u v w : Plane, extDeriv α x ![u,v,w] =
        l x • extDeriv Z x ![u,v,w] +
          fderiv ℝ l x u • (Z x - extDeriv B x) ![v,w] +
          fderiv ℝ l x v • (Z x - extDeriv B x) ![w,u] +
          fderiv ℝ l x w • (Z x - extDeriv B x) ![u,v]) ∧
      (l =ᶠ[𝓝 x] (fun _ => 0) →
        α =ᶠ[𝓝 x] (fun _ => 0) ∧ extDeriv α =ᶠ[𝓝 x] (fun _ => 0)) ∧
      (l =ᶠ[𝓝 x] (fun _ => 1) →
        α =ᶠ[𝓝 x] Z ∧ extDeriv α =ᶠ[𝓝 x] extDeriv Z) := by
  intro U hU l Z B hl hZ hB α
  let R := fun y => Z y - extDeriv B y
  let P := fun y => l y • B y
  let Q := fun y => l y • R y
  have hDB : ContDiffOn ℝ ∞ (extDeriv B) U :=
    smooth_exterior hU hB
  have hR : ContDiffOn ℝ ∞ R U := hZ.sub hDB
  have hP : ContDiffOn ℝ ∞ P U := hl.smul hB
  have hQ : ContDiffOn ℝ ∞ Q U := hl.smul hR
  have hDP : ContDiffOn ℝ ∞ (extDeriv P) U :=
    smooth_exterior hU hP
  refine ⟨hQ.add hDP, ?_⟩
  intro x hx
  have hUx := hU.mem_nhds hx
  have hlx : DifferentiableAt ℝ l x :=
    (hl.contDiffAt hUx).differentiableAt (by simp)
  have hBx : DifferentiableAt ℝ B x :=
    (hB.contDiffAt hUx).differentiableAt (by simp)
  have hRx : DifferentiableAt ℝ R x :=
    (hR.contDiffAt hUx).differentiableAt (by simp)
  have hDBx : DifferentiableAt ℝ (extDeriv B) x :=
    (hDB.contDiffAt hUx).differentiableAt (by simp)
  have hQx : DifferentiableAt ℝ Q x :=
    (hQ.contDiffAt hUx).differentiableAt (by simp)
  have hDPx : DifferentiableAt ℝ (extDeriv P) x :=
    (hDP.contDiffAt hUx).differentiableAt (by simp)
  have ddB : extDeriv (extDeriv B) x = 0 :=
    extDeriv_extDeriv_apply (hB.contDiffAt hUx) (by simp)
  have ddP : extDeriv (extDeriv P) x = 0 :=
    extDeriv_extDeriv_apply (hP.contDiffAt hUx) (by simp)
  -- Apply d to the identity R + dB = Z at x. This avoids any
  -- assumptions about differentiability beyond the open set.
  have hsum : R + extDeriv B = Z := by
    funext y
    exact sub_add_cancel (Z y) (extDeriv B y)
  have dR : extDeriv R x = extDeriv Z x := by
    calc
      extDeriv R x = extDeriv R x + extDeriv (extDeriv B) x := by
        rw [ddB, add_zero]
      _ = extDeriv (R + extDeriv B) x := (extDeriv_add hRx hDBx).symm
      _ = extDeriv Z x := by rw [hsum]
  have dα : extDeriv α x = extDeriv Q x := by
    change extDeriv (Q + extDeriv P) x = _
    rw [extDeriv_add hQx hDPx, ddP, add_zero]
  have pair (u v : Plane) :
      α x ![u,v] = l x • Z x ![u,v] +
        fderiv ℝ l x u • B x ![v] - fderiv ℝ l x v • B x ![u] :=
    correction_at_pair hlx hBx (Z x) u v
  have triple (u v w : Plane) :
      extDeriv α x ![u,v,w] =
        l x • extDeriv Z x ![u,v,w] +
          fderiv ℝ l x u • R x ![v,w] +
          fderiv ℝ l x v • R x ![w,u] +
          fderiv ℝ l x w • R x ![u,v] := by
    rw [dα, ← dR]
    exact product_at_triple hlx hRx u v w
  -- The same calculation applies to all constant germs. Keeping
  -- this identity as an equality of forms lets d act on the germ.
  have stable (c : ℝ) (hc : l =ᶠ[𝓝 x] (fun _ => c)) :
      α =ᶠ[𝓝 x] (c • Z) ∧ extDeriv α =ᶠ[𝓝 x] (c • extDeriv Z) := by
    have hp : P =ᶠ[𝓝 x] (c • B) := by
      filter_upwards [hc] with y hy
      change l y • B y = c • B y
      rw [hy]
    have ha : α =ᶠ[𝓝 x] (c • Z) := by
      filter_upwards [hc, hp.extDeriv] with y hy hdy
      change l y • (Z y - extDeriv B y) + extDeriv P y = c • Z y
      rw [hy, hdy, extDeriv_smul, smul_sub, sub_add_cancel]
    refine ⟨ha, ?_⟩
    filter_upwards [ha.extDeriv] with y hy
    exact hy.trans (extDeriv_smul c Z)
  refine ⟨pair, ?_, triple, ?_, ?_⟩
  · intro f j
    exact pair (f (ASDGeometry.pairFirst j)) (f (ASDGeometry.pairSecond j))
  · intro h
    obtain ⟨ha, hd⟩ := stable 0 h
    constructor
    · filter_upwards [ha] with y hy
      exact hy.trans (zero_smul ℝ (Z y))
    · filter_upwards [hd] with y hy
      exact hy.trans (zero_smul ℝ (extDeriv Z y))
  · intro h
    obtain ⟨ha, hd⟩ := stable 1 h
    rw [one_smul] at ha hd
    exact ⟨ha, hd⟩

private theorem checkedExpected :
  ∀ (U : Set Plane), IsOpen U →
    ∀ (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
      (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ),
    ContDiffOn ℝ ∞ l U → ContDiffOn ℝ ∞ Z U → ContDiffOn ℝ ∞ B U →
    let α := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
    ContDiffOn ℝ ∞ α U ∧
    ∀ x ∈ U,
      (∀ u v : Plane, α x ![u,v] =
        l x • Z x ![u,v] + fderiv ℝ l x u • B x ![v] -
          fderiv ℝ l x v • B x ![u]) ∧
      (∀ f : Fin 4 → Plane, ∀ j : Fin 6,
        let u := f (ASDGeometry.pairFirst j)
        let v := f (ASDGeometry.pairSecond j)
        α x ![u,v] = l x • Z x ![u,v] +
          fderiv ℝ l x u • B x ![v] - fderiv ℝ l x v • B x ![u]) ∧
      (∀ u v w : Plane, extDeriv α x ![u,v,w] =
        l x • extDeriv Z x ![u,v,w] +
          fderiv ℝ l x u • (Z x - extDeriv B x) ![v,w] +
          fderiv ℝ l x v • (Z x - extDeriv B x) ![w,u] +
          fderiv ℝ l x w • (Z x - extDeriv B x) ![u,v]) ∧
      (l =ᶠ[𝓝 x] (fun _ => 0) →
        α =ᶠ[𝓝 x] (fun _ => 0) ∧ extDeriv α =ᶠ[𝓝 x] (fun _ => 0)) ∧
      (l =ᶠ[𝓝 x] (fun _ => 1) →
        α =ᶠ[𝓝 x] Z ∧ extDeriv α =ᶠ[𝓝 x] extDeriv Z) := exact_correction_differentiates_the_cutoff_on_the_plane

end KnotHolonomy.ProofExecution20261113.OriginalExactCorrectionDifferentiatesTheCutoffOnThePlane

import DampedRows036
import TurnEnvelope036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A : FirstMatrix} {B : ZeroMatrix} {α : ℝ} {δ : TangentMat}
  {C D : FibreConn} {H Z : ZeroMatrix} {σ τ : Fin 4 → FlatOp}

theorem uniform_pair (r : GaussianAtlas U R b A B)
    (hc : ContDiffOn ℝ ∞ C U) (hd : ContDiffOn ℝ ∞ D U)
    (hh : ContDiffOn ℝ ∞ H U) (hz : ContDiffOn ℝ ∞ Z U)
    (hp : deckParallel U δ C H) (hq : deckParallel U δ D Z)
    (ht : ∀ z ∈ U, twinRows α R C D σ τ (packedRows r.p) (packedRows r.q) z) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ y n : Plane, δ y = y →
      (y ∈ U → deckTrace H y = deckTrace Z y) →
      ∀ h ∈ Ioc (0:ℝ) 1, ray036 y n h ∈ tsupport b →
        let z := ray036 y n h
        let s := δ n - n
        let u := (R z).symm s
        |gauss4 u * pairedTurn R H Z (packedRows r.p) (packedRows r.q) s h z| ≤
          B₀ * (1+‖n‖)^3 * attenuate u := by
  let K := tsupport b
  have hk : IsCompact K := r.win.support
  have hu := r.win.domain
  have hs : K ⊆ U := r.win.inV.trans r.win.inU
  let J := ‖δ‖ + 1
  have hj : 0 < J := by unfold J; positivity
  obtain ⟨ε,hε,B₁,h₁,H₁⟩ := travel_bounds H C K U hk hu hs hh hc J hj
  obtain ⟨ρ,hρ,B₂,h₂,H₂⟩ := travel_bounds Z D K U hk hu hs hz hd J hj
  obtain ⟨M,hM,hP⟩ := damped_rows hk R C H r.p α J hj (hc.continuousOn.mono hs)
    (hh.continuousOn.mono hs) (fun k j i => (r.p_continuous k j i).mono r.win.inV)
  obtain ⟨N,hN,hQ⟩ := damped_rows hk R D Z r.q α J hj (hd.continuousOn.mono hs)
    (hz.continuousOn.mono hs) (fun k j i => (r.q_continuous k j i).mono r.win.inV)
  let a := min ε ρ
  have ha : 0 < a := lt_min hε hρ
  let L := coneBound α B₁ M + coneBound α B₂ N
  let T := (6*M/a^2)+(6*N/a^2)
  have hL : 0 < L := add_pos (coneBound_pos α _ _ h₁ hM) (coneBound_pos α _ _ h₂ hN)
  refine ⟨max L T, hL.trans_le (le_max_left _ _), ?_⟩
  intro y n hy htrace h htime hkz
  let z := ray036 y n h
  let s := δ n - n
  let u := (R z).symm s
  have hG : 0 < attenuate u := Real.exp_pos _
  have hsn : ‖s‖ ≤ J * ‖n‖ := by
    calc
      _ ≤ ‖δ n‖ + ‖n‖ := norm_sub_le _ _
      _ ≤ ‖δ‖ * ‖n‖ + ‖n‖ := add_le_add_left (δ.le_opNorm n) _
      _ = _ := by unfold J; ring
  have hp' := hP z hkz n s hsn
  have hq' := hQ z hkz n s hsn
  have hbig (x : ℝ) (hx : x ≤ max L T) :
      x * (1+‖n‖)^3 * attenuate u ≤ max L T * (1+‖n‖)^3 * attenuate u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) hG.le
  by_cases hnear : h * ‖n‖ < a
  · obtain ⟨hU,he⟩ := H₁ y n (δ n) h htime.1 (hnear.trans_le (min_le_left _ _)) hkz hsn
    obtain ⟨_,hf⟩ := H₂ y n (δ n) h htime.1 (hnear.trans_le (min_le_right _ _)) hkz hsn
    have htw := ht z (hs hkz)
    have hsub := subtract_near (n := n) (m := δ n) h htw (htrace hU)
    obtain ⟨p,q,hp₀,hq₀⟩ := htw
    have e₁ := near_envelope (y := y) (n := n) (m := δ n) (P := packedRows r.p) (C := C) (H := H) (R := R) (α := α) (σ := σ) (τ := τ) B₁ M h₁ hM h htime ⟨p,q,hp₀⟩
      (he (triangle_of_linear hu δ H C y n hU hy hp)) hp'
    have e₂ := near_envelope (y := y) (n := n) (m := δ n) (P := packedRows r.q) (C := D) (H := Z) (R := R) (α := α) (σ := τ) (τ := σ) B₂ N h₂ hN h htime ⟨p,q,hq₀⟩
      (hf (triangle_of_linear hu δ Z D y n hU hy hq)) hq'
    dsimp only at hsub ⊢
    rw [hsub]
    refine (abs_sub _ _).trans ((add_le_add e₁ e₂).trans ?_)
    rw [← add_mul,← add_mul]
    exact hbig L (le_max_left _ _)
  · have e₁ := far_envelope (n := n) (m := δ n) (y := y) (P := packedRows r.p)
      (R := R) (H := H) M a hM ha h htime (le_of_not_gt hnear) hp'.2
    have e₂ := far_envelope (n := n) (m := δ n) (y := y) (P := packedRows r.q)
      (R := R) (H := Z) N a hN ha h htime (le_of_not_gt hnear) hq'.2
    dsimp only at e₁ e₂ ⊢
    rw [pairedTurn,← mul_div_assoc,mul_sub,sub_div]
    refine (abs_sub _ _).trans ((add_le_add e₁ e₂).trans ?_)
    rw [← add_mul,← add_mul]
    exact hbig T (le_max_right _ _)

#print axioms uniform_pair
end Knot036.Chart
end

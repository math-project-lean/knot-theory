import KnotHolonomy.ProofExecution20261113.OriginalThreeQuaternionTestsAlreadyDetermineTheFourOffAxisFirstRows
import KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalThreeQuaternionTestsAlreadyDetermineTheFourOffAxisFirstRows
  (three_quaternion_tests_already_determine_the_four_off_axis_first_rows)
open private from_quaternion_tests from
  KnotHolonomy.ProofExecution20261113.OriginalThreeQuaternionTestsAlreadyDetermineTheFourOffAxisFirstRows
open OriginalCodimensionTwoSobolevExtension
  (all_finite_native_weak_jets_extend_across_codimension_two)

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFourMovedQuaternionRowsCrossThePhysicalAxisAtOnce

/- Identify the actual deleted plane before changing any of the L² inputs. -/
private theorem axis_geometry
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)) :
    let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
    IsClosed Z ∧ (volume : Measure E4) Z = 0 := by
  intro Z
  let T := EuclideanSpace ℝ (Fin 2)
  let normal : E4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ T ℂ).comp
      (split.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ T ℂ)).toContinuousLinearMap
  refine ⟨isClosed_eq normal.continuous continuous_const, ?_⟩
  let kerN : Submodule ℝ E4 := LinearMap.ker normal.toLinearMap
  have hker : Z = (kerN : Set E4) := rfl
  have hproper : kerN ≠ ⊤ := by
    intro htop
    let x := split.symm (WithLp.toLp 2 ((0 : T), (1 : ℂ)))
    have hx : x ∈ kerN := by rw [htop]; trivial
    have hz : normal x = 0 := hx
    have h1 : normal x = 1 := by
      change (WithLp.ofLp (split (split.symm (WithLp.toLp 2 ((0 : T), (1 : ℂ)))))).2 = 1
      simp
    exact one_ne_zero (h1.symm.trans hz)
  rw [hker]
  exact Measure.addHaar_submodule volume kerN hproper

private theorem unit_density (U : Set E4) :
    ((volume : Measure E4).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))).restrict U =
      volume.restrict U := by
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul]

private def paired (ν : Measure E4) (φ g ψ w : E4 → Quaternion ℝ) : Prop :=
  Integrable (fun x => ⟪φ x, g x⟫_ℝ) ν ∧
  Integrable (fun x => ⟪ψ x, w x⟫_ℝ) ν ∧
  (∫ x, ⟪φ x, g x⟫_ℝ ∂ν) = ∫ x, ⟪ψ x, w x⟫_ℝ ∂ν

/- The native first order operator is evaluation on the chosen unit vector.
   Its adjoint test has no zeroth order term, hence the minus sign. -/
private theorem extend_direction
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    {U : Set E4} (hU : IsOpen U) (hUB : U ⊆ Ball)
    (i : Fin 4) (W g : E4 → Quaternion ℝ)
    (hw : MemLp W 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hdel : ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ {x : E4 | (WithLp.ofLp (split x)).2 = 0} →
      paired (volume.restrict U) φ g (fun x => -D φ i x) W) :
    weakSixLocalDirection U W g i := by
  let V : ℕ → Type := fun _ => Quaternion ℝ
  let A : (j : ℕ) → E4 → (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j :=
    fun _ _ => ContinuousLinearMap.apply ℝ (Quaternion ℝ) (EuclideanSpace.single i (1 : ℝ))
  let B : (j : ℕ) → E4 → V (j + 1) →L[ℝ] V j := fun _ _ => 0
  let w : (j : ℕ) → E4 → V j := fun j => if j = 0 then W else g
  let adj := fun (φ : E4 → Quaternion ℝ) (x : E4) =>
    B 0 x (φ x) - A 0 x (fderiv ℝ φ x)
  have hadj (φ : E4 → Quaternion ℝ) : adj φ = fun x => -D φ i x := by
    funext x
    change (0 : Quaternion ℝ) - D φ i x = -D φ i x
    exact zero_sub _
  have hcoeff : ∀ j : ℕ, j < 1 → ContinuousOn (A j) U ∧ ContinuousOn (B j) U :=
    fun _ _ => ⟨continuousOn_const, continuousOn_const⟩
  have hmem (j : ℕ) : MemLp (w j) 2 (volume.restrict U) := by
    by_cases hj : j = 0
    · simpa only [w, ite_eq_left hj] using hw
    · simpa only [w, ite_eq_right hj] using hg
  have hext := all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
    split U (fun _ => (1 : ℝ)) hU measurable_const continuousOn_const
    (fun _ _ => zero_lt_one) ℝ V A B 1 w hcoeff
    (fun j _ => by
      rw [unit_density U]
      exact hmem j)
    (fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst j
      intro φ hφ hk hs
      rw [unit_density U]
      change paired (volume.restrict U) φ g (adj φ) W
      rw [hadj φ]
      exact hdel φ hφ hk hs)
  apply from_quaternion_tests hUB i hw hg
  intro φ hp hk hs
  have hfull := hext.2.1 0 Nat.zero_lt_one φ hp hk hs
  rw [unit_density U] at hfull
  change paired (volume.restrict U) φ g (adj φ) W at hfull
  rw [hadj φ] at hfull
  exact hfull.2.2

theorem all_four_moved_quaternion_rows_cross_the_physical_axis_at_once :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    let O := U \ Z
    ∀ (B C R : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ) (L : ℝ), 0 ≤ L →
      let ν := (volume : Measure E4).restrict O
      (∀ i, ContinuousOn (B i) O ∧ ContinuousOn (C i) O) →
      (∀ i x, x ∈ O → (B i x).re = 0 ∧ (C i x).re = 0 ∧
        ‖B i x‖ ≤ L ∧ ‖C i x‖ ≤ L) →
      MemLp W 2 ν → (∀ i, MemLp (R i) 2 ν) → (∀ i, ∀ᵐ z ∂ν, ‖R i z‖ ≤ L) →
      let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
      let D := fun i φ x => d i φ x + B i x * φ x - φ x * C i x
      (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) + (∫ x, ⟪W x, D i φ x⟫_ℝ ∂ν) = 0) →
      let g := fun i x => R i x - B i x * W x + W x * C i x
      let ν' := (volume : Measure E4).restrict U
      ν = ν' ∧ MemLp W 2 ν' ∧
      ∀ i, MemLp (g i) 2 ν' ∧ weakSixLocalDirection U W (g i) i ∧
        ∀ᵐ z ∂ν', ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖) := by
  intro split Z U hU hUB O B C R W L hL ν hcont hbc hw hr hbound d cov htest g ν'
  obtain ⟨hclosed, hnull⟩ := axis_geometry split
  have hO : IsOpen O := hU.sdiff hclosed
  have hOB : O ⊆ Ball := fun _ hx => hUB hx.1
  have heq : ν = ν' := Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)
  obtain ⟨hrows, htests, _⟩ :=
    three_quaternion_tests_already_determine_the_four_off_axis_first_rows
      O hO hOB B C R W L hL hcont hbc hw hr hbound htest
  have hWU : MemLp W 2 ν' := heq ▸ hw
  refine ⟨heq, hWU, ?_⟩
  intro i
  have hgi : MemLp (g i) 2 ν ∧ ∀ᵐ z ∂ν, ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖) := hrows i
  rw [heq] at hgi
  refine ⟨hgi.1, extend_direction split hU hUB i W (g i) hWU hgi.1 ?_, hgi.2⟩
  intro φ hp hk hs
  have h : paired ν φ (g i) (fun x => -d i φ x) W := htests i φ hp hk hs
  rw [heq] at h
  exact h

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
  ∀ (U : Set E4), IsOpen U → U ⊆ Ball →
    let O := U \ Z
    ∀ (B C R : Fin 4 → E4 → Quaternion ℝ) (W : E4 → Quaternion ℝ) (L : ℝ), 0 ≤ L →
      let ν := (volume : Measure E4).restrict O
      (∀ i, ContinuousOn (B i) O ∧ ContinuousOn (C i) O) →
      (∀ i x, x ∈ O → (B i x).re = 0 ∧ (C i x).re = 0 ∧
        ‖B i x‖ ≤ L ∧ ‖C i x‖ ≤ L) →
      MemLp W 2 ν → (∀ i, MemLp (R i) 2 ν) → (∀ i, ∀ᵐ z ∂ν, ‖R i z‖ ≤ L) →
      let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
      let D := fun i φ x => d i φ x + B i x * φ x - φ x * C i x
      (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂ν) + (∫ x, ⟪W x, D i φ x⟫_ℝ ∂ν) = 0) →
      let g := fun i x => R i x - B i x * W x + W x * C i x
      let ν' := (volume : Measure E4).restrict U
      ν = ν' ∧ MemLp W 2 ν' ∧
      ∀ i, MemLp (g i) 2 ν' ∧ weakSixLocalDirection U W (g i) i ∧
        ∀ᵐ z ∂ν', ‖g i z‖ ≤ (2 * L) * (1 + ‖W z‖) := all_four_moved_quaternion_rows_cross_the_physical_axis_at_once

end KnotHolonomy.ProofExecution20261113.OriginalAllFourMovedQuaternionRowsCrossThePhysicalAxisAtOnce

import KnotHolonomy.ProofExecution20261113.OriginalOnePerturbedCoulombEnergyControlsEverySignedGradientRow
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalOnePerturbedCoulombEnergyControlsEverySignedGradientRow
open private clm_dx compact_comp_clm smooth_dx_lp from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallSignedPrincipalPerturbationsControlEveryActualComplexRow

private theorem coordinate_energy
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (w : E4 → C4) (hw : MemLp w 2 volume)
    (p : Fin 4 → E4 → ℂ)
    (hp : ∀ k x, p k x = w x (coord.symm k))
    (hint : ∀ k, Integrable (fun x => ‖p k x‖ ^ 2) volume) :
    (∀ x, ‖w x‖ ^ 2 = ∑ k : Fin 4, ‖p k x‖ ^ 2) ∧
    ‖hw.toLp _‖ ^ 2 = ∑ k : Fin 4, ∫ x, ‖p k x‖ ^ 2 := by
  have point (x : E4) : ‖w x‖ ^ 2 = ∑ k : Fin 4, ‖p k x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ = ∑ k : Fin 4, ‖w x (coord.symm k)‖ ^ 2 :=
        (Equiv.sum_comp coord.symm (fun s => ‖w x s‖ ^ 2)).symm
      _ = _ := Finset.sum_congr rfl fun k _ => by rw [hp]
  refine ⟨point, ?_⟩
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (hw.toLp w) (hw.toLp w))]
  rw [← integral_finsetSum _ (fun k _ => hint k)]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx, ← @norm_sq_eq_re_inner ℂ]
  exact point x

private theorem read_principal
    (S : Set E4) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (hrow : ∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i)
    (hsmall : ∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32)
    (f : E4 → C4) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ S) :
    let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
    let parts := fun (i : Fin 4) (x : E4) => f x (coord.symm i)
    let J := fun (j i : Fin 4) (x : E4) => D (parts i) j x
    let P := fun (k : Fin 4) (x : E4) =>
      ∑ j : Fin 4, ∑ i : Fin 4,
        (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x
    (∀ j i x, J j i x = D f j x (coord.symm i)) ∧
    (∀ k j i x, J j i x ≠ 0 → |a k j i x| ≤ 1 / 32) ∧
    (∀ k x, P k x = actualFirstOrder A B f x (coord.symm k)) := by
  intro B parts J P
  have hread (j i : Fin 4) (x : E4) :
      J j i x = D f j x (coord.symm i) :=
    clm_dx (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 × Fin 2 => ℂ) (coord.symm i)) hf j x
  have hzero (x : E4) (hx : x ∉ S) (j : Fin 4) : D f j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hx (hfs (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis j) h)))
  have hJzero (x : E4) (hx : x ∉ S) (j i : Fin 4) : J j i x = 0 := by
    rw [hread, hzero x hx]
    rfl
  refine ⟨hread, ?_, ?_⟩
  · intro k j i x hn
    apply hsmall
    by_contra hx
    exact hn (hJzero x hx j i)
  intro k x
  have hsum : actualFirstOrder A B f x = ∑ j : Fin 4, A j x (D f j x) := by
    simp only [actualFirstOrder, B, zero_apply, add_zero, D]
  rw [hsum]
  let ev := PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 × Fin 2 => ℂ) (coord.symm k)
  change P k x = ev (∑ j : Fin 4, A j x (D f j x))
  rw [map_sum]
  unfold P
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hx : x ∈ S
  · change _ = A j x (D f j x) (coord.symm k)
    rw [hrow j x hx, Equiv.apply_symm_apply]
    symm
    simpa only [Function.comp_apply, hread, Equiv.symm_apply_apply] using
      Equiv.sum_comp coord (fun i : Fin 4 =>
        (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x)
  · simp only [hJzero x hx, smul_zero, Finset.sum_const_zero, hzero x hx, map_zero]

private theorem unit_energy
    (σ : Fin 4 → ℝ) (hσ : ∀ i, |σ i| = 1)
    (parts : Fin 4 → E4 → ℂ)
    (hp : ∀ i, ContDiff ℝ ∞ (parts i) ∧ HasCompactSupport (parts i))
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (w : E4 → C4) (hw : MemLp w 2 volume)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) :
    let J := fun (j i : Fin 4) (x : E4) => D (parts i) j x
    let P := fun (k : Fin 4) (x : E4) =>
      ∑ j : Fin 4, ∑ i : Fin 4,
        (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x
    (∀ k j i x, J j i x ≠ 0 → |a k j i x| ≤ 1 / 32) →
    (∀ k x, P k x = w x (coord.symm k)) →
    (∀ j i, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
    (∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
      4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) := by
  intro J P hsmall hread
  let h (_ : Unit) (k : Fin 4) (x : E4) := w x (coord.symm k)
  let b : Unit → Fin 4 → E4 → ℂ := fun _ _ _ => 0
  have hh (t : Unit) (k : Fin 4) : MemLp (h t k) 2 volume :=
    hw.continuousLinearMap_comp
      (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 × Fin 2 => ℂ) (coord.symm k))
  have hb (t : Unit) (k : Fin 4) : MemLp (b t k) 2 volume := MemLp.zero
  have he (t : Unit) (k : Fin 4) :
      ∀ᵐ x ∂volume, P k x = h t k x + b t k x := by
    apply Eventually.of_forall
    intro x
    change P k x = w x (coord.symm k) + 0
    rw [hread, add_zero]
  have H := one_perturbed_coulomb_energy_controls_every_signed_gradient_row
    Unit σ hσ (fun _ => parts) (fun _ => hp) a h b hh hb (fun _ => hsmall) he
  refine ⟨fun j i => H.2.1 () i j, H.1 (), ?_⟩
  have hQ :
      (∑ _t : Unit, ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
      4 * (∑ _t : Unit, ∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) := H.2.2.1.1
  simpa only [Fintype.sum_unique] using hQ

private theorem assemble_energy
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (f w : E4 → C4) (hw : MemLp w 2 volume)
    (hd : ∀ j, MemLp (D f j) 2 volume)
    (J : Fin 4 → Fin 4 → E4 → ℂ) (P : Fin 4 → E4 → ℂ)
    (hJ : ∀ j i x, J j i x = D f j x (coord.symm i))
    (hP : ∀ k x, P k x = w x (coord.symm k))
    (hiJ : ∀ j i, Integrable (fun x => ‖J j i x‖ ^ 2) volume)
    (hiP : ∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume)
    (hQ : (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
      4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2)) :
    (∀ j x, ‖D f j x‖ ^ 2 = ∑ i : Fin 4, ‖J j i x‖ ^ 2) ∧
    (∀ x, ‖w x‖ ^ 2 = ∑ k : Fin 4, ‖P k x‖ ^ 2) ∧
    (∀ j (hD : MemLp (D f j) 2 volume),
      ‖hD.toLp _‖ ^ 2 = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
    ‖hw.toLp _‖ ^ 2 = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
    (∀ d : ∀ j, MemLp (D f j) 2 volume,
      (∑ j : Fin 4, ‖(d j).toLp _‖ ^ 2) ≤ 4 * ‖hw.toLp _‖ ^ 2) ∧
    ∀ j (hD : MemLp (D f j) 2 volume),
      ‖hD.toLp _‖ ≤ 2 * ‖hw.toLp _‖ := by
  have hdE (j : Fin 4) (h : MemLp (D f j) 2 volume) :=
    coordinate_energy coord (D f j) h (J j) (hJ j) (hiJ j)
  have hwE := coordinate_energy coord w hw P hP hiP
  have total (d : ∀ j, MemLp (D f j) 2 volume) :
      (∑ j : Fin 4, ‖(d j).toLp _‖ ^ 2) ≤ 4 * ‖hw.toLp _‖ ^ 2 := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (hdE j (d j)).2
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2 := Finset.sum_comm
      _ ≤ 4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) := hQ
      _ = _ := by rw [hwE.2]
  refine ⟨fun j => (hdE j (hd j)).1, hwE.1, fun j h => (hdE j h).2,
    hwE.2, total, ?_⟩
  intro j hD
  have hpos : 0 ≤ 2 * ‖hw.toLp w‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg (hD.toLp _)) hpos).mp
  calc
    ‖hD.toLp _‖ ^ 2 ≤ ∑ i : Fin 4, ‖(hd i).toLp _‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖(hd i).toLp _‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ 4 * ‖hw.toLp _‖ ^ 2 := total hd
    _ = (2 * ‖hw.toLp _‖) ^ 2 := by ring

private theorem integrated_energy
    (f w : E4 → C4)
    (J : Fin 4 → Fin 4 → E4 → ℂ) (P : Fin 4 → E4 → ℂ)
    (hpD : ∀ j x, ‖D f j x‖ ^ 2 = ∑ i : Fin 4, ‖J j i x‖ ^ 2)
    (hpG : ∀ x, ‖w x‖ ^ 2 = ∑ k : Fin 4, ‖P k x‖ ^ 2)
    (hiJ : ∀ j i, Integrable (fun x => ‖J j i x‖ ^ 2) volume)
    (hiP : ∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume)
    (hQ : (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
      4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2)) :
    (∀ j, (∫ x, ‖D f j x‖ ^ 2) = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
    (∫ x, ‖w x‖ ^ 2) = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
    (∑ j : Fin 4, ∫ x, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖w x‖ ^ 2) ∧
    ((∀ x, (∑ j : Fin 4, ‖D f j x‖ ^ 2) =
        ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) ∧
      Integrable (fun x => ∑ j : Fin 4, ‖D f j x‖ ^ 2) volume ∧
      (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) =
        (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
      (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖w x‖ ^ 2)) := by
  have hD (j : Fin 4) :
      (∫ x, ‖D f j x‖ ^ 2) = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun i _ => hiJ j i)]
    exact integral_congr_ae (Eventually.of_forall (hpD j))
  have hG : (∫ x, ‖w x‖ ^ 2) = ∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun k _ => hiP k)]
    exact integral_congr_ae (Eventually.of_forall hpG)
  have hpoint (x : E4) : (∑ j : Fin 4, ‖D f j x‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2 := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ‖J j i x‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => hpD j x
      _ = _ := Finset.sum_comm
  have hiD (j : Fin 4) : Integrable (fun x => ‖D f j x‖ ^ 2) volume := by
    have hi : Integrable (fun x => ∑ i : Fin 4, ‖J j i x‖ ^ 2) volume :=
      integrable_finsetSum _ (fun i _ => hiJ j i)
    exact hi.congr (Eventually.of_forall fun x => (hpD j x).symm)
  have htot : Integrable (fun x => ∑ j : Fin 4, ‖D f j x‖ ^ 2) volume :=
    integrable_finsetSum _ (fun j _ => hiD j)
  have hdistrib : (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) =
      ∑ j : Fin 4, ∫ x, ‖D f j x‖ ^ 2 :=
    integral_finsetSum _ (fun j _ => hiD j)
  have heq : (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2 := by
    rw [hdistrib]
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => hD j
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2 := Finset.sum_comm
  have hbound : (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖w x‖ ^ 2) := by
    rw [heq, hG]
    exact hQ
  refine ⟨hD, hG, ?_, hpoint, htot, heq, hbound⟩
  rw [← hdistrib]
  exact hbound

theorem small_signed_principal_perturbations_control_every_actual_complex_row :
    ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
        (σ : Fin 4 → ℝ)
        (A : Fin 4 → E4 → C4 →L[ℂ] C4)
        (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
      IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
      let S := K + Metric.closedBall (0 : E4) ε
      let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) →
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
      ∀ (f : E4 → C4), ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ (hg : MemLp (actualFirstOrder A B f) 2 volume),
      let parts := fun (i : Fin 4) (x : E4) => f x (coord.symm i)
      let J := fun (j i : Fin 4) (x : E4) => D (parts i) j x
      let P := fun (k : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ i : Fin 4,
          (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x
      (∀ j i x, J j i x = D f j x (coord.symm i)) ∧
      (∀ k j i x, J j i x ≠ 0 → |a k j i x| ≤ 1 / 32) ∧
      (∀ k x, P k x = actualFirstOrder A B f x (coord.symm k)) ∧
      (∀ j x, ‖D f j x‖ ^ 2 = ∑ i : Fin 4, ‖J j i x‖ ^ 2) ∧
      (∀ x, ‖actualFirstOrder A B f x‖ ^ 2 = ∑ k : Fin 4, ‖P k x‖ ^ 2) ∧
      (∀ j i, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
      (∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume) ∧
      (∀ j, MemLp (D f j) 2 volume) ∧
      (∀ j (hD : MemLp (D f j) 2 volume),
        ‖hD.toLp _‖ ^ 2 = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
      ‖hg.toLp _‖ ^ 2 = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
        4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∀ j, (∫ x, ‖D f j x‖ ^ 2) = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
      (∫ x, ‖actualFirstOrder A B f x‖ ^ 2) = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∑ j : Fin 4, ∫ x, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖actualFirstOrder A B f x‖ ^ 2) ∧
      ((∀ x, (∑ j : Fin 4, ‖D f j x‖ ^ 2) =
          ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) ∧
        Integrable (fun x => ∑ j : Fin 4, ‖D f j x‖ ^ 2) volume ∧
        (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) =
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
        (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖actualFirstOrder A B f x‖ ^ 2)) ∧
      (∀ hd : ∀ j, MemLp (D f j) 2 volume,
        (∑ j : Fin 4, ‖(hd j).toLp _‖ ^ 2) ≤ 4 * ‖hg.toLp _‖ ^ 2) ∧
      ∀ j (hD : MemLp (D f j) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
  classical
  intro K ε coord σ A a hK _hε hσ S B hrow hsmall f hf hfs hg parts J P
  have hS : IsCompact S := hK.add (isCompact_closedBall _ _)
  have hc : HasCompactSupport f := hS.of_isClosed_subset (isClosed_tsupport f) hfs
  have hd (j : Fin 4) : MemLp (D f j) 2 volume := smooth_dx_lp hf hc j
  have hp (i : Fin 4) : ContDiff ℝ ∞ (parts i) ∧ HasCompactSupport (parts i) := by
    let ev := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 × Fin 2 => ℂ) (coord.symm i)
    exact ⟨ev.contDiff.comp hf, compact_comp_clm ev hc⟩
  obtain ⟨hJ, hactive, hP⟩ :=
    read_principal S coord σ A a hrow hsmall f hf hfs
  obtain ⟨hiJ, hiP, hQ⟩ := unit_energy σ hσ parts hp a
    (actualFirstOrder A B f) hg coord hactive hP
  obtain ⟨hpD, hpG, hD, hG, htotal, hsingle⟩ := assemble_energy coord f
    (actualFirstOrder A B f) hg hd J P hJ hP hiJ hiP hQ
  obtain ⟨hintD, hintG, hintTotal, hfull⟩ := integrated_energy f (actualFirstOrder A B f)
    J P hpD hpG hiJ hiP hQ
  exact ⟨hJ, hactive, hP, hpD, hpG, hiJ, hiP, hd, hD, hG, hQ,
    hintD, hintG, hintTotal, hfull, htotal, hsingle⟩

private theorem checkedExpected :
  ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
        (σ : Fin 4 → ℝ)
        (A : Fin 4 → E4 → C4 →L[ℂ] C4)
        (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
      IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
      let S := K + Metric.closedBall (0 : E4) ε
      let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) →
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
      ∀ (f : E4 → C4), ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ (hg : MemLp (actualFirstOrder A B f) 2 volume),
      let parts := fun (i : Fin 4) (x : E4) => f x (coord.symm i)
      let J := fun (j i : Fin 4) (x : E4) => D (parts i) j x
      let P := fun (k : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ i : Fin 4,
          (flatPrincipal k j i * σ j * σ i + a k j i x) • J j i x
      (∀ j i x, J j i x = D f j x (coord.symm i)) ∧
      (∀ k j i x, J j i x ≠ 0 → |a k j i x| ≤ 1 / 32) ∧
      (∀ k x, P k x = actualFirstOrder A B f x (coord.symm k)) ∧
      (∀ j x, ‖D f j x‖ ^ 2 = ∑ i : Fin 4, ‖J j i x‖ ^ 2) ∧
      (∀ x, ‖actualFirstOrder A B f x‖ ^ 2 = ∑ k : Fin 4, ‖P k x‖ ^ 2) ∧
      (∀ j i, Integrable (fun x => ‖J j i x‖ ^ 2) volume) ∧
      (∀ k, Integrable (fun x => ‖P k x‖ ^ 2) volume) ∧
      (∀ j, MemLp (D f j) 2 volume) ∧
      (∀ j (hD : MemLp (D f j) 2 volume),
        ‖hD.toLp _‖ ^ 2 = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
      ‖hg.toLp _‖ ^ 2 = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ≤
        4 * (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∀ j, (∫ x, ‖D f j x‖ ^ 2) = ∑ i : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
      (∫ x, ‖actualFirstOrder A B f x‖ ^ 2) = (∑ k : Fin 4, ∫ x, ‖P k x‖ ^ 2) ∧
      (∑ j : Fin 4, ∫ x, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖actualFirstOrder A B f x‖ ^ 2) ∧
      ((∀ x, (∑ j : Fin 4, ‖D f j x‖ ^ 2) =
          ∑ i : Fin 4, ∑ j : Fin 4, ‖J j i x‖ ^ 2) ∧
        Integrable (fun x => ∑ j : Fin 4, ‖D f j x‖ ^ 2) volume ∧
        (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) =
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, ‖J j i x‖ ^ 2) ∧
        (∫ x, ∑ j : Fin 4, ‖D f j x‖ ^ 2) ≤ 4 * (∫ x, ‖actualFirstOrder A B f x‖ ^ 2)) ∧
      (∀ hd : ∀ j, MemLp (D f j) 2 volume,
        (∑ j : Fin 4, ‖(hd j).toLp _‖ ^ 2) ≤ 4 * ‖hg.toLp _‖ ^ 2) ∧
      ∀ j (hD : MemLp (D f j) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := small_signed_principal_perturbations_control_every_actual_complex_row

end KnotHolonomy.ProofExecution20261113.OriginalSmallSignedPrincipalPerturbationsControlEveryActualComplexRow

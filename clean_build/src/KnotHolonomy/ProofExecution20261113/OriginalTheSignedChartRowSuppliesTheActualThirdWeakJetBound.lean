import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalTheTwiceDifferentiatedCoulombRowsKeepOneThirdJetBound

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
open OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet
open OriginalTheTwiceDifferentiatedCoulombRowsKeepOneThirdJetBound
open private dx dx_smooth dx_compact from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedChartRowSuppliesTheActualThirdWeakJetBound

-- Take a maximum over a finite family only after bounding each member
-- on the whole space. No common compact support needs to be chosen.
private theorem common_bound {ι : Type} [Fintype ι]
    {F : Type} [NormedAddCommGroup F]
    (f : ι → E4 → F)
    (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i x, ‖f i x‖ ≤ L := by
  classical
  have hb (i : ι) : ∃ b : ℝ, ∀ x, ‖f i x‖ ≤ b :=
    (hc i).exists_bound_of_continuous (hf i)
  choose b h using hb
  have hp (i : ι) : 0 ≤ b i :=
    (norm_nonneg _).trans (h i 0)
  refine ⟨∑ i, b i, Finset.sum_nonneg (fun i _ => hp i), ?_⟩
  intro i x
  exact (h i x).trans
    (Finset.single_le_sum (f := b) (fun j _ => hp j) (Finset.mem_univ i))

-- Both differentiations are applied to the cut-off field itself.
-- In particular the second derivative includes all cut-off terms.
private theorem compact_derivatives
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (hA : ∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ i j x, ‖fderiv ℝ (A i) x (S4StereographicMetric.basis j)‖ ≤ L) ∧
      (∀ i j k x,
        ‖fderiv ℝ (fun y => fderiv ℝ (A i) y (S4StereographicMetric.basis j))
          x (S4StereographicMetric.basis k)‖ ≤ L) := by
  let P (t : Fin 4 × Fin 4) := dx (A t.1) t.2
  have hp (t : Fin 4 × Fin 4) : ContDiff ℝ ∞ (P t) :=
    dx_smooth (hA t.1).1 t.2
  have hpc (t : Fin 4 × Fin 4) : HasCompactSupport (P t) :=
    dx_compact (hA t.1).2 t.2
  let R (t : (Fin 4 × Fin 4) × Fin 4) := dx (P t.1) t.2
  have hr (t : (Fin 4 × Fin 4) × Fin 4) : ContDiff ℝ ∞ (R t) :=
    dx_smooth (hp t.1) t.2
  have hrc (t : (Fin 4 × Fin 4) × Fin 4) : HasCompactSupport (R t) :=
    dx_compact (hpc t.1) t.2
  obtain ⟨L₁, h₁, hP⟩ := common_bound P (fun t => (hp t).continuous) hpc
  obtain ⟨L₂, _, hR⟩ := common_bound R (fun t => (hr t).continuous) hrc
  refine ⟨max L₁ L₂, h₁.trans (le_max_left _ _), ?_, ?_⟩
  · intro i j x
    exact (hP (i, j) x).trans (le_max_left _ _)
  · intro i j k x
    exact (hR ((i, j), k) x).trans (le_max_right _ _)

theorem the_signed_chart_row_supplies_the_actual_third_weak_jet_bound :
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
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4)
      (H : Fin 4 → Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    (∀ j k, Function.support (H j k) ⊆ K ∧ MemLp (H j k) 2 volume ∧
      firstWeakJet (G j) (H j k) k) →
    let T := (eLpNorm g 2 volume).toReal +
      (∑ j, (eLpNorm (G j) 2 volume).toReal) +
      ∑ j, ∑ k, (eLpNorm (H j k) 2 volume).toReal
    ∃ (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
      (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧ (eLpNorm (U j) 2 volume).toReal ≤ C₃ * T) ∧
      (∀ j k, Function.support (D j k) ⊆ K ∧ MemLp (D j k) 2 volume ∧
        firstWeakJet (U j) (D j k) k ∧ (eLpNorm (D j k) 2 volume).toReal ≤ C₃ * T) ∧
      ∀ j k l, Function.support (Q j k l) ⊆ K ∧ MemLp (Q j k l) 2 volume ∧
        firstWeakJet (D j k) (Q j k l) l ∧
        (eLpNorm (Q j k l) 2 volume).toReal ≤ C₃ * T := by
  classical
  intro K ε coord σ A a hK hε hσ S B hrow hsmall hA
  obtain ⟨χ, O, _, _, _, _, _, _, _, hAc, _, _, _, hweak, _, _, _, _, hest, _, _⟩ :=
    every_compact_weak_signed_row_has_its_controlled_physical_first_jet
      K ε coord σ A a hK hε hσ hrow hsmall hA
  let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun j x => χ x • A j x
  have hc : ∀ i, ContDiff ℝ ∞ (Ac i) ∧ HasCompactSupport (Ac i) := hAc
  obtain ⟨L, hL, hd, hdd⟩ := compact_derivatives Ac hc
  obtain ⟨C₃, hpos, hthird⟩ :=
    the_twice_differentiated_coulomb_rows_keep_one_third_jet_bound L hL
  have htest : ∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (S4StereographicMetric.basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder Ac B f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
    intro f hf hs i hD hg
    exact hest f hf hs i hD hg
  have hbound := hthird Ac K ε hc hK hε htest hd hdd
  refine ⟨C₃, hpos, ?_⟩
  intro v g G H hvK hgK hv hg hw hG hH
  have hwc : weakFirstOrder Ac B v g := (hweak v g hvK).mp hw
  exact hbound v g G H hvK hgK hv hg hwc hG hH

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
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (v g : E4 → C4) (G : Fin 4 → E4 → C4)
      (H : Fin 4 → Fin 4 → E4 → C4),
    Function.support v ⊆ K → Function.support g ⊆ K →
    MemLp v 2 volume → MemLp g 2 volume →
    weakFirstOrder A (fun _ => 0) v g →
    (∀ j, Function.support (G j) ⊆ K ∧ MemLp (G j) 2 volume ∧
      firstWeakJet g (G j) j) →
    (∀ j k, Function.support (H j k) ⊆ K ∧ MemLp (H j k) 2 volume ∧
      firstWeakJet (G j) (H j k) k) →
    let T := (eLpNorm g 2 volume).toReal +
      (∑ j, (eLpNorm (G j) 2 volume).toReal) +
      ∑ j, ∑ k, (eLpNorm (H j k) 2 volume).toReal
    ∃ (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
      (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
      (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
        firstWeakJet v (U j) j ∧ (eLpNorm (U j) 2 volume).toReal ≤ C₃ * T) ∧
      (∀ j k, Function.support (D j k) ⊆ K ∧ MemLp (D j k) 2 volume ∧
        firstWeakJet (U j) (D j k) k ∧ (eLpNorm (D j k) 2 volume).toReal ≤ C₃ * T) ∧
      ∀ j k l, Function.support (Q j k l) ⊆ K ∧ MemLp (Q j k l) 2 volume ∧
        firstWeakJet (D j k) (Q j k l) l ∧
        (eLpNorm (Q j k l) 2 volume).toReal ≤ C₃ * T := the_signed_chart_row_supplies_the_actual_third_weak_jet_bound

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedChartRowSuppliesTheActualThirdWeakJetBound

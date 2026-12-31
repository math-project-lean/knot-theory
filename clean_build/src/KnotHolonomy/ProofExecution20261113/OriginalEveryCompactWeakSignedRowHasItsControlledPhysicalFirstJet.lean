import KnotHolonomy.ProofExecution20261113.OriginalSmallSignedPrincipalPerturbationsControlEveryActualComplexRow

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
open OriginalSmallSignedPrincipalPerturbationsControlEveryActualComplexRow
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (the_same_principal_row_has_its_actual_compact_buffer
   the_same_compact_weak_field_has_its_actual_first_jet)
open private literal_jet_on_buffer firstWeakJet_congr from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet

private theorem choose_cutoff
    (K : Set E4) (ε : ℝ) (hK : IsCompact K) (hε : 0 < ε) :
    let S := K + Metric.closedBall (0 : E4) ε
    ∃ (χ : E4 → ℝ) (O : Set E4),
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    IsOpen O ∧ K ⊆ S ∧ S ⊆ O ∧ EqOn χ 1 O ∧
    (∀ x ∈ S, χ x = 1) := by
  intro S
  have hS : IsCompact S := hK.add (isCompact_closedBall _ _)
  have hKS : K ⊆ S := by
    intro x hx
    exact Set.mem_add.mpr ⟨x, hx, 0, by simpa using hε.le, add_zero x⟩
  obtain ⟨R, hR, hSR⟩ := hS.isBounded.subset_ball_lt 0 (0 : E4)
  let χ : ContDiffBump (0 : E4) := ⟨R, R + 1, hR, lt_add_one R⟩
  let O := Metric.ball (0 : E4) R
  have hone : EqOn (χ : E4 → ℝ) 1 O :=
    fun _ hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  exact ⟨χ, O, χ.contDiff, χ.hasCompactSupport, Metric.isOpen_ball,
    hKS, hSR, hone, fun _ hx => hone (hSR hx)⟩

private theorem compact_rows
    (K S O : Set E4) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (hrow : ∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hO : IsOpen O) (hKS : K ⊆ S) (hSO : S ⊆ O) (hone : EqOn χ 1 O) :
    let B : E4 → C4 →L[ℂ] C4 := fun _ => 0
    let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun j x => χ x • A j x
    (∀ j, ContDiff ℝ ∞ (Ac j) ∧ HasCompactSupport (Ac j)) ∧
    ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
    (∀ j, EqOn (A j) (Ac j) O) ∧
    (∀ (v g : E4 → C4), Function.support v ⊆ K →
      (weakFirstOrder A B v g ↔ weakFirstOrder Ac B v g)) ∧
    (∀ f : E4 → C4, EqOn (actualFirstOrder A B f) (actualFirstOrder Ac B f) O) ∧
    (∀ f : E4 → C4, tsupport f ⊆ S →
      actualFirstOrder A B f = actualFirstOrder Ac B f) ∧
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      Ac j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) := by
  intro B Ac
  have hB : (fun x => χ x • B x) = B := by
    funext x
    change χ x • (0 : C4 →L[ℂ] C4) = 0
    exact smul_zero (M := ℝ) (A := C4 →L[ℂ] C4) (χ x)
  have hbuf := the_same_principal_row_has_its_actual_compact_buffer
    A B χ O K hA contDiff_const hχ hc hO (hKS.trans hSO) hone
  dsimp only at hbuf
  rw [hB] at hbuf
  obtain ⟨hAc, hsB, hcB, hweak, hfield⟩ := hbuf
  have heq (j : Fin 4) : EqOn (A j) (Ac j) O := by
    intro x hx
    change A j x = χ x • A j x
    rw [show χ x = 1 from hone hx, one_smul]
  refine ⟨hAc, hsB, hcB, heq, hweak, hfield, ?_, ?_⟩
  · intro f hfs
    funext x
    by_cases hx : x ∈ O
    · exact hfield f hx
    have hzero (j : Fin 4) : D f j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h =>
        hx (hSO (hfs (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis j) h))))
    change (∑ j : Fin 4, A j x (D f j x)) + B x (f x) =
      (∑ j : Fin 4, Ac j x (D f j x)) + B x (f x)
    simp only [hzero, map_zero]
  · intro j x hx u s
    rw [← heq j (hSO hx)]
    exact hrow j x hx u s

private theorem smooth_estimates :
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
    ∀ Ac : Fin 4 → E4 → C4 →L[ℂ] C4,
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      Ac j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ f : E4 → C4, tsupport f ⊆ S →
      actualFirstOrder A B f = actualFirstOrder Ac B f) →
    (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ i (hD : MemLp (D f i) 2 volume)
        (hg : MemLp (actualFirstOrder Ac B f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) ∧
    (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ i (hD : MemLp (D f i) 2 volume)
        (hg : MemLp (actualFirstOrder A B f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) := by
  intro K ε coord σ A a hK hε hσ S B _hrow hsmall Ac hcRow hagree
  have hest : ∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
      ∀ i (hD : MemLp (D f i) 2 volume)
        (hg : MemLp (actualFirstOrder Ac B f) 2 volume),
        ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
    intro f hf hfs i hD hg
    have e := small_signed_principal_perturbations_control_every_actual_complex_row
      K ε coord σ Ac a hK hε hσ hcRow hsmall f hf hfs hg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsingle⟩ := e
    exact hsingle i hD
  refine ⟨hest, ?_⟩
  intro f hf hfs i hD
  rw [hagree f hfs]
  exact hest f hf hfs i hD

private theorem supported_representatives
    (K : Set E4) (hK : IsCompact K) (v g : E4 → C4)
    (J : Fin 4 → Lp C4 2 (volume : Measure E4))
    (hJ : ∀ i, firstWeakJet v (J i) i)
    (hbound : ∀ i (hg : MemLp g 2 volume), ‖J i‖ ≤ 2 * ‖hg.toLp _‖)
    (hJK : ∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) :
    ∃ U : Fin 4 → E4 → C4,
    (∀ i, U i = K.indicator (J i : E4 → C4)) ∧
    (∀ i, Function.support (U i) ⊆ K) ∧
    (∀ i, tsupport (U i) ⊆ K) ∧
    (∀ i, MemLp (U i) 2 volume) ∧
    (∀ i, (J i : E4 → C4) =ᵐ[volume] U i) ∧
    (∀ i, firstWeakJet v (U i) i) ∧
    (∀ i (hu : MemLp (U i) 2 volume), hu.toLp _ = J i) ∧
    (∀ i (hu : MemLp (U i) 2 volume), ‖hu.toLp _‖ = ‖J i‖) ∧
    ∀ i (hu : MemLp (U i) 2 volume) (hg : MemLp g 2 volume),
      ‖hu.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
  classical
  let U (i : Fin 4) := K.indicator (J i : E4 → C4)
  have hrep (i : Fin 4) := literal_jet_on_buffer hK (J i) (hJK i)
  have huK (i : Fin 4) : Function.support (U i) ⊆ K := (hrep i).2.1
  have htK (i : Fin 4) : tsupport (U i) ⊆ K :=
    closure_minimal (huK i) hK.isClosed
  have hu (i : Fin 4) : MemLp (U i) 2 volume := (hrep i).1
  have hae (i : Fin 4) : (J i : E4 → C4) =ᵐ[volume] U i := (hrep i).2.2
  have hjet (i : Fin 4) : firstWeakJet v (U i) i :=
    firstWeakJet_congr (hJ i) EventuallyEq.rfl (hae i)
  have hclass (i : Fin 4) (hi : MemLp (U i) 2 volume) : hi.toLp _ = J i :=
    Lp.ext (hi.coeFn_toLp.trans (hae i).symm)
  have hnorm (i : Fin 4) (hi : MemLp (U i) 2 volume) :
      ‖hi.toLp _‖ = ‖J i‖ := by
    rw [hclass i hi]
  refine ⟨U, fun _ => rfl, huK, htK, hu, hae, hjet, hclass, hnorm, ?_⟩
  intro i hi hg
  rw [hnorm i hi]
  exact hbound i hg

theorem every_compact_weak_signed_row_has_its_controlled_physical_first_jet :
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
      ∃ (χ : E4 → ℝ) (O : Set E4),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      IsOpen O ∧ K ⊆ S ∧ S ⊆ O ∧ EqOn χ 1 O ∧
      (∀ x ∈ S, χ x = 1) ∧
      let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun j x => χ x • A j x
      (∀ j, ContDiff ℝ ∞ (Ac j) ∧ HasCompactSupport (Ac j)) ∧
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ j, EqOn (A j) (Ac j) O) ∧
      (∀ (v g : E4 → C4), Function.support v ⊆ K →
        (weakFirstOrder A B v g ↔ weakFirstOrder Ac B v g)) ∧
      (∀ f : E4 → C4, EqOn (actualFirstOrder A B f) (actualFirstOrder Ac B f) O) ∧
      (∀ f : E4 → C4, tsupport f ⊆ S →
        actualFirstOrder A B f = actualFirstOrder Ac B f) ∧
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        Ac j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) ∧
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) ∧
      (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
        ∀ i (hD : MemLp (D f i) 2 volume)
          (hg : MemLp (actualFirstOrder Ac B f) 2 volume),
          ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) ∧
      (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
        ∀ i (hD : MemLp (D f i) 2 volume)
          (hg : MemLp (actualFirstOrder A B f) 2 volume),
          ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) ∧
      ∀ v g : E4 → C4,
        Function.support v ⊆ K → Function.support g ⊆ K →
        MemLp v 2 volume → MemLp g 2 volume → weakFirstOrder A B v g →
        weakFirstOrder Ac B v g ∧
        ∃ (J : Fin 4 → Lp C4 2 (volume : Measure E4)) (U : Fin 4 → E4 → C4),
        (∀ i, firstWeakJet v (J i) i) ∧
        (∀ i (hg : MemLp g 2 volume), ‖J i‖ ≤ 2 * ‖hg.toLp _‖) ∧
        (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
        (∀ i, U i = K.indicator (J i : E4 → C4)) ∧
        (∀ i, Function.support (U i) ⊆ K) ∧
        (∀ i, tsupport (U i) ⊆ K) ∧
        (∀ i, MemLp (U i) 2 volume) ∧
        (∀ i, (J i : E4 → C4) =ᵐ[volume] U i) ∧
        (∀ i, firstWeakJet v (U i) i) ∧
        (∀ i (hu : MemLp (U i) 2 volume), hu.toLp _ = J i) ∧
        (∀ i (hu : MemLp (U i) 2 volume), ‖hu.toLp _‖ = ‖J i‖) ∧
        ∀ i (hu : MemLp (U i) 2 volume) (hg : MemLp g 2 volume),
          ‖hu.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := by
  classical
  intro K ε coord σ A a hK hε hσ S B hrow hsmall hA
  obtain ⟨χ, O, hχ, hc, hO, hKS, hSO, hone, hχS⟩ := choose_cutoff K ε hK hε
  let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun j x => χ x • A j x
  obtain ⟨hAc, hsB, hcB, heq, hweak, hfield, hagree, hcRow⟩ :=
    compact_rows K S O coord σ A a hrow hA χ hχ hc hO hKS hSO hone
  obtain ⟨hest, hestA⟩ := smooth_estimates K ε coord σ A a
    hK hε hσ hrow hsmall Ac hcRow hagree
  refine ⟨χ, O, hχ, hc, hO, hKS, hSO, hone, hχS, hAc, hsB, hcB, heq, hweak,
    hfield, hagree, hcRow, hsmall, hest, hestA, ?_⟩
  intro v g hvK hgK hv hg hw
  have hwc : weakFirstOrder Ac B v g := (hweak v g hvK).mp hw
  obtain ⟨J, hJ, hbound, hJK⟩ :=
    the_same_compact_weak_field_has_its_actual_first_jet
      Ac B K v g 2 ε hAc hsB hcB hK hvK hgK hv hg hwc (by norm_num) hε hest
  obtain ⟨U, hU⟩ := supported_representatives K hK v g J hJ hbound hJK
  exact ⟨hwc, J, U, hJ, hbound, hJK, hU⟩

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
      ∃ (χ : E4 → ℝ) (O : Set E4),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      IsOpen O ∧ K ⊆ S ∧ S ⊆ O ∧ EqOn χ 1 O ∧
      (∀ x ∈ S, χ x = 1) ∧
      let Ac : Fin 4 → E4 → C4 →L[ℂ] C4 := fun j x => χ x • A j x
      (∀ j, ContDiff ℝ ∞ (Ac j) ∧ HasCompactSupport (Ac j)) ∧
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ j, EqOn (A j) (Ac j) O) ∧
      (∀ (v g : E4 → C4), Function.support v ⊆ K →
        (weakFirstOrder A B v g ↔ weakFirstOrder Ac B v g)) ∧
      (∀ f : E4 → C4, EqOn (actualFirstOrder A B f) (actualFirstOrder Ac B f) O) ∧
      (∀ f : E4 → C4, tsupport f ⊆ S →
        actualFirstOrder A B f = actualFirstOrder Ac B f) ∧
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        Ac j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) ∧
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) ∧
      (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
        ∀ i (hD : MemLp (D f i) 2 volume)
          (hg : MemLp (actualFirstOrder Ac B f) 2 volume),
          ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) ∧
      (∀ f : E4 → C4, ContDiff ℝ ∞ f → tsupport f ⊆ S →
        ∀ i (hD : MemLp (D f i) 2 volume)
          (hg : MemLp (actualFirstOrder A B f) 2 volume),
          ‖hD.toLp _‖ ≤ 2 * ‖hg.toLp _‖) ∧
      ∀ v g : E4 → C4,
        Function.support v ⊆ K → Function.support g ⊆ K →
        MemLp v 2 volume → MemLp g 2 volume → weakFirstOrder A B v g →
        weakFirstOrder Ac B v g ∧
        ∃ (J : Fin 4 → Lp C4 2 (volume : Measure E4)) (U : Fin 4 → E4 → C4),
        (∀ i, firstWeakJet v (J i) i) ∧
        (∀ i (hg : MemLp g 2 volume), ‖J i‖ ≤ 2 * ‖hg.toLp _‖) ∧
        (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
        (∀ i, U i = K.indicator (J i : E4 → C4)) ∧
        (∀ i, Function.support (U i) ⊆ K) ∧
        (∀ i, tsupport (U i) ⊆ K) ∧
        (∀ i, MemLp (U i) 2 volume) ∧
        (∀ i, (J i : E4 → C4) =ᵐ[volume] U i) ∧
        (∀ i, firstWeakJet v (U i) i) ∧
        (∀ i (hu : MemLp (U i) 2 volume), hu.toLp _ = J i) ∧
        (∀ i (hu : MemLp (U i) 2 volume), ‖hu.toLp _‖ = ‖J i‖) ∧
        ∀ i (hu : MemLp (U i) 2 volume) (hg : MemLp g 2 volume),
          ‖hu.toLp _‖ ≤ 2 * ‖hg.toLp _‖ := every_compact_weak_signed_row_has_its_controlled_physical_first_jet

end KnotHolonomy.ProofExecution20261113.OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet

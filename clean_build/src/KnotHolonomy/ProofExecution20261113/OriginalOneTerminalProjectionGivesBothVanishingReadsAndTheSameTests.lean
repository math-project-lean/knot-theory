import KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualUnitBoundsControlEveryTranslatedSignChart

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
local notation "Quat" => Quaternion ℝ
open OriginalTheThreeActualUnitBoundsControlEveryTranslatedSignChart

namespace KnotHolonomy.ProofExecution20261113.OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

private theorem intermediate_restriction (U V W : Set E4)
    (hVW : V ⊆ W) (hWU : W ⊆ U)
    (hfull : volume.restrict V = volume.restrict U) :
    volume.restrict W = volume.restrict V := by
  apply le_antisymm
  · calc
      volume.restrict W ≤ volume.restrict U := Measure.restrict_mono hWU le_rfl
      _ = volume.restrict V := hfull.symm
  · exact Measure.restrict_mono hVW le_rfl

private theorem terminal_scales (l : ℕ → ℕ) (hl : ∀ n, n ≤ l n) :
    let L := fun n => ((l n + 1 : ℕ) : ℝ)
    (∀ n, 1 ≤ L n) ∧ Tendsto L atTop atTop := by
  intro L
  have hstep (n : ℕ) : n ≤ l n + 1 := (hl n).trans (Nat.le_succ _)
  have htop : Tendsto (fun n => l n + 1) atTop atTop :=
    tendsto_atTop_mono hstep tendsto_id
  constructor
  · intro n
    change (1 : ℝ) ≤ ((l n + 1 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ l n + 1 from Nat.succ_pos (l n))
  · exact tendsto_natCast_atTop_atTop.comp htop

private theorem scaled_sum (μ : Measure E4) (R : Fin 4 → Lp Quat 2 μ)
    (L : ℝ) :
    |L ^ 2| * (∑ i, ‖R i‖) = ∑ i, ‖(L ^ 2) • R i‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [norm_smul, Real.norm_eq_abs]

private theorem projection_bound (μ : Measure E4)
    (R : Fin 4 → Lp Quat 2 μ) (L C E Emax e : ℝ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hE : E ≤ Emax)
    (he : e = ∑ i, ‖R i‖)
    (hp : L * (∑ i, ‖(L ^ 2) • R i‖) ≤ C * Real.sqrt (25 * E)) :
    0 ≤ e ∧ e ≤ |L ^ 2| * e ∧
      |L ^ 2| * e ≤ C * Real.sqrt (25 * Emax) / L := by
  have he₀ : 0 ≤ e := by
    rw [he]
    exact Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsq : 1 ≤ |L ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg L)]
    exact one_le_pow₀ hL
  refine ⟨he₀, ?_, ?_⟩
  · calc
      e = 1 * e := (one_mul e).symm
      _ ≤ |L ^ 2| * e := mul_le_mul_of_nonneg_right hsq he₀
  · apply (le_div_iff₀ hL₀).mpr
    calc
      |L ^ 2| * e * L = L * (|L ^ 2| * e) := mul_comm _ _
      _ = L * (∑ i, ‖(L ^ 2) • R i‖) := by
        rw [he, scaled_sum μ R L]
      _ ≤ C * Real.sqrt (25 * E) := hp
      _ ≤ C * Real.sqrt (25 * Emax) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by norm_num))

private theorem both_reads (L e : ℕ → ℝ) (K : ℝ)
    (htop : Tendsto L atTop atTop)
    (hb : ∀ n, 0 ≤ e n ∧ e n ≤ |L n ^ 2| * e n ∧
      |L n ^ 2| * e n ≤ K / L n) :
    Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun n => |L n ^ 2| * e n) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => K / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hscaled : Tendsto (fun n => |L n ^ 2| * e n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      ?_ (fun n => (hb n).2.2)
    exact fun n => (hb n).1.trans (hb n).2.1
  refine ⟨?_, hscaled⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
    (fun n => (hb n).1) (fun n => (hb n).2.1)

theorem one_terminal_projection_gives_both_vanishing_reads_and_the_same_tests :
∀ (U V W : Set E4), V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
  ∀ l : ℕ → ℕ, (∀ n, n ≤ l n) →
  ∀ C Emax : ℝ, 0 ≤ C → 0 ≤ Emax →
  ∀ E : ℕ → ℝ, (∀ n, E n ≤ Emax) →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (obs : ℕ → E4 → Quat),
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let L := fun n => ((l n + 1 : ℕ) : ℝ)
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
      (⇑w =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
      L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C * Real.sqrt (25 * E n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    ∃ (r' : ℕ → Fin 4 → E4 → Quat) (w₀ : ℕ → E4 → Quat),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      (∀ n,
        (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
        MemLp (w₀ n) 2 μ ∧
        (w₀ n =ᵐ[volume.restrict W] obs n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
      Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |L n ^ 2| * E₀ U n) atTop (𝓝 0) := by
  intro U V W hVW hWU hfull l hl C Emax hC _hmax E hE G ρ B A obs μ Z₁ L d₀ D g₀ hproj
  choose w R h using hproj
  let r' : ℕ → Fin 4 → E4 → Quat := fun n i => ⇑(R n i)
  let w₀ : ℕ → E4 → Quat := fun n => ⇑(w n)
  have hW : volume.restrict W = μ :=
    intermediate_restriction U V W hVW hWU hfull
  have hU : volume.restrict U = μ := hfull.symm
  refine ⟨r', w₀, ?_⟩
  intro E₀
  constructor
  · intro n
    obtain ⟨hobs, _, _, htests⟩ := h n
    refine ⟨?_, Lp.memLp (w n), ?_, htests⟩
    · intro i
      rw [hU]
      exact Lp.memLp (R n i)
    · rw [hW]
      exact hobs
  · obtain ⟨hL, htop⟩ := terminal_scales l hl
    apply both_reads L (E₀ U) (C * Real.sqrt (25 * Emax)) htop
    intro n
    exact projection_bound μ (R n) (L n) C (E n) Emax (E₀ U n)
      (hL n) hC (hE n) (h n).2.1 (h n).2.2.1

private theorem checkedExpected :
  ∀ (U V W : Set E4), V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
  ∀ l : ℕ → ℕ, (∀ n, n ≤ l n) →
  ∀ C Emax : ℝ, 0 ≤ C → 0 ≤ Emax →
  ∀ E : ℕ → ℝ, (∀ n, E n ≤ Emax) →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (obs : ℕ → E4 → Quat),
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let L := fun n => ((l n + 1 : ℕ) : ℝ)
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
      (⇑w =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
      L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C * Real.sqrt (25 * E n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    ∃ (r' : ℕ → Fin 4 → E4 → Quat) (w₀ : ℕ → E4 → Quat),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      (∀ n,
        (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
        MemLp (w₀ n) 2 μ ∧
        (w₀ n =ᵐ[volume.restrict W] obs n) ∧
        (∀ φ : E4 → Quat,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
      Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |L n ^ 2| * E₀ U n) atTop (𝓝 0) := one_terminal_projection_gives_both_vanishing_reads_and_the_same_tests

end KnotHolonomy.ProofExecution20261113.OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

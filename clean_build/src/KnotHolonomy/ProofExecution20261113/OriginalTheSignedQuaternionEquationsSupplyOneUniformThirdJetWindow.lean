import KnotHolonomy.ProofExecution20261113.OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget
import KnotHolonomy.ProofExecution20261113.OriginalOneStrongCoefficientFamilyYieldsActualCoupledThirdJetsAcrossTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators
import KnotHolonomy.ProofExecution20261113.OriginalEveryQuaternionResidualSolvesTheCoupledComplexSystem

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 65000
set_option synthInstance.maxSize 8100
set_option synthInstance.maxHeartbeats 5000000
set_option maxHeartbeats 180000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget
  (all_finite_physical_coefficient_coordinates_use_one_common_fourth_power_budget)
open OriginalOneStrongCoefficientFamilyYieldsActualCoupledThirdJetsAcrossTheAxis
  (one_strong_coefficient_family_yields_actual_coupled_third_jets_across_the_axis)
open OriginalTheSameRealLowerEntriesGiveAllCoupledComplexOperators
  (the_same_real_entries_produce_the_principal_family_and_all_strong_lower_operators)
open OriginalEveryQuaternionResidualSolvesTheCoupledComplexSystem
  (read_coupled_system)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedQuaternionEquationsSupplyOneUniformThirdJetWindow

-- The continuity domain of C is selected before either the sample or the
-- residual. The eventual cutoff may live on a still smaller open set.
private theorem common_continuity_domain
    (U : Set E4) (x₀ : E4) (hU : IsOpen U) (hx : x₀ ∈ U)
    (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (hC : ∀ j, StrongReadAt 3 x₀ (C j)) :
    ∃ V : Set E4, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∀ j n, ContinuousOn (C j n) V := by
  classical
  have rows (j : Fin 4) :=
    all_finite_physical_coefficient_coordinates_use_one_common_fourth_power_budget
      (Quaternion ℝ) x₀ (C j) (hC j)
  choose ρ hρ using rows
  let O := ⋂ j, Metric.ball x₀ (ρ j)
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hxO : x₀ ∈ O :=
    mem_iInter.mpr fun j => Metric.mem_ball_self (hρ j).1
  have hV : IsOpen (U ∩ O) := hU.inter hO
  refine ⟨U ∩ O, hV, ⟨hx, hxO⟩, inter_subset_left, ?_⟩
  intro j n
  have hsub : U ∩ O ⊆ Metric.ball x₀ (ρ j) :=
    fun _ hz => mem_iInter.mp hz.2 j
  obtain ⟨_, _, hlocal⟩ := (hρ j).2.2
  exact (hlocal (U ∩ O) hV hsub).1 n

-- The order of the two indices in g is dictated by the adjoint test.
private theorem principal_smooth
    (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : ∀ k i j, ContDiff ℝ ∞ (c k i j)) :
    let P := fun (a j i : Fin 4) (x : E4) =>
      (Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a : ℝ)
    ∀ a j i, ContDiff ℝ ∞ (P a j i) := by
  intro P a j i
  cases a using Fin.cases with
  | zero =>
    simp only [P, Fin.cases_zero]
    exact (hg i j).neg
  | succ k =>
    simp only [P, Fin.cases_succ]
    exact (hc k i j).sub (hc k j i)

-- Remove the signed constant matrix from the principal part only.
-- The lower order entries continue to use the full P and its derivatives.
private theorem split_principal
    (x₀ : E4) (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (hP : ∀ k j i, ContDiff ℝ ∞ (P k j i))
    (hflat : ∀ k j i, P k j i x₀ = flatPrincipal k j i * σ j * σ i)
    (hrow : ∀ j x, ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2, P (coord s) j (coord i) x • u i) :
    ∃ a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ,
      (∀ k j i, ContinuousAt (a k j i) x₀) ∧
      (∀ k j i, a k j i x₀ = 0) ∧
      ∀ j x, ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i := by
  let F := fun k j i => flatPrincipal k j i * σ j * σ i
  let a := fun k j i x => P k j i x - F k j i
  have ha (k j i : Fin 4) : ContinuousAt (a k j i) x₀ := by
    change ContinuousAt (fun x => P k j i x - F k j i) x₀
    exact (hP k j i).continuous.continuousAt.sub continuousAt_const
  have hz (k j i : Fin 4) : a k j i x₀ = 0 := by
    change P k j i x₀ - F k j i = 0
    exact sub_eq_zero.mpr (hflat k j i)
  have heq (k j i : Fin 4) (x : E4) :
      F k j i + a k j i x = P k j i x :=
    (add_comm (F k j i) (a k j i x)).trans (sub_add_cancel (P k j i x) (F k j i))
  refine ⟨a, ha, hz, ?_⟩
  intro j x u s
  refine (hrow j x u s).trans (Finset.sum_congr rfl ?_)
  intro i _
  exact congrArg (fun t : ℝ => t • u i) (heq (coord s) j (coord i) x).symm

-- Keep the very same weak derivatives and supports when passing from
-- the sum of the four complex readings to the physical energy.
private def CutJets (K : Set E4) (w₂ : Fin 4 → E4 → C4) (T : ℝ) : Prop :=
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ T) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ T) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ T) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ T

private theorem physical_cost
    (K : Set E4) (w₂ : Fin 4 → E4 → C4)
    (C₀ S E₀ : ℝ) (hC₀ : 0 ≤ C₀) (hS : S ≤ 4 * E₀)
    (h : CutJets K w₂ (C₀ * S)) :
    CutJets K w₂ (4 * C₀ * E₀) := by
  have hcost : C₀ * S ≤ 4 * C₀ * E₀ := by
    calc
      C₀ * S ≤ C₀ * (4 * E₀) := mul_le_mul_of_nonneg_left hS hC₀
      _ = 4 * C₀ * E₀ := by rw [← mul_assoc, mul_comm C₀]
  unfold CutJets at h ⊢
  obtain ⟨hw, U₁, D₂, Q, hU, hD, hQ⟩ := h
  refine ⟨?_, U₁, D₂, Q, ?_, ?_, ?_⟩
  · intro l
    obtain ⟨hs, hm, he⟩ := hw l
    exact ⟨hs, hm, he.trans hcost⟩
  · intro l j
    obtain ⟨hs, hm, hd, he⟩ := hU l j
    exact ⟨hs, hm, hd, he.trans hcost⟩
  · intro l j k
    obtain ⟨hs, hm, hd, he⟩ := hD l j k
    exact ⟨hs, hm, hd, he.trans hcost⟩
  · intro l j k i
    obtain ⟨hs, hm, hd, he⟩ := hQ l j k i
    exact ⟨hs, hm, hd, he.trans hcost⟩

theorem signed_quaternion_third_jets :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    (∀ j, ContDiff ℝ ∞ (B j)) → (∀ j, StrongReadAt 3 x₀ (C j)) →
    (∀ i, |σ i| = 1) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (n : ℕ) (R : Fin 4 → E4 → Quaternion ℝ),
    (∀ i, MemLp (R i) 2 (volume.restrict W)) →
    let ν := volume.restrict (W \ Z)
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W \ Z →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ E * E₀) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ E * E₀) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ E * E₀) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := by
  classical
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox g c B C b coord σ hg hc hB hC hσ P hflat
  obtain ⟨V, hV, hxV, hVU, hCV⟩ :=
    common_continuity_domain U x₀ hU hx C hC
  have hP : ∀ a j i, ContDiff ℝ ∞ (P a j i) :=
    principal_smooth g c hg hc
  obtain ⟨A, H, hA, hAP, hH, hHP⟩ :=
    the_same_real_entries_produce_the_principal_family_and_all_strong_lower_operators
      x₀ (hUB hx) P B C b hP hB hC coord
  obtain ⟨a, ha, hz, hrow⟩ := split_principal x₀ P coord σ A hP hflat hAP

  -- Neither the radius R₀ nor its coordinate box is required to fit in V.
  obtain ⟨W, hW, hxW, hWV, r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs,
      K, hK, hKR, hK8, C₀, hC₀, solve⟩ :=
    one_strong_coefficient_family_yields_actual_coupled_third_jets_across_the_axis
      split V A coord σ a x₀ hxV hV (hVU.trans hUB) hA hσ
      (fun j x _ => hrow j x) ha hz R₀ hR₀ hbox H hH
  have hnormal : Continuous normal :=
    (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp split.continuous
  have hZ : IsClosed Z := isClosed_eq hnormal continuous_const
  have hpunct : IsOpen (W \ Z) := hW.sdiff hZ
  have hsmall : W \ Z ⊆ W := fun _ hz => hz.1
  have hB' (j : Fin 4) : ContinuousOn (B j) (W \ Z) :=
    (hB j).continuous.continuousOn
  have hC' (j : Fin 4) (n : ℕ) : ContinuousOn (C j n) (W \ Z) :=
    (hCV j n).mono (hsmall.trans hWV)
  refine ⟨W, hW, hxW, hWV.trans hVU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, 4 * C₀,
    mul_nonneg (by norm_num) hC₀, ?_⟩

  intro n R hR ν D htest
  -- Use the chosen lower operators at this sample, including the
  -- divergence correction in row zero and no correction in other rows.
  let Hn := fun (l s : Fin 4) => H l s n
  let d := fun (j : Fin 4) (u : E4 → ℝ) (x : E4) =>
    fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))
  let L := fun (j : Fin 4) (x : E4) (q : Quaternion ℝ) =>
    B j x * q - q * C j n x
  let h := fun (l s a i : Fin 4) (x : E4) =>
    (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
    (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
  have hHn (l s : Fin 4) (x : E4) (u : C4) (t : Fin 2 × Fin 2) :
      Hn l s x u t =
        ∑ i : Fin 2 × Fin 2, h l s (coord t) (coord i) x • u i :=
    hHP l s n x u t
  obtain ⟨v, hv, hmem, hbound, hweak⟩ :=
    read_coupled_system (W \ Z) W hpunct hsmall R B (fun j => C j n)
      hR hB' (fun j => hC' j n) g c hg hc htest b coord A Hn hA hAP hHn
  refine ⟨v, hv, ?_⟩
  intro E₀ w₂
  let S := ∑ s, (eLpNorm (v s) 2 (volume.restrict W)).toReal
  have jets : CutJets K w₂ (C₀ * S) := solve n v hmem hweak
  exact physical_cost K w₂ C₀ S E₀ hC₀ hbound jets

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ (g : Fin 4 → Fin 4 → E4 → ℝ) (c : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    (∀ j, ContDiff ℝ ∞ (B j)) → (∀ j, StrongReadAt 3 x₀ (C j)) →
    (∀ i, |σ i| = 1) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    (∀ a j i, P a j i x₀ = flatPrincipal a j i * σ j * σ i) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (n : ℕ) (R : Fin 4 → E4 → Quaternion ℝ),
    (∀ i, MemLp (R i) 2 (volume.restrict W)) →
    let ν := volume.restrict (W \ Z)
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W \ Z →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ E * E₀) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ E * E₀) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ E * E₀) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := signed_quaternion_third_jets

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedQuaternionEquationsSupplyOneUniformThirdJetWindow

import KnotHolonomy.ProofExecution20261113.OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget
import KnotHolonomy.ProofExecution20261113.OriginalBoundedWeakCoefficientRowsSupplyAllThreeActualCoupledCuts
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalAllFinitePhysicalCoefficientCoordinatesUseOneCommonFourthPowerBudget
open OriginalBoundedWeakCoefficientRowsSupplyAllThreeActualCoupledCuts
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneStrongCoefficientFamilyYieldsActualCoupledThirdJetsAcrossTheAxis

private abbrev Op := C4 →L[ℂ] C4

private lemma shared_cutoff {x : E4} {U : Set E4} (hx : x ∈ U) (hU : IsOpen U)
    (r : Fin 4 → Fin 4 → ℝ) (hr : ∀ l s, 0 < r l s) :
    ∃ O W : Set E4, IsOpen O ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ O ⊆ U ∧
      (∀ l s, O ⊆ Metric.ball x (r l s)) ∧
      ∃ χ : E4 → ℝ, Continuous χ ∧ tsupport χ ⊆ O ∧ ∀ z ∈ W, χ z = 1 := by
  let P := ⋂ l, ⋂ s, Metric.ball x (r l s)
  have hP : IsOpen P :=
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hxP : x ∈ P :=
    mem_iInter.mpr fun l => mem_iInter.mpr fun s => Metric.mem_ball_self (hr l s)
  let O := U ∩ P
  have hO : IsOpen O := hU.inter hP
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hO.mem_nhds (show x ∈ O from ⟨hx, hxP⟩))
  obtain ⟨χ, W, hW, hKW, hWO, hχ, _, hχs, hχW⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff
      (Metric.closedBall x ρ) O (isCompact_closedBall x ρ) hO hsmall
  refine ⟨O, W, hO, hW, hKW (Metric.mem_closedBall_self hρ.le), hWO,
    inter_subset_left, ?_, χ, hχ.continuous, hχs, hχW⟩
  intro l s z hz
  exact mem_iInter.mp (mem_iInter.mp hz.2 l) s

private lemma global_continuity {O : Set E4} (hO : IsOpen O) {χ : E4 → ℝ}
    (hχ : Continuous χ) (hχs : tsupport χ ⊆ O) {F : E4 → Op}
    (hf : ContinuousOn F O) :
    Continuous (fun z => χ z • F z) :=
  (hχ.continuousOn.smul hf).continuous_of_tsupport_subset hO
    ((tsupport_smul_subset_left χ F).trans hχs)

private lemma same_direction {W : Set E4} (hW : IsOpen W)
    {F H G : E4 → Op} {j : Fin 4}
    (heq : EqOn F H W) (hw : weakSixLocalDirection W H G j) :
    weakSixLocalDirection W F G j := by
  intro φ hφ hc hs
  have he : (∫ z in W, D φ j z • F z) = ∫ z in W, D φ j z • H z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    rw [heq hz]
  exact (hw φ hφ hc hs).trans (congrArg Neg.neg he.symm)

-- The weak equation is tested on the whole space. Its right hand side only
-- sees the local values because φ itself is supported in the deleted window.
private lemma same_testing {W Z : Set E4}
    {F H : Fin 4 → E4 → Op} (heq : ∀ s, EqOn (F s) (H s) W)
    (v : Fin 4 → E4 → C4) {φ : E4 → C4} (hs : tsupport φ ⊆ W \ Z) :
    (fun x => inner ℂ (φ x) (∑ s, F s x (v s x))) =
      (fun x => inner ℂ (φ x) (∑ s, H s x (v s x))) := by
  funext x
  by_cases hx : x ∈ W
  · have hsum : (∑ s, F s x (v s x)) = ∑ s, H s x (v s x) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [heq s hx]
    rw [hsum]
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h).1)
    rw [hz, inner_zero_left, inner_zero_left]

private lemma total_cost (d : Fin 4 → Fin 4 → ℝ) (hd : ∀ l s, 0 ≤ d l s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l s, d l s ≤ B := by
  have hrow (l : Fin 4) : 0 ≤ ∑ s, d l s := Finset.sum_nonneg fun s _ => hd l s
  refine ⟨∑ l, ∑ s, d l s, Finset.sum_nonneg (fun l _ => hrow l), ?_⟩
  intro l s
  calc
    d l s ≤ ∑ i, d l i :=
      Finset.single_le_sum (fun i _ => hd l i) (Finset.mem_univ s)
    _ ≤ ∑ j, ∑ i, d j i :=
      Finset.single_le_sum (fun j _ => hrow j) (Finset.mem_univ l)

theorem one_strong_coefficient_family_yields_actual_coupled_third_jets_across_the_axis :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → U ⊆ Ball → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ H : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4,
    (∀ l s, StrongReadAt 3 x₀ (H l s)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (v : Fin 4 → E4 → C4), (∀ s, MemLp (v s) 2 (volume.restrict W)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s n x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict W)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := by
  classical
  intro split normal Z U A coord σ a x₀ hx hU hUB hA hσ hrow ha hz R hR hbox H hH
  have allRows (l s : Fin 4) :=
    all_finite_physical_coefficient_coordinates_use_one_common_fourth_power_budget
      Op x₀ (H l s) (hH l s)
  choose ρ hρ using allRows
  have costs (l s : Fin 4) := (hρ l s).2.2
  choose d hd using costs
  obtain ⟨B, hB, hcost⟩ := total_cost d (fun l s => (hd l s).1)
  obtain ⟨O, W, hO, hW, hxW, hWO, hOU, hsmall, χ, hχ, hχs, hχW⟩ :=
    shared_cutoff hx hU ρ (fun l s => (hρ l s).1)
  have hWU := hWO.trans hOU
  have outer (l s : Fin 4) := (hd l s).2 O hO (hsmall l s)
  have rows (l s : Fin 4) := (hd l s).2 W hW (hWO.trans (hsmall l s))
  obtain ⟨r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, cuts⟩ :=
    bounded_weak_coefficient_rows_supply_all_three_actual_coupled_cuts
      split W A coord σ a x₀ hxW hW (hWU.trans hUB) hA hσ
      (fun j x h => hrow j x (hWU h)) ha hz R hR hbox
  obtain ⟨C, hC, solve⟩ := cuts B hB
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs,
    K, hK, hKR, hK8, C, hC, ?_⟩
  intro n v hv f E hweak
  let F := fun (l s : Fin 4) (z : E4) => χ z • H l s n z
  have hc (l s : Fin 4) : Continuous (F l s) :=
    global_continuity hO hχ hχs ((outer l s).1 n)
  have heq (l s : Fin 4) : EqOn (F l s) (H l s n) W := by
    intro z hzW
    unfold F
    rw [hχW z hzW, one_smul]
  have pick (l s : Fin 4) := (rows l s).2.2 n
  choose G T jets using pick
  have wg (l s j : Fin 4) : weakSixLocalDirection W (F l s) (G l s j) j :=
    same_direction hW (heq l s) ((jets l s).2.2.1 j)
  have bg (l s j : Fin 4) : (eLpNorm (G l s j) 4 volume).toReal ≤ B :=
    ((jets l s).2.2.2.2.1 j).trans (hcost l s)
  have bt (l s j k : Fin 4) : (eLpNorm (T l s j k) 4 volume).toReal ≤ B :=
    ((jets l s).2.2.2.2.2 j k).trans (hcost l s)
  have bf (l s : Fin 4) (x : E4) (hxW' : x ∈ W) : ‖F l s x‖ ≤ B := by
    rw [heq l s hxW']
    exact ((rows l s).2.1 n x hxW').trans (hcost l s)
  refine solve F G T hc (fun l s => (jets l s).1) (fun l s => (jets l s).2.1)
    wg (fun l s => (jets l s).2.2.2.1) bg bt bf v hv ?_
  intro l φ hφ hφc hs
  have he : (fun x => inner ℂ (φ x) (∑ s, F l s x (v s x))) =
      (fun x => inner ℂ (φ x) (f l x)) :=
    same_testing (heq l) v hs
  obtain ⟨h₁, h₂, heqInt⟩ := hweak l φ hφ hφc hs
  refine ⟨?_, h₂, ?_⟩
  · rw [← he] at h₁
    exact h₁
  · rw [← he] at heqInt
    exact heqInt

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → U ⊆ Ball → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ H : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4,
    (∀ l s, StrongReadAt 3 x₀ (H l s)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (v : Fin 4 → E4 → C4), (∀ s, MemLp (v s) 2 (volume.restrict W)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s n x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict W)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := one_strong_coefficient_family_yields_actual_coupled_third_jets_across_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalOneStrongCoefficientFamilyYieldsActualCoupledThirdJetsAcrossTheAxis

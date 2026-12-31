import KnotHolonomy.ProofExecution20261113.OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate
import KnotHolonomy.ProofExecution20261113.OriginalTheCutoffResidualGivesOneStrongQuaternionOnTheSameWindow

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
open OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate
open OriginalTheCutoffResidualGivesOneStrongQuaternionOnTheSameWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales

-- Each index supplies all four coordinates together.  The support and derivative
-- bounds here are those of a single application of the physical estimate.
private def PhysicalJetFamily
    (K : Set E4) (θ : E4 → ℝ) (v : Fin 4 → E4 → C4) (c : ℝ) : Prop :=
  let f := fun (l : Fin 4) (x : E4) => θ x • v l x
  (∀ l, Function.support (f l) ⊆ K ∧ MemLp (f l) 2 volume ∧
    (eLpNorm (f l) 2 volume).toReal ≤ c) ∧
  ∃ (U : Fin 4 → Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ MemLp (U l j) 2 volume ∧
      firstWeakJet (f l) (U l j) j ∧
      (eLpNorm (U l j) 2 volume).toReal ≤ c) ∧
    (∀ l j k, Function.support (D l j k) ⊆ K ∧ MemLp (D l j k) 2 volume ∧
      firstWeakJet (U l j) (D l j k) k ∧
      (eLpNorm (D l j k) 2 volume).toReal ≤ c) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ c

-- The reading theorem takes one coordinate at a time, without support data.
private def CutoffRow (f : E4 → C4) (c : ℝ) : Prop :=
  ∃ (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤ c) ∧
    (∀ j, MemLp (U j) 2 volume ∧ firstWeakJet f (U j) j ∧
      (eLpNorm (U j) 2 volume).toReal ≤ c) ∧
    (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
      (eLpNorm (D j k) 2 volume).toReal ≤ c) ∧
    ∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
      (eLpNorm (Q j k i) 2 volume).toReal ≤ c

private theorem rowOfPhysicalFamily
    {K : Set E4} {θ : E4 → ℝ} {v : Fin 4 → E4 → C4} {c : ℝ}
    (hj : PhysicalJetFamily K θ v c) (l : Fin 4) :
    CutoffRow (fun z => θ z • v l z) c := by
  unfold PhysicalJetFamily at hj
  obtain ⟨h0, U, D, Q, h1, h2, h3⟩ := hj
  refine ⟨U l, D l, Q l, (h0 l).2, ?_, ?_, ?_⟩
  · intro j
    exact (h1 l j).2
  · intro j k
    exact (h2 l j k).2
  · intro j k i
    exact (h3 l j k i).2

private theorem selectPhysicalRows
    (K : Set E4) (θ : E4 → ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (c : ℕ → ℝ)
    (h : ∀ n, ∃ v : Fin 4 → E4 → C4,
      (∀ l z i, v l z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) ∧
      PhysicalJetFamily K θ v (c n)) :
    ∃ v : Fin 4 → ℕ → E4 → C4,
      (∀ l n z i, v l n z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) ∧
      ∀ n l, CutoffRow (fun z => θ z • v l n z) (c n) := by
  let F := fun n => Classical.choose (h n)
  have hF (n : ℕ) :
      (∀ l z i, F n l z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) ∧
      PhysicalJetFamily K θ (F n) (c n) :=
    Classical.choose_spec (h n)
  refine ⟨fun l n => F n l, ?_, ?_⟩
  · intro l n z i
    exact (hF n).1 l z i
  · intro n l
    exact rowOfPhysicalFamily (hF n).2 l

-- The fixed physical constant is independent of n.  In the second limit
-- the unbounded factor is kept inside the assumed vanishing product.
private theorem scalePhysicalBounds
    (E : ℝ) (hE : 0 ≤ E)
    (E₀ t : ℕ → ℝ) (hn : ∀ n, 0 ≤ E₀ n)
    (hlim : Tendsto E₀ atTop (𝓝 0))
    (hscaled : Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0)) :
    (∀ n, 0 ≤ E * E₀ n) ∧
    Tendsto (fun n => E * E₀ n) atTop (𝓝 0) ∧
    Tendsto (fun n => |t n| * (E * E₀ n)) atTop (𝓝 0) := by
  have hconst : Tendsto (fun _ : ℕ => E) atTop (𝓝 E) := tendsto_const_nhds
  have hraw : Tendsto (fun n => E * E₀ n) atTop (𝓝 (E * 0)) :=
    hconst.mul hlim
  have hprod : Tendsto (fun n => E * (|t n| * E₀ n)) atTop (𝓝 (E * 0)) :=
    hconst.mul hscaled
  rw [mul_zero] at hraw hprod
  refine ⟨fun n => mul_nonneg hE (hn n), hraw, ?_⟩
  exact hprod.congr' (Eventually.of_forall fun n => mul_left_comm E (|t n|) (E₀ n))

theorem one_sequence_of_physical_first_rows_gives_both_strong_residual_scales :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
      (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
      (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
        ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
          weakSixLocalDirection O (A n j) (a n i j) i) ∧
      (∀ᵐ x ∂μ, ∀ k : Fin 3,
        J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
          ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
            J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
      (∀ i, ContinuousOn (A n i) V) ∧
      MemLp (w n) 2 μ ∧
      (∀ φ : E4 → Quaternion ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      ∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat C b coord hC
  obtain ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
      θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, solve⟩ :=
    the_first_weak_rows_alone_give_the_physical_right_gauge_third_jet_estimate
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩
  intro r' Y A a w R E₀ V μ g₀ hphysical t hlim hscaled
  have hball : Metric.closedBall x₀ r ⊆ Ball := by
    have hr8 : r ≤ 8 * r := by linarith only [hr]
    exact (Metric.closedBall_subset_closedBall hr8).trans (hsub.trans (hWU.trans hUB))
  let c := fun n => E * E₀ n
  have hnonneg (n : ℕ) : 0 ≤ E₀ n := by
    change 0 ≤ ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨hc, hc0, hct⟩ := scalePhysicalBounds E hE E₀ t hnonneg hlim hscaled
  have hfamily (n : ℕ) :
      ∃ v : Fin 4 → E4 → C4,
        (∀ l z i, v l z i = (⟪b l, R (coord i) n z⟫_ℝ : ℂ)) ∧
        PhysicalJetFamily K θ v (c n) := by
    obtain ⟨hY, hunit, hmem, hrows, hasd, hA, hw, htests, hgauge⟩ := hphysical n
    exact solve n (r' n) (Y n) hY hunit hmem (A n) (a n)
      hrows hasd hA (w n) hw htests hgauge
  obtain ⟨v, hv, hjets⟩ := selectPhysicalRows K θ b coord R c hfamily
  exact the_cutoff_residual_gives_one_strong_quaternion_on_the_same_window
    x₀ r hr hball b coord t R θ hθone v hv c hc hc0 hct hjets

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
      (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
      (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
        ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
          weakSixLocalDirection O (A n j) (a n i j) i) ∧
      (∀ᵐ x ∂μ, ∀ k : Fin 3,
        J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
          ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
            J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
      (∀ i, ContinuousOn (A n i) V) ∧
      MemLp (w n) 2 μ ∧
      (∀ φ : E4 → Quaternion ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      ∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z) := one_sequence_of_physical_first_rows_gives_both_strong_residual_scales

end KnotHolonomy.ProofExecution20261113.OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales

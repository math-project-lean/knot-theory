import KnotHolonomy.ProofExecution20261113.OriginalTheSignedQuaternionEquationsSupplyOneUniformThirdJetWindow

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
open OriginalTheSignedQuaternionEquationsSupplyOneUniformThirdJetWindow (signed_quaternion_third_jets)

namespace KnotHolonomy.ProofExecution20261113.OriginalRightGaugeEnergyAloneControlsEveryCutQuaternionJet

-- Only the restriction to W enters either L² norm. In particular the
-- representative outside W need not be continuous or unit valued.
private theorem keep_energy
    (W : Set E4) (hW : IsOpen W) (Y : E4 → Quaternion ℝ)
    (hY : ContDiffOn ℝ 1 Y W) (hunit : ∀ x ∈ W, ‖Y x‖ = 1)
    (v : E4 → Quaternion ℝ) (hv : MemLp v 2 (volume.restrict W)) :
    let ν := volume.restrict W
    let F := fun x => v x * (Y x)⁻¹
    MemLp F 2 ν ∧ eLpNorm F 2 ν = eLpNorm v 2 ν := by
  intro ν F
  have hne (x : E4) (hx : x ∈ W) : Y x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hunit x hx]; exact one_ne_zero)
  have hi : AEStronglyMeasurable (fun x => (Y x)⁻¹) ν :=
    (hY.continuousOn.inv₀ hne).aestronglyMeasurable hW.measurableSet
  have hm : AEStronglyMeasurable F ν := hv.aestronglyMeasurable.mul hi
  have hn : ∀ᵐ x ∂ν, ‖F x‖ = ‖v x‖ := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    change ‖v x * (Y x)⁻¹‖ = ‖v x‖
    rw [norm_mul, norm_inv, hunit x hx, inv_one, mul_one]
  exact ⟨hv.congr_norm hm (hn.mono fun _ hx => hx.symm),
    eLpNorm_congr_norm_ae hm hv.aestronglyMeasurable hn⟩

theorem right_gauge_third_jets :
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
    ∀ (n : ℕ) (r' : Fin 4 → E4 → Quaternion ℝ) (Y : E4 → Quaternion ℝ),
    ContDiffOn ℝ 1 Y W → (∀ x ∈ W, ‖Y x‖ = 1) →
    (∀ i, MemLp (r' i) 2 (volume.restrict W)) →
    let R := fun (i : Fin 4) (x : E4) => r' i x * (Y x)⁻¹
    let ν := volume.restrict (W \ Z)
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W \ Z →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal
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
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox g c B C b coord σ hg hc hB hC hσ P hflat
  obtain ⟨W, hW, hxW, hWU, r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs,
      K, hK, hKR, hK8, E, hE, solve⟩ :=
    signed_quaternion_third_jets split U x₀ hU hx hUB R₀ hR₀ hbox
      g c B C b coord σ hg hc hB hC hσ hflat
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩
  intro n r' Y hY hunit hmem R ν D htest
  have henergy (i : Fin 4) := keep_energy W hW Y hY hunit (r' i) (hmem i)
  have hR (i : Fin 4) : MemLp (R i) 2 (volume.restrict W) :=
    (henergy i).1
  have hsum :
      (∑ i, (eLpNorm (R i) 2 (volume.restrict W)).toReal) =
      ∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal :=
    Finset.sum_congr rfl fun i _ => congrArg ENNReal.toReal (henergy i).2
  obtain ⟨v, hv, hjets⟩ := solve n R hR htest
  refine ⟨v, hv, ?_⟩
  rw [hsum] at hjets
  exact hjets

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
    ∀ (n : ℕ) (r' : Fin 4 → E4 → Quaternion ℝ) (Y : E4 → Quaternion ℝ),
    ContDiffOn ℝ 1 Y W → (∀ x ∈ W, ‖Y x‖ = 1) →
    (∀ i, MemLp (r' i) 2 (volume.restrict W)) →
    let R := fun (i : Fin 4) (x : E4) => r' i x * (Y x)⁻¹
    let ν := volume.restrict (W \ Z)
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j n x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W \ Z →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) x⟫_ℝ : ℂ)) ∧
    let E₀ := ∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal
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
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ E * E₀ := right_gauge_third_jets

end KnotHolonomy.ProofExecution20261113.OriginalRightGaugeEnergyAloneControlsEveryCutQuaternionJet

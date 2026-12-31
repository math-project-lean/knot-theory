import KnotHolonomy.ProofExecution20261113.OriginalTheLastPhysicalStripJoinsItsSignsWithoutChangingTheBoundedRepresentative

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
open OriginalTheLastPhysicalStripJoinsItsSignsWithoutChangingTheBoundedRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualUnitBoundsControlEveryTranslatedSignChart

private theorem center_margins (N : ℕ → ℕ)
    (hN : ∀ n, n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N n)
    (a n d : ℕ) (han : a ≤ n) (hd : d < n + 1) :
    let j := N n - (n + 1) - 3 + d
    a + 2 ≤ j ∧ j + 4 ≤ N n := by
  have h := hN n
  dsimp only
  omega

private theorem three_adjacent_units (P : Type) (f : ℝ × P → Quat)
    (a m j : ℕ) (hlo : a + 2 ≤ j) (hhi : j + 4 ≤ m)
    (hbound : ∀ l : ℕ, a + 1 ≤ l → l + 3 ≤ m →
      ∀ u : ℝ, (l : ℝ) ≤ u → u ≤ (l : ℝ) + 1 → ∀ y : P,
        1 / 2 ≤ ‖f (u, y)‖ ∧ ‖f (u, y)‖ ≤ 2)
    (v : ℝ × P) (hv : v.1 ∈ Ioo ((j : ℝ) - 1) ((j : ℝ) + 2)) :
    ‖f v‖ ≤ 2 := by
  rcases v with ⟨u, y⟩
  change (j : ℝ) - 1 < u ∧ u < (j : ℝ) + 2 at hv
  rcases hv with ⟨hl, hr⟩
  by_cases hleft : u ≤ (j : ℝ)
  · have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have h₁ : ((j - 1 : ℕ) : ℝ) ≤ u := by rw [hcast]; exact hl.le
    have h₂ : u ≤ ((j - 1 : ℕ) : ℝ) + 1 := by rw [hcast, sub_add_cancel]; exact hleft
    exact (hbound (j - 1) (by omega) (by omega) u h₁ h₂ y).2
  by_cases hmid : u ≤ (j : ℝ) + 1
  · exact (hbound j (by omega) (by omega) u ((lt_of_not_ge hleft).le) hmid y).2
  have h₁ : ((j + 1 : ℕ) : ℝ) ≤ u := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (lt_of_not_ge hmid).le
  have h₂ : u ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hr]
  exact (hbound (j + 1) (by omega) (by omega) u h₁ h₂ y).2

private theorem translated_unit (P : Type) (f : ℝ × P → Quat)
    (a m j : ℕ) (ha : 3 ≤ a) (hlo : a + 2 ≤ j) (hhi : j + 4 ≤ m)
    (hbound : ∀ l : ℕ, a + 1 ≤ l → l + 3 ≤ m →
      ∀ u : ℝ, (l : ℝ) ≤ u → u ≤ (l : ℝ) + 1 → ∀ y : P,
        1 / 2 ≤ ‖f (u, y)‖ ∧ ‖f (u, y)‖ ≤ 2)
    (x : ↥(Set.Icc (3 : ℝ) 4) × P) :
    let v := (x.1.val + ((j - 3 : ℕ) : ℝ), x.2)
    1 / 2 ≤ ‖f v‖ ∧ ‖f v‖ ≤ 2 := by
  have hcast : ((j - 3 : ℕ) : ℝ) = (j : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ j)]
    norm_num
  have hl := x.1.property.1
  have hr := x.1.property.2
  refine hbound j (by omega) (by omega) (x.1.val + ((j - 3 : ℕ) : ℝ)) ?_ ?_ x.2
  · rw [hcast]
    linarith only [hl]
  · rw [hcast]
    linarith only [hr]

private theorem common_endpoints (P : Type) [Nonempty P] :
    ∃ x y : ↥(Set.Icc (3 : ℝ) 4) × P,
      x.1.val = 4 ∧ y.1.val = 3 ∧ x.2 = y.2 := by
  let z : P := Classical.choice inferInstance
  exact ⟨(⟨4, by constructor <;> norm_num⟩, z),
    (⟨3, by constructor <;> norm_num⟩, z), rfl, rfl, rfl⟩

theorem the_three_actual_unit_bounds_control_every_translated_sign_chart :
∀ (raw g : Bool → (ℕ × ℕ) → E4 → Quat), (∀ e n,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw e n) → EqOn (g e n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g e n ∘ χ) U ∧
        ContinuousOn (g e n) (χ '' U) ∧
        (g e n =ᵐ[volume.restrict (χ '' U)] raw e n) ∧
        ∀ z ∈ U,
          A z (g e n (χ z)) = F z * Y z ∧
          ‖g e n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g e n (χ z))‖⁻¹ • A z (g e n (χ z)))) →
∀ N : ℕ → ℕ, (∀ n, n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N n) →
∀ a : ℕ, 3 ≤ a →
∀ (P Z : Bool → Type) [∀ e, TopologicalSpace (P e)] [∀ e, PreconnectedSpace (P e)]
      [∀ e, Nonempty (P e)] [∀ e, MetricSpace (Z e)] [∀ e, CompactSpace (Z e)]
      (i : ∀ e, P e → Z e), (∀ e, Continuous (i e)) →
    ∀ enc : ∀ e, ℝ × P e → E4,
    let X := fun e => ↥(Set.Icc (3 : ℝ) 4) × P e
    let Y := fun e => ↥(Set.Icc (3 : ℝ) 4) × Z e
    let ι := fun e (x : X e) => ((x.1, i e x.2) : Y e)
    let t := fun n : ℕ => N n - (n + 1) - 3
    let τ := fun e (x : X e) => x.1.val
    let p₀ := fun e (x : X e) => x.2
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let π := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
      ∀ u : ℝ, (j : ℝ) ≤ u → u ≤ (j : ℝ) + 1 → ∀ y : P e,
        1 / 2 ≤ ‖g e (a, n) (enc e (u, y))‖ ∧ ‖g e (a, n) (enc e (u, y))‖ ≤ 2) →
    (∀ e : Bool,
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p ∈ closure (Set.range (ι e)),
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ r : ℕ → ℕ, StrictMono r ∧
        let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => ((L (s' n) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |((L (s' n) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t (k (s' n)) + d (s' n)
          ∃ (W : Set E4) (π₀ : ℕ → E4 → ℝ × P e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            let χ := fun n => enc e ∘ π₀ n
            IsOpen W ∧ W ⊆ U ∧ V ⊆ W ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (χ n) z ∧
              (fderiv ℝ (χ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) ∧
            (∀ z ∈ W, frame z 1 = 1) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set (Y e), IsOpen H ∧ p ∈ H ∧
              ∀ x : X e, ι e x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W ∧
                  ∀ n, (x.1.val + ((j n - 3 : ℕ) : ℝ), x.2) = π₀ n z) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw e (idx (s' n)) (χ n z)))))) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro raw g hg N hN a ha P Z _ _ _ _ _ i hi enc X Y ι t τ p₀ k L idx π w hbound hphys
  let : PreconnectedSpace ↥(Set.Icc (3 : ℝ) 4) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hι : ∀ e, Continuous (ι e) := by
    intro e
    exact continuous_fst.prodMk ((hi e).comp continuous_snd)
  have ht : ∀ n, 3 ≤ t n := by
    intro n
    have h := hN n
    dsimp only [t]
    omega
  have hend : ∀ e, ∃ x y : X e, τ e x = 4 ∧ τ e y = 3 ∧ p₀ e x = p₀ e y :=
    fun e => common_endpoints (P e)
  have hk : ∀ n, a ≤ k n := fun n => Nat.le_add_left a n
  have hmargins : ∀ n d : ℕ, d < L n →
      a + 2 ≤ t (k n) + d ∧ t (k n) + d + 4 ≤ N (k n) :=
    fun n d hd => center_margins N hN a (k n) d (hk n) hd
  refine the_last_physical_strip_joins_its_signs_without_changing_the_bounded_representative
    raw g hg a X Y ι hι t P τ p₀ enc ht hend (fun e => ?_)
  constructor
  · intro d hd p hp s hs
    obtain ⟨r, hr, split, U, x₀, R₀, ε, G, ρ, B, D₁, b, coord, r', jets, w₀,
      hU, hx, hball, hR, hbox, hε, hG, hposG, hρ, hB, hG₀, hρ₀, hJ, hC, hscaled,
      hweak, hpos, hcont, hre, hE, hEs, W, π₀, frame, hW, hWU, hVW,
      hχ, hframe, hmap, hone, hlift, hraw⟩ := hphys e d hd p hp s hs
    let s' := s ∘ r
    let j := fun n => t (k (s' n)) + d (s' n)
    let χ := fun n => enc e ∘ π₀ n
    refine ⟨r, hr, split, U, x₀, R₀, ε, G, ρ, B, D₁, b, coord, r', jets, w₀,
      hU, hx, hball, hR, hbox, hε, hG, hposG, hρ, hB, hG₀, hρ₀, hJ, hC, hscaled,
      hweak, hpos, hcont, hre, hE, hEs, (fun _ => W), χ, (fun _ => frame), ?_, ?_, ?_⟩
    · intro n
      refine ⟨hW, hWU, hVW, ?_, hframe, hraw n⟩
      intro z hz
      exact ⟨(hχ n z hz).1, (hχ n z hz).2, hone z hz⟩
    · refine Filter.Eventually.of_forall ?_
      intro n z hz
      have hm := hmargins (s' n) (d (s' n)) (hd (s' n))
      exact three_adjacent_units (P e) (g e (idx (s' n)) ∘ enc e)
        a (N (k (s' n))) (j n) hm.1 hm.2
        (hbound e (k (s' n)) (hk (s' n))) (π₀ n z) (hmap n hz).1
    · intro δ hδ
      obtain ⟨H, hH, hpH, hlocal⟩ := hlift δ hδ
      refine ⟨H, hH, hpH, Filter.Eventually.of_forall ?_⟩
      intro n x hxH
      obtain ⟨z, hz, hzW, heq⟩ := hlocal x hxH
      exact ⟨z, hz, hzW, congrArg (enc e) (heq n)⟩
  · refine Filter.Eventually.of_forall ?_
    intro n d hd x
    have hm := hmargins n d hd
    exact translated_unit (P e) (g e (idx n) ∘ enc e)
      a (N (k n)) (t (k n) + d) ha hm.1 hm.2 (hbound e (k n) (hk n)) x

private theorem checkedExpected :
  ∀ (raw g : Bool → (ℕ × ℕ) → E4 → Quat), (∀ e n,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw e n) → EqOn (g e n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g e n ∘ χ) U ∧
        ContinuousOn (g e n) (χ '' U) ∧
        (g e n =ᵐ[volume.restrict (χ '' U)] raw e n) ∧
        ∀ z ∈ U,
          A z (g e n (χ z)) = F z * Y z ∧
          ‖g e n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g e n (χ z))‖⁻¹ • A z (g e n (χ z)))) →
∀ N : ℕ → ℕ, (∀ n, n + (n + 1) + 12 + (n + 1) ^ 6 ≤ N n) →
∀ a : ℕ, 3 ≤ a →
∀ (P Z : Bool → Type) [∀ e, TopologicalSpace (P e)] [∀ e, PreconnectedSpace (P e)]
      [∀ e, Nonempty (P e)] [∀ e, MetricSpace (Z e)] [∀ e, CompactSpace (Z e)]
      (i : ∀ e, P e → Z e), (∀ e, Continuous (i e)) →
    ∀ enc : ∀ e, ℝ × P e → E4,
    let X := fun e => ↥(Set.Icc (3 : ℝ) 4) × P e
    let Y := fun e => ↥(Set.Icc (3 : ℝ) 4) × Z e
    let ι := fun e (x : X e) => ((x.1, i e x.2) : Y e)
    let t := fun n : ℕ => N n - (n + 1) - 3
    let τ := fun e (x : X e) => x.1.val
    let p₀ := fun e (x : X e) => x.2
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let π := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 3 ≤ N n →
      ∀ u : ℝ, (j : ℝ) ≤ u → u ≤ (j : ℝ) + 1 → ∀ y : P e,
        1 / 2 ≤ ‖g e (a, n) (enc e (u, y))‖ ∧ ‖g e (a, n) (enc e (u, y))‖ ≤ 2) →
    (∀ e : Bool,
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p ∈ closure (Set.range (ι e)),
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ r : ℕ → ℕ, StrictMono r ∧
        let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => ((L (s' n) : ℝ) ^ 2) • D₁ i n z)) ∧
          (∀ n,
                (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
                (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
                  ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                    weakSixLocalDirection O (A n j) (a n i j) i) ∧
                (∀ᵐ x ∂μ, ∀ k : Fin 3,
                  J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                    ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                      J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
                (∀ i, ContinuousOn (A n i) V) ∧
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |((L (s' n) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          let j := fun n => t (k (s' n)) + d (s' n)
          ∃ (W : Set E4) (π₀ : ℕ → E4 → ℝ × P e) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            let χ := fun n => enc e ∘ π₀ n
            IsOpen W ∧ W ⊆ U ∧ V ⊆ W ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (χ n) z ∧
              (fderiv ℝ (χ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∀ n, MapsTo (π₀ n) W (Ioo ((j n : ℝ) - 1) ((j n : ℝ) + 2) ×ˢ univ)) ∧
            (∀ z ∈ W, frame z 1 = 1) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set (Y e), IsOpen H ∧ p ∈ H ∧
              ∀ x : X e, ι e x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W ∧
                  ∀ n, (x.1.val + ((j n - 3 : ℕ) : ℝ), x.2) = π₀ n z) ∧
            (∀ n, ∀ᵐ z ∂volume.restrict W, w₀ n z = frame z (raw e (idx (s' n)) (χ n z)))))) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := the_three_actual_unit_bounds_control_every_translated_sign_chart

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualUnitBoundsControlEveryTranslatedSignChart

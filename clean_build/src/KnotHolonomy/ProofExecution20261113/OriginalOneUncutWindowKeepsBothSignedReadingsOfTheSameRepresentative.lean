import KnotHolonomy.ProofExecution20261113.OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence
import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedChartGivesBothNormalizedQuaternionAndActualMatrixActions
import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter Metric MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace ContDiff Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalTheSameBoundedMovingReadingHasASingleCauchySubsequence
open OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall
open OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual
open OriginalOneFixedChartGivesBothNormalizedQuaternionAndActualMatrixActions
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open private sumReading from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingGaugeGainsItsFourthStrongReadingFromTheResidual

local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneUncutWindowKeepsBothSignedReadingsOfTheSameRepresentative

private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private theorem reindexCauchy {G : Type} [UniformSpace G]
    {u : ℕ → G} (hu : CauchySeq u) (t : ℕ → ℕ)
    (ht : (∃ m, ∀ n, t n = m) ∨ Tendsto t atTop atTop) :
    CauchySeq (fun n => u (t n)) := by
  rcases ht with ⟨m, hm⟩ | h
  · rw [show t = fun _ => m from funext hm]
    exact cauchySeq_const _
  · exact hu.comp_tendsto h

private theorem reindexRead {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {x : X} {f : ℕ → X → G} (hf : StrongReadAt k x f)
    (t : ℕ → ℕ) (ht : (∃ m, ∀ n, t n = m) ∨ Tendsto t atTop atTop) :
    StrongReadAt k x (fun n => f (t n)) := by
  intro L
  obtain ⟨r, hr, hsub, hc, ⟨B, hB, hb⟩, hp, u, hu, hj⟩ := hf L
  exact ⟨r, hr, hsub, fun n => hc (t n), ⟨B, hB, fun n => hb (t n)⟩,
    fun z hz => reindexCauchy (hp z hz) t ht, fun n => u (t n),
    fun n => hu (t n), fun l hl => reindexCauchy (hj l hl) t ht⟩

private def eqRead (A : Matrix2) : Q :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

private def unit (q : Q) : Q := ‖q‖⁻¹ • q
private def signedRow (w r : Q) : Q :=
  -((‖w‖⁻¹ • (r - ⟪unit w, r⟫_ℝ • unit w)) * star (unit w))
private def d (f : X → Q) (i : Fin 4) (z : X) : Q :=
  fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))

/-- Only the residual needs a separate shrinking step. The physical coefficients
already have their local readings on the original open set. -/
private theorem choose_one_window
    (O : Set X) (ho : IsOpen O) (hz : (0 : X) ∈ O) (hO : O ⊆ Metric.ball (0 : X) 1)
    (B C T : Fin 4 → ℕ → X → Q) (F : ℕ → X → Q)
    (hb : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (B i))
    (hc : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (C i))
    (ht : ∀ i, StrongReadAt 3 0 (T i))
    (hf : ∀ n, ContDiffOn ℝ 1 (F n) O)
    (hn : ∀ n, ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2)
    (he : ∀ z ∈ O, ∀ n i, d (F n) i z = T i n z - B i n z * F n z + F n z * C i n z) :
    ∃ (σ : ℕ → ℕ) (W : Set X), StrictMono σ ∧ IsOpen W ∧ (0 : X) ∈ W ∧ W ⊆ O ∧
      ∀ x ∈ W, StrongWithRowsAt 3 x (fun n => F (σ n)) ∧
        StrongWithRowsAt 3 x (fun n z => unit (F (σ n) z)) ∧
        ∀ i, StrongReadAt 3 x (fun n z => signedRow (F (σ n) z) (T i (σ n) z)) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ O, ‖F n z‖ ≤ M :=
    ⟨2, by norm_num, fun n z h => (hn n z h).2⟩
  have he₀ : ∀ᶠ z in 𝓝 (0 : X), ∀ n i,
      d (F n) i z = T i n z - B i n z * F n z + F n z * C i n z := by
    filter_upwards [ho.mem_nhds hz] with z h
    exact he z h
  obtain ⟨δ, hδ, hsub, σ, hσ, hp, _, _, _, hr, _, _⟩ :=
    the_same_bounded_moving_reading_has_a_single_cauchy_subsequence
      0 (hO hz) O ho hz B C T F (hb 0 hz) (hc 0 hz) ht hf hbdd he₀
      (fun _ => 1) (fun i => by simpa using ht i)
  let D := Metric.ball (0 : X) δ
  have hDO : D ⊆ O := ball_subset_closedBall.trans hsub
  obtain ⟨L, hL, hLD, hT, _⟩ :=
    one_strong_center_keeps_all_its_finite_readings_on_a_smaller_ball
      (Quaternion ℝ) 3 0 (hO hz) (fun i n => T i (σ n)) hr
      D isOpen_ball (mem_ball_self hδ)
  have hsmall : Metric.ball (0 : X) L ⊆ D := fun _ h => (hLD (ball_subset_closedBall h)).1
  refine ⟨σ, Metric.ball 0 L, hσ, isOpen_ball, mem_ball_self hL, hsmall.trans hDO, ?_⟩
  intro x hx
  have hxD := hsmall hx
  have hxO := hDO hxD
  obtain ⟨hF, _, hP, hA⟩ :=
    the_same_gauge_and_its_normalization_gain_one_order_from_the_actual_residual
      x (hO hxO) D isOpen_ball hxD
      (fun i n => B i (σ n)) (fun i n => C i (σ n)) (fun i n => T i (σ n))
      (fun n => F (σ n))
      (fun i => reindexRead (hb x hxO i) σ (Or.inr hσ.tendsto_atTop))
      (fun i => reindexRead (hc x hxO i) σ (Or.inr hσ.tendsto_atTop))
      (hT x hx) (fun n => (hf (σ n)).mono hDO)
      ⟨2, by norm_num, fun n z h => (hn (σ n) z (hDO h)).2⟩
      (fun z h => hp z (ball_subset_closedBall h))
      (by
        filter_upwards [ho.mem_nhds hxO] with z h
        exact fun n i => he z h (σ n) i)
      ⟨1/2, by norm_num, by
        filter_upwards [ho.mem_nhds hxO] with z h
        exact fun n => (hn (σ n) z h).1⟩
  exact ⟨hF, hP, hA⟩

private theorem signed_product
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1)
    (ρ : Q →L[ℝ] Matrix2) (hm : ∀ p q, ρ (p*q) = ρ p * ρ q)
    (ε : ℝ) (F : ℕ → X → Q) (Y : X → Q) (n : ℕ)
    (hf : StrongWithRowsAt 3 x F)
    (hy : StrongWithRowsAt 3 x (fun _ z => ρ (Y z))) :
    StrongWithRowsAt 3 x (fun _ z => ε • ρ (F n z * Y z)) := by
  have hfix : StrongWithRowsAt 3 x (fun _ => F n) := by
    obtain ⟨⟨U, hu, hxU, hdiff⟩, hread, hder⟩ := hf
    refine ⟨⟨U, hu, hxU, fun _ => hdiff n⟩, ?_, ?_⟩
    · exact reindexRead hread (fun _ => n) (Or.inl ⟨n, fun _ => rfl⟩)
    · intro i
      exact reindexRead (hder i) (fun _ => n) (Or.inl ⟨n, fun _ => rfl⟩)
  obtain ⟨he, _, _, prod, _⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 x hx
  let T : Q →L[ℝ] Matrix2 →L[ℝ] Matrix2 := matrixProduct.comp (ε • ρ)
  refine he _ _ (prod _ _ T hfix hy) ?_
  exact Eventually.of_forall fun z _ => by
    change (ε • ρ (F n z)) * ρ (Y z) = ε • ρ (F n z * Y z)
    rw [hm, smul_mul_assoc]

private theorem signed_equation
    (x v : X) (R : X → Matrix2) (A B : Matrix2)
    (hd : DifferentiableAt ℝ R x)
    (he : fderiv ℝ R x v + B * R x = R x * A) (s : ℝ) :
    fderiv ℝ (fun z => s • R z) x v + B * (s • R x) = (s • R x) * A := by
  change fderiv ℝ (s • R) x v + B * (s • R x) = (s • R x) * A
  rw [(hd.hasFDerivAt.const_smul s).fderiv]
  change s • (fderiv ℝ R x v) + B * (s • R x) = (s • R x) * A
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, he]

/-- The same continuous representative gives the raw germ for an individual
sample and the acted row for a tail. The fixed end sign acts on the left. -/
private theorem raw_and_acted_on_one_subsequence
    (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (hρ : ∀ q : Q,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0))
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q))
    (ε : ℝ) (O : Set X) (ho : IsOpen O) (hz : (0 : X) ∈ O) (hO : O ⊆ Metric.ball (0 : X) 1)
    (A B C : Fin 4 → ℕ → X → Matrix2)
    (T : Fin 4 → ℕ → X → Q) (F Y : ℕ → X → Q)
    (hs : ∀ n, ∀ z ∈ O, ∀ i, B i n z ∈ su2 ∧ C i n z ∈ su2 ∧ A i n z ∈ su2)
    (hb : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (B i n z)))
    (hc : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (C i n z)))
    (ht : ∀ i, StrongReadAt 3 0 (T i))
    (hf : ∀ n, ContDiffOn ℝ 1 (F n) O)
    (hn : ∀ n, ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2)
    (he : ∀ z ∈ O, ∀ n i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
      T i n z - ψ (B i n z) * F n z + F n z * ψ (C i n z))
    (hy : ∀ n, ∀ z ∈ O, DifferentiableAt ℝ (Y n) z ∧ ‖Y n z‖ = 1 ∧
      StrongWithRowsAt 3 z (fun _ y => ρ (Y n y)) ∧
      ∀ i, fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) +
        ψ (C i n z) * Y n z = Y n z * ψ (A i n z)) :
    ∃ (σ : ℕ → ℕ) (W : Set X) (c : Fin 4 → ℕ → X → Matrix2),
      StrictMono σ ∧ IsOpen W ∧ (0 : X) ∈ W ∧ W ⊆ O ∧
      let raw := fun n z => ε • ρ (F (σ n) z * Y (σ n) z)
      let Z := fun n z => ε • ρ ((‖F (σ n) z‖⁻¹ • F (σ n) z) * Y (σ n) z)
      (∀ n, ∀ x ∈ W, StrongWithRowsAt 3 x (fun _ => raw n) ∧
        StrongWithRowsAt 3 x (fun _ => Z n)) ∧
      (∀ x ∈ W, ∀ i, StrongReadAt 3 x (c i)) ∧
      ∀ n, ∀ x ∈ W, ∀ i,
        fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) + c i n x * Z n x =
          Z n x * A i (σ n) x := by
  obtain ⟨_, _, hmul, _, _, hunit, _, hlie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ hρ hψ
  have hsu (q : Q) : ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1 := by
    rw [hunit, Quaternion.normSq_eq_norm_mul_self]
    constructor
    · intro e
      nlinarith [norm_nonneg q]
    · intro e
      rw [e, one_mul]
  have hr (M : Matrix2) (h : M ∈ su2) : ρ (eqRead M) = M := by
    change ρ (⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩ : Q) = M
    rw [← hψ]
    exact (hlie M h).1
  obtain ⟨σ, W, hσ, hw, hxw, hwo, hwin⟩ := choose_one_window O ho hz hO
    (fun i n z => ψ (B i n z)) (fun i n z => ψ (C i n z)) T F hb hc ht hf hn he
  let c := fun i n z => ρ (ψ (B i (σ n) z) + signedRow (F (σ n) z) (T i (σ n) z))
  refine ⟨σ, W, c, hσ, hw, hxw, hwo, ?_, ?_, ?_⟩
  · intro n x hx
    obtain ⟨hF, hP, _⟩ := hwin x hx
    have hyx := (hy (σ n) x (hwo hx)).2.2.1
    exact ⟨signed_product x (hO (hwo hx)) ρ hmul ε (fun m => F (σ m)) (Y (σ n)) n hF hyx,
      signed_product x (hO (hwo hx)) ρ hmul ε (fun m z => unit (F (σ m) z)) (Y (σ n)) n hP hyx⟩
  · intro x hx i L
    have hh := sumReading (hO (hwo hx))
      (reindexRead (hb x (hwo hx) i) σ (Or.inr hσ.tendsto_atTop)) ((hwin x hx).2.2 i)
    exact hh (L.comp ρ)
  · intro n x hx i
    have h := hwo hx
    let k := σ n
    have hfd : DifferentiableAt ℝ (F k) x :=
      ((hf k).differentiableOn (by decide) x h).differentiableAt (ho.mem_nhds h)
    have hne : F k x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn k x h).1)
    obtain ⟨hyd, hy1, _, hye⟩ := hy k x h
    have hfe (j : Fin 4) :
        d (F k) j x + eqRead (B j k x) * F k x - F k x * eqRead (C j k x) = T j k x := by
      have hread (M : Matrix2) : eqRead M = ψ M := (hψ M).symm
      rw [hread, hread, d, he x h k j]
      abel
    have hye' (j : Fin 4) :
        d (Y k) j x + eqRead (C j k x) * Y k x = Y k x * eqRead (A j k x) := by
      have hread (M : Matrix2) : eqRead M = ψ M := (hψ M).symm
      rw [hread, hread]
      exact hye j
    obtain ⟨_, _, _, _, _, _, hmatrix⟩ :=
      one_fixed_chart_gives_both_normalized_quaternion_and_actual_matrix_actions
        x (F k) (Y k) (fun j => A j k x) (fun j => B j k x)
        (fun j => C j k x) (fun j => T j k x) hfd hne hyd hy1 (hs k x h) hfe hye'
    obtain ⟨hd, _, heq⟩ := hmatrix ρ hmul hr hsu
    have hcval : c i n x = B i k x + ρ (signedRow (F k x) (T i k x)) := by
      change ρ (ψ (B i k x) + signedRow (F k x) (T i k x)) = _
      rw [map_add, (hlie _ (hs k x h i).1).1]
    rw [hcval]
    exact signed_equation x (EuclideanSpace.single i (1 : ℝ))
      (fun z => ρ (unit (F k z) * Y k z)) (A i k x)
      (B i k x + ρ (signedRow (F k x) (T i k x))) hd (heq i) ε

theorem one_uncut_window_keeps_both_signed_readings_of_the_same_representative :
  ∀ (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
    ∀ (ε : ℝ) (O : Set X), IsOpen O → (0 : X) ∈ O → O ⊆ Metric.ball (0 : X) 1 →
    ∀ (A B C : Fin 4 → ℕ → X → Matrix2)
    (T : Fin 4 → ℕ → X → Q) (F Y : ℕ → X → Q),
    (∀ n, ∀ z ∈ O, ∀ i, B i n z ∈ su2 ∧ C i n z ∈ su2 ∧ A i n z ∈ su2) →
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (B i n z))) →
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (C i n z))) →
    (∀ i, StrongReadAt 3 0 (T i)) →
    (∀ n, ContDiffOn ℝ 1 (F n) O) →
    (∀ n, ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) →
    (∀ z ∈ O, ∀ n i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
      T i n z - ψ (B i n z) * F n z + F n z * ψ (C i n z)) →
    (∀ n, ∀ z ∈ O, DifferentiableAt ℝ (Y n) z ∧ ‖Y n z‖ = 1 ∧
      StrongWithRowsAt 3 z (fun _ y => ρ (Y n y)) ∧
      ∀ i, fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) +
        ψ (C i n z) * Y n z = Y n z * ψ (A i n z)) →
    ∀ (raw₀ g₀ : ℕ × ℕ → X → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set X) (χ : X → X) (A : X → Q ≃ₗᵢ[ℝ] Q)
        (F Y : X → Q), IsOpen V →
      (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => A z u) V) →
      ContinuousOn F V → ContinuousOn Y V →
      (∀ z ∈ V, ‖Y z‖ = 1) →
      (∀ᵐ z ∂volume.restrict V, F z = A z (raw₀ n (χ z)) * (Y z)⁻¹) →
      ContinuousOn (g₀ n ∘ χ) V ∧ ContinuousOn (g₀ n) (χ '' V) ∧
      (g₀ n =ᵐ[volume.restrict (χ '' V)] raw₀ n) ∧
      ∀ z ∈ V, A z (g₀ n (χ z)) = F z * Y z ∧ ‖g₀ n (χ z)‖ = ‖F z‖ ∧
        (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z =
          ‖A z (g₀ n (χ z))‖⁻¹ • A z (g₀ n (χ z)))) →
    ∀ (m : ℕ → ℕ × ℕ) (V : Set X) (χ : X → X) (Eact : X → Q ≃ₗᵢ[ℝ] Q),
    IsOpen V → V ⊆ O →
    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
    (∀ u : Q, ContinuousOn (fun z => Eact z u) V) →
    (∀ n, ∀ᵐ z ∂volume.restrict V, F n z = Eact z (raw₀ (m n) (χ z)) * (Y n z)⁻¹) →
    ∃ (σ : ℕ → ℕ) (W : Set X) (c : Fin 4 → ℕ → X → Matrix2),
      StrictMono σ ∧ IsOpen W ∧ (0 : X) ∈ W ∧ W ⊆ O ∧
      let raw := fun n z => ε • ρ (F (σ n) z * Y (σ n) z)
      let Z := fun n z => ε • ρ ((‖F (σ n) z‖⁻¹ • F (σ n) z) * Y (σ n) z)
      (∀ n, ∀ x ∈ W, StrongWithRowsAt 3 x (fun _ => raw n) ∧
        StrongWithRowsAt 3 x (fun _ => Z n)) ∧
      (∀ x ∈ W, ∀ i, StrongReadAt 3 x (c i)) ∧
      (∀ n, ∀ x ∈ W, ∀ i,
        fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) + c i n x * Z n x =
          Z n x * A i (σ n) x) ∧
      ∀ n,
        ContinuousOn (g₀ (m (σ n)) ∘ χ) V ∧
        ContinuousOn (g₀ (m (σ n))) (χ '' V) ∧
        (g₀ (m (σ n)) =ᵐ[volume.restrict (χ '' V)] raw₀ (m (σ n))) ∧
        ∀ z ∈ W ∩ V,
          let q := Eact z (g₀ (m (σ n)) (χ z))
          q = F (σ n) z * Y (σ n) z ∧ ‖q‖ = ‖F (σ n) z‖ ∧
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ε • ρ q ∧ Z n z = ε • ρ (‖q‖⁻¹ • q) := by
  intro ρ ψ hρ hψ ε O ho hz hO A B C T F Y hs hb hc ht hf hn he hy
    raw₀ g₀ hglobal m V χ Eact hv hvo hχ hact hae
  obtain ⟨σ, W, c, hσ, hw, hzero, hwo, hrows, hcoeff, heq⟩ :=
    raw_and_acted_on_one_subsequence ρ ψ hρ hψ ε O ho hz hO A B C T F Y
      hs hb hc ht hf hn he hy
  refine ⟨σ, W, c, hσ, hw, hzero, hwo, hrows, hcoeff, heq, ?_⟩
  intro n
  have hY : ContinuousOn (Y (σ n)) V := fun z h =>
    (hy (σ n) z (hvo h)).1.continuousAt.continuousWithinAt
  obtain ⟨hcomp, himage, hraw, hpoint⟩ :=
    hglobal (m (σ n)) V χ Eact (F (σ n)) (Y (σ n)) hv hχ hact
      ((hf (σ n)).continuousOn.mono hvo) hY
      (fun z h => (hy (σ n) z (hvo h)).2.1) (hae (σ n))
  refine ⟨hcomp, himage, hraw, ?_⟩
  intro z hzv
  obtain ⟨hp, hnorm, hnormalized⟩ := hpoint z hzv.2
  have hq : ‖Eact z (g₀ (m (σ n)) (χ z))‖ = ‖F (σ n) z‖ :=
    ((Eact z).norm_map _).trans hnorm
  obtain ⟨hl, hu⟩ := hn (σ n) z (hwo hzv.1)
  have hne : F (σ n) z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)
  exact ⟨hp, hq, hl.trans_eq hq.symm, hq.trans_le hu,
    congrArg (fun q => ε • ρ q) hp.symm, congrArg (fun q => ε • ρ q) (hnormalized hne)⟩

private theorem checkedExpected :
  ∀ (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
    ∀ (ε : ℝ) (O : Set X), IsOpen O → (0 : X) ∈ O → O ⊆ Metric.ball (0 : X) 1 →
    ∀ (A B C : Fin 4 → ℕ → X → Matrix2)
    (T : Fin 4 → ℕ → X → Q) (F Y : ℕ → X → Q),
    (∀ n, ∀ z ∈ O, ∀ i, B i n z ∈ su2 ∧ C i n z ∈ su2 ∧ A i n z ∈ su2) →
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (B i n z))) →
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ (C i n z))) →
    (∀ i, StrongReadAt 3 0 (T i)) →
    (∀ n, ContDiffOn ℝ 1 (F n) O) →
    (∀ n, ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2) →
    (∀ z ∈ O, ∀ n i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
      T i n z - ψ (B i n z) * F n z + F n z * ψ (C i n z)) →
    (∀ n, ∀ z ∈ O, DifferentiableAt ℝ (Y n) z ∧ ‖Y n z‖ = 1 ∧
      StrongWithRowsAt 3 z (fun _ y => ρ (Y n y)) ∧
      ∀ i, fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) +
        ψ (C i n z) * Y n z = Y n z * ψ (A i n z)) →
    ∀ (raw₀ g₀ : ℕ × ℕ → X → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set X) (χ : X → X) (A : X → Q ≃ₗᵢ[ℝ] Q)
        (F Y : X → Q), IsOpen V →
      (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => A z u) V) →
      ContinuousOn F V → ContinuousOn Y V →
      (∀ z ∈ V, ‖Y z‖ = 1) →
      (∀ᵐ z ∂volume.restrict V, F z = A z (raw₀ n (χ z)) * (Y z)⁻¹) →
      ContinuousOn (g₀ n ∘ χ) V ∧ ContinuousOn (g₀ n) (χ '' V) ∧
      (g₀ n =ᵐ[volume.restrict (χ '' V)] raw₀ n) ∧
      ∀ z ∈ V, A z (g₀ n (χ z)) = F z * Y z ∧ ‖g₀ n (χ z)‖ = ‖F z‖ ∧
        (F z ≠ 0 → (‖F z‖⁻¹ • F z) * Y z =
          ‖A z (g₀ n (χ z))‖⁻¹ • A z (g₀ n (χ z)))) →
    ∀ (m : ℕ → ℕ × ℕ) (V : Set X) (χ : X → X) (Eact : X → Q ≃ₗᵢ[ℝ] Q),
    IsOpen V → V ⊆ O →
    (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
    (∀ u : Q, ContinuousOn (fun z => Eact z u) V) →
    (∀ n, ∀ᵐ z ∂volume.restrict V, F n z = Eact z (raw₀ (m n) (χ z)) * (Y n z)⁻¹) →
    ∃ (σ : ℕ → ℕ) (W : Set X) (c : Fin 4 → ℕ → X → Matrix2),
      StrictMono σ ∧ IsOpen W ∧ (0 : X) ∈ W ∧ W ⊆ O ∧
      let raw := fun n z => ε • ρ (F (σ n) z * Y (σ n) z)
      let Z := fun n z => ε • ρ ((‖F (σ n) z‖⁻¹ • F (σ n) z) * Y (σ n) z)
      (∀ n, ∀ x ∈ W, StrongWithRowsAt 3 x (fun _ => raw n) ∧
        StrongWithRowsAt 3 x (fun _ => Z n)) ∧
      (∀ x ∈ W, ∀ i, StrongReadAt 3 x (c i)) ∧
      (∀ n, ∀ x ∈ W, ∀ i,
        fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) + c i n x * Z n x =
          Z n x * A i (σ n) x) ∧
      ∀ n,
        ContinuousOn (g₀ (m (σ n)) ∘ χ) V ∧
        ContinuousOn (g₀ (m (σ n))) (χ '' V) ∧
        (g₀ (m (σ n)) =ᵐ[volume.restrict (χ '' V)] raw₀ (m (σ n))) ∧
        ∀ z ∈ W ∩ V,
          let q := Eact z (g₀ (m (σ n)) (χ z))
          q = F (σ n) z * Y (σ n) z ∧ ‖q‖ = ‖F (σ n) z‖ ∧
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ε • ρ q ∧ Z n z = ε • ρ (‖q‖⁻¹ • q) := one_uncut_window_keeps_both_signed_readings_of_the_same_representative

end KnotHolonomy.ProofExecution20261113.OriginalOneUncutWindowKeepsBothSignedReadingsOfTheSameRepresentative

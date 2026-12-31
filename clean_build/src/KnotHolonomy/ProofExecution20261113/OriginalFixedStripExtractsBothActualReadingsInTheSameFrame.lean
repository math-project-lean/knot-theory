import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound
import KnotHolonomy.ProofExecution20261113.OriginalOneUncutWindowKeepsBothSignedReadingsOfTheSameRepresentative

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
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open OriginalBothPhysicalTestsGiveTheSameStrongWordAndOneLowerBound
open OriginalOneUncutWindowKeepsBothSignedReadingsOfTheSameRepresentative
open private fixedRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalOneUncutWindowKeepsBothSignedReadingsOfTheSameRepresentative

local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedStripExtractsBothActualReadingsInTheSameFrame

private theorem extend_half_two
    (O W : Set E4) (hO : IsOpen O)
    (hmeas : ∀ᵐ z ∂(volume : Measure E4).restrict O, z ∈ W)
    (F : E4 → Q) (hc : ContinuousOn F O)
    (h : ∀ z ∈ O ∩ W, (1 : ℝ) / 2 ≤ ‖F z‖ ∧ ‖F z‖ ≤ 2) :
    ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F z‖ ∧ ‖F z‖ ≤ 2 := by
  let f := fun z => max ((1 : ℝ) / 2) (min ‖F z‖ 2)
  have hae : f =ᵐ[volume.restrict O] fun z => ‖F z‖ := by
    filter_upwards [ae_restrict_mem hO.measurableSet, hmeas] with z hz hw
    obtain ⟨hl, hr⟩ := h z ⟨hz,hw⟩
    exact (congrArg (max ((1 : ℝ)/2)) (min_eq_left hr)).trans (max_eq_right hl)
  have he : EqOn f (fun z => ‖F z‖) O :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hae hO
      (continuousOn_const.sup (hc.norm.inf continuousOn_const)) hc.norm
  intro z hz
  have h₀ : f z = ‖F z‖ := he hz
  rw [← h₀]
  exact ⟨le_max_left ((1 : ℝ) / 2) (min ‖F z‖ 2),
    max_le (show (1 : ℝ) / 2 ≤ 2 by norm_num) (min_le_right ‖F z‖ 2)⟩

private theorem signed_values
    (ρ : Q →L[ℝ] Matrix2) (S : Q ≃ₗᵢ[ℝ] Q) (ε : ℝ) (hε : |ε| = 1) (q : Q) :
    ‖ε • q‖ = ‖S q‖ ∧
    ε • ρ (S q) = ρ (S (ε • q)) ∧
    ε • ρ (‖S q‖⁻¹ • S q) = ρ (S (‖ε • q‖⁻¹ • ε • q)) := by
  have hn : ‖ε • q‖ = ‖S q‖ := by
    rw [norm_smul, Real.norm_eq_abs, hε, one_mul, S.norm_map]
  refine ⟨hn, ?_, ?_⟩
  · rw [map_smul, map_smul]
  · rw [hn]
    simp only [map_smul]
    exact smul_comm ε ‖S q‖⁻¹ (ρ (S q))

private theorem normalized_frame
    (ρ : Q →L[ℝ] Matrix2)
    (hunit : ∀ v, ρ v ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq v = 1)
    (S : Q ≃ₗᵢ[ℝ] Q) (q : Q) (raw Z : Matrix2)
    (hlo : (1 : ℝ) / 2 ≤ ‖q‖)
    (hr : raw = ρ (S q)) (hz : Z = ρ (S (‖q‖⁻¹ • q))) :
    ‖q‖ ≠ 0 ∧
    ‖q‖⁻¹ • S q = S (‖q‖⁻¹ • q) ∧
    Z = ‖q‖⁻¹ • raw ∧
    Z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hpos : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hlo
  have hscale : ‖q‖⁻¹ • S q = S (‖q‖⁻¹ • q) := (map_smul S _ _).symm
  have hnorm : ‖S (‖q‖⁻¹ • q)‖ = 1 := by
    rw [S.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  refine ⟨hpos.ne', hscale, ?_, ?_⟩
  · rw [hz, hr, ← hscale, map_smul]
  · rw [hz, hunit, Quaternion.normSq_eq_norm_mul_self, hnorm, one_mul]

/-- Lower and upper bounds are read on the genuine open end. Nothing is
assumed about the representative on the artificial normal axis. -/
theorem fixed_strip_extracts_both_actual_readings :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U T : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : E4) R₀ ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
        (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ z ∈ T, ∀ i, StrongReadAt 3 z (C i)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set E4, IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure E4).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 (volume.restrict U)) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : E4 → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
  ∀ (ρ₀ : Q →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    (∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
      (∀ n, ∀ z ∈ T, StrongWithRowsAt 3 z (fun _ y => ρ₀ (Y n y))) →
    ∀ (raw₀ g₀ : ℕ × ℕ → E4 → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Q ≃ₗᵢ[ℝ] Q)
        (F Y : E4 → Q), IsOpen V →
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
    ∀ (sign : ℝ) (m : ℕ → ℕ × ℕ) (W : Set E4)
      (χ : E4 → E4) (Eact : E4 → Q ≃ₗᵢ[ℝ] Q),
      |sign| = 1 → IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
      (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => Eact z u) W) →
      (∀ n, w n =ᵐ[volume.restrict U] fun z => Eact z (raw₀ (m n) (χ z))) →
      (∀ n, ∀ z ∈ W, (1 : ℝ) / 2 ≤ ‖g₀ (m n) (χ z)‖ ∧ ‖g₀ (m n) (χ z)‖ ≤ 2) →
      ∃ (s : ℕ → ℕ) (D : Set E4) (raw Z : ℕ → E4 → Matrix2) (c : Fin 4 → ℕ → E4 → Matrix2),
        StrictMono s ∧ IsOpen D ∧ (0 : E4) ∈ D ∧ D ⊆ U ∧
        (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => raw n) ∧
          StrongWithRowsAt 3 z (fun _ => Z n)) ∧
        (∀ z ∈ D, ∀ i, StrongReadAt 3 z (c i)) ∧
        (∀ n, ∀ z ∈ D, ∀ i, fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) +
          c i n z * Z n z = Z n z * ρ₀ (Aq (s n) i z)) ∧
        ∀ n, ∀ z ∈ D ∩ W,
          let q := sign • g₀ (m (s n)) (χ z)
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ρ₀ (Eact z q) ∧ Z n z = ρ₀ (Eact z (‖q‖⁻¹ • q)) ∧
          ‖q‖ ≠ 0 ∧
          ‖q‖⁻¹ • Eact z q = Eact z (‖q‖⁻¹ • q) ∧
          Z n z = ‖q‖⁻¹ • raw n z ∧
          Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro split normal Zaxis U T hU hzero hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos
    hB hBre hH₀ hρ₀ d D hflat C Aq Y hC hc hcont hY ha r' w V μ hμ hr hw htests
    E₀ M hM hbound ρ₀ ψ₀ hread hψ hYfix raw₀ g₀ hglobal
    sign m W χ Eact hsign hW hWU hWvol hχ hact hwraw hsize
  let basis : OrthonormalBasis (Fin 4) ℝ Q :=
    OrthonormalBasis.ofRepr Quaternion.linearIsometryEquivTuple
  let coord : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv
  obtain ⟨σ, δ, T', F, hσ, hδ, hδU, hT', _, hF, _⟩ :=
    both_physical_tests_give_the_same_strong_word_and_one_lower_bound
      split U T hU hzero hUT hTB R₀ hR₀ hbox ε hε H ρ B hH hpos hρ hρpos hB hBre hH₀ hρ₀
      hflat C basis coord Aq Y hC
        (fun n j => ⟨(hcont n j).1, (hcont n j).2.1, fun z hz => ((hcont n j).2.2 z hz).2⟩)
      hY ha r' w hμ (fun n i => (show MemLp (r' n i) 2 μ from by rw [hμ]; exact hr n i)) hw htests M hM hbound
      (fun _ => 1) (Or.inl (fun _ => rfl))
  let O := Metric.ball (0 : E4) δ
  have hO : IsOpen O := Metric.isOpen_ball
  have h0 : (0 : E4) ∈ O := Metric.mem_ball_self hδ
  have hOT : O ⊆ T := hδU.trans hUT
  have hV' : IsOpen (O ∩ W) := hO.inter hW
  have hχ' : ∀ z ∈ O ∩ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible :=
    fun z hz => hχ z hz.2
  have hact' : ∀ u : Q, ContinuousOn (fun z => Eact z u) (O ∩ W) :=
    fun u => (hact u).mono Set.inter_subset_right
  have hrep : ∀ n, ∀ᵐ z ∂volume.restrict (O ∩ W),
      F n z = Eact z (raw₀ (m (σ n)) (χ z)) * (Y (σ n) z)⁻¹ := by
    intro n
    have hms : O ∩ W ⊆ U := Set.inter_subset_right.trans hWU
    filter_upwards [
      ae_mono (Measure.restrict_mono (show O ∩ W ⊆ O from Set.inter_subset_left) le_rfl) (hF n).1,
      ae_mono (Measure.restrict_mono hms le_rfl) (hwraw (σ n))] with z hz he
    exact hz.trans (congrArg (fun x => x * (Y (σ n) z)⁻¹) he)
  have hnorm : ∀ n, ∀ z ∈ O, (1 : ℝ) / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2 := by
    intro n
    have hmem : ∀ᵐ z ∂(volume : Measure E4).restrict U, z ∈ W := by
      rw [← hWvol]
      exact ae_restrict_mem hW.measurableSet
    have hcF : ContinuousOn (F n) O := (hF n).2.1.continuousOn
    have hg := hglobal (m (σ n)) (O ∩ W) χ Eact (F n) (Y (σ n)) hV' hχ' hact'
      (hcF.mono Set.inter_subset_left)
      ((hY (σ n)).1.continuousOn.mono (Set.inter_subset_left.trans hOT))
      (fun z hz => ((hY (σ n)).2 z (hOT hz.1)).1) (hrep n)
    refine extend_half_two O W hO (ae_mono (Measure.restrict_mono hδU le_rfl) hmem) (F n) hcF ?_
    intro z hz
    rw [← (hg.2.2.2 z hz).2.1]
    exact hsize (σ n) z hz.2
  obtain ⟨_, hψρ, _, _, _, hunit, hlie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hread hψ
  let A₁ := fun i n z => ρ₀ (Aq (σ n) i z)
  let B₁ := fun i (_ : ℕ) z => ρ₀ (B i z)
  let C₁ := fun i n z => ρ₀ (C i (σ n) z)
  have hs : ∀ n, ∀ z ∈ O, ∀ i, B₁ i n z ∈ su2 ∧ C₁ i n z ∈ su2 ∧ A₁ i n z ∈ su2 := by
    intro n z hz i
    obtain ⟨hAr, hCr⟩ := (hcont (σ n) i).2.2 z (hOT hz)
    exact ⟨(hlie _).mpr (hBre i z (hOT hz)), (hlie _).mpr hCr, (hlie _).mpr hAr⟩
  have hbg : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ₀ (B₁ i n z)) := by
    intro x hx i
    have hx' : x ∈ Metric.ball (0 : E4) 1 := hTB (hOT hx)
    simpa only [B₁, hψρ] using fixedRead hx' 3 (B i) hO hx ((hB i).mono hOT)
  have hcg : ∀ x ∈ O, ∀ i, StrongReadAt 3 x (fun n z => ψ₀ (C₁ i n z)) := by
    intro x hx i
    simpa only [C₁, hψρ] using reindexRead (hc x (hOT hx) i) σ (.inr hσ.tendsto_atTop)
  have heqF : ∀ z ∈ O, ∀ n i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
      T' i n z - ψ₀ (B₁ i n z) * F n z + F n z * ψ₀ (C₁ i n z) := by
    intro z hz n i
    simpa only [B₁, C₁, hψρ] using (hF n).2.2 i z hz
  have heqY : ∀ n, ∀ z ∈ O, DifferentiableAt ℝ (Y (σ n)) z ∧ ‖Y (σ n) z‖ = 1 ∧
      StrongWithRowsAt 3 z (fun _ y => ρ₀ (Y (σ n) y)) ∧
      ∀ i, fderiv ℝ (Y (σ n)) z (EuclideanSpace.single i (1 : ℝ)) +
        ψ₀ (C₁ i n z) * Y (σ n) z = Y (σ n) z * ψ₀ (A₁ i n z) := by
    intro n z hz
    have hd := (((hY (σ n)).1.mono hOT).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    obtain ⟨hy, heq⟩ := (hY (σ n)).2 z (hOT hz)
    refine ⟨hd, hy, hYfix (σ n) z (hOT hz), ?_⟩
    intro i
    simpa only [C₁, A₁, hψρ, d] using heq i
  obtain ⟨s, D₁, c, hmono, hd, hz, hsub, hrows, hc₀, heq, hg⟩ :=
    one_uncut_window_keeps_both_signed_readings_of_the_same_representative
      ρ₀ ψ₀ hread hψ sign O hO h0 (hOT.trans hTB) A₁ B₁ C₁ T' F (Y ∘ σ)
      hs hbg hcg (fun i => (hT' i).1) (fun n => (hF n).2.1) hnorm heqF heqY
      raw₀ g₀ hglobal (m ∘ σ) (O ∩ W) χ Eact hV' Set.inter_subset_left hχ' hact' hrep
  let raw := fun n z => sign • ρ₀ (F (s n) z * Y (σ (s n)) z)
  let Z := fun n z => sign • ρ₀ ((‖F (s n) z‖⁻¹ • F (s n) z) * Y (σ (s n)) z)
  refine ⟨σ ∘ s, D₁, raw, Z, c, hσ.comp hmono, hd, hz, hsub.trans hδU, hrows, hc₀, heq, ?_⟩
  intro n z hz' q
  obtain ⟨_, _, hlo, hhi, hr', hz₁⟩ := (hg n).2.2.2 z ⟨hz'.1, hsub hz'.1, hz'.2⟩
  obtain ⟨hqn, hs₁, hs₂⟩ := signed_values ρ₀ (Eact z) sign hsign (g₀ (m (σ (s n))) (χ z))
  have hlow : (1 : ℝ) / 2 ≤ ‖q‖ := hlo.trans hqn.ge
  have hraw : raw n z = ρ₀ (Eact z q) := hr'.trans hs₁
  have hZ : Z n z = ρ₀ (Eact z (‖q‖⁻¹ • q)) := hz₁.trans hs₂
  exact ⟨hlow, hqn.le.trans hhi, hraw, hZ,
    normalized_frame ρ₀ hunit (Eact z) q (raw n z) (Z n z) hlow hraw hZ⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    ∀ (U T : Set E4), IsOpen U → (0 : E4) ∈ U → U ⊆ T → T ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall (0 : E4) R₀ ⊆
      {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ ε : ℝ, |ε| = 1 →
    ∀ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
      ContDiffOn ℝ ∞ H T → (∀ x ∈ T, (H x).PosDef) →
      ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
      (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
      H 0 = 1 → ρ 0 = 1 →
      let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
        fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
      let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
        (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
          d i v x + B i x * v x - v x * A i x
      (∀ x ∈ T, ∀ i j,
        d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) →
      ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
        (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
      (∀ j, StrongReadAt 3 0 (C j)) →
      (∀ z ∈ T, ∀ i, StrongReadAt 3 z (C i)) →
      (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
        ∀ z ∈ T, (Aq n j z).re = 0 ∧ (C j n z).re = 0) →
      (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
        ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) →
      (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
        let R := fun z i j =>
          a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
        (∀ O : Set E4, IsOpen O → O ⊆ T →
          ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (Aq n j) (a i j) i) ∧
        (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
          R z (pairFirst p) (pairSecond p) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
              R z (pairFirst q) (pairSecond q)) = 0)) →
      ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ) (w : ℕ → E4 → Quaternion ℝ),
      let V := U \ Z
      let μ := (volume : Measure E4).restrict V
      μ = volume.restrict U →
      (∀ n i, MemLp (r' n i) 2 (volume.restrict U)) → (∀ n, MemLp (w n) 2 μ) →
      (∀ n (φ : E4 → Quaternion ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w n x, D (Aq n) i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
          ⟪r' n i x, D (Aq n) j φ x⟫_ℝ ∂μ) = 0) →
      let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict U)).toReal
      ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ n ≤ M) →
  ∀ (ρ₀ : Q →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Q),
    (∀ q : Q,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    (∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) →
      (∀ n, ∀ z ∈ T, StrongWithRowsAt 3 z (fun _ y => ρ₀ (Y n y))) →
    ∀ (raw₀ g₀ : ℕ × ℕ → E4 → Q),
    (∀ n : ℕ × ℕ, ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Q ≃ₗᵢ[ℝ] Q)
        (F Y : E4 → Q), IsOpen V →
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
    ∀ (sign : ℝ) (m : ℕ → ℕ × ℕ) (W : Set E4)
      (χ : E4 → E4) (Eact : E4 → Q ≃ₗᵢ[ℝ] Q),
      |sign| = 1 → IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
      (∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
      (∀ u : Q, ContinuousOn (fun z => Eact z u) W) →
      (∀ n, w n =ᵐ[volume.restrict U] fun z => Eact z (raw₀ (m n) (χ z))) →
      (∀ n, ∀ z ∈ W, (1 : ℝ) / 2 ≤ ‖g₀ (m n) (χ z)‖ ∧ ‖g₀ (m n) (χ z)‖ ≤ 2) →
      ∃ (s : ℕ → ℕ) (D : Set E4) (raw Z : ℕ → E4 → Matrix2) (c : Fin 4 → ℕ → E4 → Matrix2),
        StrictMono s ∧ IsOpen D ∧ (0 : E4) ∈ D ∧ D ⊆ U ∧
        (∀ n, ∀ z ∈ D, StrongWithRowsAt 3 z (fun _ => raw n) ∧
          StrongWithRowsAt 3 z (fun _ => Z n)) ∧
        (∀ z ∈ D, ∀ i, StrongReadAt 3 z (c i)) ∧
        (∀ n, ∀ z ∈ D, ∀ i, fderiv ℝ (Z n) z (EuclideanSpace.single i (1 : ℝ)) +
          c i n z * Z n z = Z n z * ρ₀ (Aq (s n) i z)) ∧
        ∀ n, ∀ z ∈ D ∩ W,
          let q := sign • g₀ (m (s n)) (χ z)
          (1 : ℝ) / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 ∧
          raw n z = ρ₀ (Eact z q) ∧ Z n z = ρ₀ (Eact z (‖q‖⁻¹ • q)) ∧
          ‖q‖ ≠ 0 ∧
          ‖q‖⁻¹ • Eact z q = Eact z (‖q‖⁻¹ • q) ∧
          Z n z = ‖q‖⁻¹ • raw n z ∧
          Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fixed_strip_extracts_both_actual_readings

end KnotHolonomy.ProofExecution20261113.OriginalFixedStripExtractsBothActualReadingsInTheSameFrame

import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitHasItsActualThirdWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombRaisesItsActualOrderedWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)

def ExpectedActualStoredFlatCoulombLimitIsSmoothOnItsSamePhysicalWindow : Prop :=
  ∀ {K U P : Set E4} {d : ℕ} (basis : OrthonormalBasis (Fin d) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K d),
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    NativeCoulombLimitOf U P basis stage L →
    ∀ i : Fin 4, ContDiffOn ℝ ∞ (nativeLimitValue basis L i) U

open Filter
open scoped NNReal
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitOrderedJet the_same_actual_atlas_limit_has_its_native_strong_six_read)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalStoredCoulombLimitHasItsActualThirdWeakJet
  (ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet)
open OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore
  (ExpectedActualLocalOrderedWeakRowsHaveTheirSameSupportedSmoothCore)
open OriginalStoredFlatCoulombRaisesItsActualOrderedWeakJet
  (ExpectedActualStoredFlatCoulombRaisesItsSameOrderedWeakJet)
open OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative
  (ExpectedActualStrongOrderedSobolevRowsHaveTheirSameSmoothRepresentative)

set_option maxHeartbeats 16000000

private def baseWords (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (H : Fin 4 → Fin 4 → Fin 4 → E4 → V)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → V) :
    List (Fin 4) → Fin 4 → E4 → V
  | [] => A
  | [i] => J i
  | [j, i] => H i j
  | [k, j, i] => T i j k
  | _ => fun _ _ => 0

private theorem baseWords_memLp {O : Set E4} {A : Fin 4 → E4 → V}
    {J : Fin 4 → Fin 4 → E4 → V} {H : Fin 4 → Fin 4 → Fin 4 → E4 → V}
    {T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → V}
    (hA : OriginalNativeAffineWeakRows O O A J)
    (hJ : ∀ i, OriginalNativeAffineWeakRows O O (J i) (H i))
    (hH : ∀ i j, OriginalNativeAffineWeakRows O O (H i j) (T i j)) :
    ∀ s : List (Fin 4), s.length ≤ 3 → ∀ i,
      MemLp (baseWords A J H T s i) 2 (volume.restrict O) := by
  intro s hs i
  cases s with
  | nil => exact hA.1 i
  | cons a s =>
    cases s with
    | nil => exact hA.2.1 a i
    | cons b s =>
      cases s with
      | nil => exact (hJ b).2.1 a i
      | cons c s =>
        cases s with
        | nil => exact (hH c b).2.1 a i
        | cons e s => simp only [List.length_cons] at hs; omega

private theorem baseWords_weak {O : Set E4} {A : Fin 4 → E4 → V}
    {J : Fin 4 → Fin 4 → E4 → V} {H : Fin 4 → Fin 4 → Fin 4 → E4 → V}
    {T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → V}
    (hA : OriginalNativeAffineWeakRows O O A J)
    (hJ : ∀ i, OriginalNativeAffineWeakRows O O (J i) (H i))
    (hH : ∀ i j, OriginalNativeAffineWeakRows O O (H i j) (T i j)) :
    ∀ s : List (Fin 4), s.length < 3 →
      OriginalNativeAffineWeakRows O O (baseWords A J H T s) (fun i => baseWords A J H T (i :: s)) := by
  intro s hs
  cases s with
  | nil => exact hA
  | cons a s =>
    cases s with
    | nil => exact hJ a
    | cons b s =>
      cases s with
      | nil => exact hH b a
      | cons c s => simp only [List.length_cons] at hs; omega

private theorem higherWords
    (third : ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet)
    (raise : ExpectedActualStoredFlatCoulombRaisesItsSameOrderedWeakJet)
    {K U P : Set E4} {d : ℕ} (basis : OrthonormalBasis (Fin d) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K d) (x : E4)
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) (hUB : U ⊆ Ball)
    (hL : NativeCoulombLimitOf U P basis stage L) (hx : x ∈ U) :
    ∃ (base : List (Fin 4) → Fin 4 → E4 → V), base [] = nativeLimitValue basis L ∧
      ∀ n : ℕ, ∃ (R : ℝ) (J : List (Fin 4) → Fin 4 → E4 → V),
        let W := Metric.ball x R
        0 < R ∧ Metric.closedBall x R ⊆ U ∧
        (∀ s, s.length ≤ 3 → J s = base s) ∧
        (∀ s, s.length ≤ n + 3 → ∀ i, MemLp (J s i) 2 (volume.restrict W)) ∧
        (∀ s, s.length < n + 3 → OriginalNativeAffineWeakRows W W (J s) (fun i => J (i :: s))) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU x hx
  have hHalfU : Metric.closedBall x (ρ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρU
  have hxHalf : x ∈ Metric.ball x (ρ / 2) := Metric.mem_ball_self (by linarith)
  obtain ⟨r, H, T, hr, hrW, hAJ, _, hJH, hHT⟩ :=
    third basis stage L x hK hU hUK hUB (isCompact_closedBall _ _) hHalfU
      Metric.isOpen_ball Metric.ball_subset_closedBall hxHalf hL
  let base := baseWords (nativeLimitValue basis L) (nativeLimitOrderedJet basis L) H T
  have rU : Metric.closedBall x r ⊆ U :=
    hrW.trans (Metric.ball_subset_closedBall.trans hHalfU)
  have hBase : base [] = nativeLimitValue basis L := rfl
  refine ⟨base, hBase, ?_⟩
  intro n
  induction n with
  | zero =>
    exact ⟨r, base, hr, rU, (fun _ _ => rfl), baseWords_memLp hAJ hJH hHT,
      baseWords_weak hAJ hJH hHT⟩
  | succ n ih =>
    obtain ⟨R, J, hR, hRU, hBaseJ, hMem, hRows⟩ := ih
    have hJ : J [] = nativeLimitValue basis L := (hBaseJ [] (by simp)).trans hBase
    obtain ⟨J', hKeep, hMem', hRows'⟩ := raise basis stage L x R (n + 3) J hK hU hUK hUB
      hR hRU (by omega) hL hJ hMem hRows
    have hR' : 0 < R / 4 := by linarith
    have hR'U : Metric.closedBall x (R / 4) ⊆ U :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans hRU
    exact ⟨R / 4, J', hR', hR'U, fun s hs => (hKeep s (by omega)).trans (hBaseJ s hs),
      fun s hs => hMem' s (by omega), fun s hs => hRows' s (by omega)⟩

private theorem map_native_row {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Set E4} {A : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (B : V →L[ℝ] E) (h : OriginalNativeAffineWeakRows W W A J) (j i : Fin 4) :
    weakSixLocalDirection W (fun x => B (A i x)) (fun x => B (J j i x)) j := by
  intro φ hφ hφc hφW
  let μ : Measure E4 := volume.restrict W
  let dφ : E4 → ℝ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by
    change (((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num⟩
  have hφ₂ : MemLp φ 2 μ :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc (μ := volume)).mono_measure Measure.restrict_le_self
  have hdφ : ContDiff ℝ ∞ dφ :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdφc : HasCompactSupport dφ := hφc.fderiv_apply ℝ (S4StereographicMetric.basis j)
  have hdφ₂ : MemLp dφ 2 μ :=
    (hdφ.continuous.memLp_of_hasCompactSupport hdφc (μ := volume)).mono_measure Measure.restrict_le_self
  have hL : Integrable (fun x => φ x • J j i x) μ :=
    memLp_one_iff_integrable.mp (hφ₂.smul (h.2.1 j i))
  have hR : Integrable (fun x => dφ x • A i x) μ :=
    memLp_one_iff_integrable.mp (hdφ₂.smul (h.1 i))
  change (∫ x, φ x • B (J j i x) ∂μ) = -(∫ x, dφ x • B (A i x) ∂μ)
  calc
    _ = B (∫ x, φ x • J j i x ∂μ) := by
      simpa only [Function.comp_apply, map_smul] using B.integral_comp_comm hL
    _ = -B (∫ x, dφ x • A i x ∂μ) := by
      rw [← map_neg]
      exact congrArg B (h.2.2 φ hφ hφc hφW j i)
    _ = _ := by
      congr 1
      simpa only [Function.comp_apply, map_smul] using (B.integral_comp_comm hR).symm

private theorem smooth_same_window
    (third : ExpectedActualStoredFlatCoulombLimitHasItsSameLocalThirdWeakJet)
    (core : ExpectedActualLocalOrderedWeakRowsHaveTheirSameSupportedSmoothCore)
    (raise : ExpectedActualStoredFlatCoulombRaisesItsSameOrderedWeakJet)
    (representative : ExpectedActualStrongOrderedSobolevRowsHaveTheirSameSmoothRepresentative.{0}) :
    ExpectedActualStoredFlatCoulombLimitIsSmoothOnItsSamePhysicalWindow := by
  intro K U P d basis X stage L hK hU hUK hUB hL i
  let A := nativeLimitValue basis L i
  have hA : ContinuousOn A U :=
    ((the_same_actual_atlas_limit_has_its_native_strong_six_read K U P U d basis X stage L
      hK hU.measurableSet hUK hL).1 i).1
  refine contDiffOn_infty.mpr (fun n x hx => ?_)
  obtain ⟨base, hb, hOrders⟩ := higherWords third raise basis stage L x hK hU hUK hUB hL hx
  obtain ⟨R, J, hR, hRU, hKeep, hMem, hRows⟩ := hOrders n
  let W := Metric.ball x R
  let K₁ := Metric.closedBall x (R / 2)
  let O := Metric.ball x (R / 2)
  let μ : Measure E4 := volume.restrict W
  let C := EuclideanSpace ℝ (Fin d)
  let e : V →L[ℝ] C := basis.repr.toContinuousLinearMap
  let eBack : C →L[ℝ] V := basis.repr.symm.toContinuousLinearMap
  let j : List (Fin 4) → E4 → C := fun s y => e (J s i y)
  have hJ₀ : J [] = nativeLimitValue basis L := (hKeep [] (by simp)).trans hb
  have hKI : K₁ ⊆ W := Metric.closedBall_subset_ball (by linarith)
  have hO₁ : O ⊆ K₁ := Metric.ball_subset_closedBall
  have hOU : O ⊆ U := hO₁.trans (hKI.trans (Metric.ball_subset_closedBall.trans hRU))
  have hxO : x ∈ O := Metric.mem_ball_self (by linarith)
  have hJmem (s : List (Fin 4)) (hs : s.length ≤ n + 3) : MemLp (j s) 2 μ :=
    e.comp_memLp' (hMem s hs i)
  have hJrow (s : List (Fin 4)) (k : Fin 4) (hs : s.length < n + 3) :
      weakSixLocalDirection W (j s) (j (k :: s)) k :=
    map_native_row e (hRows s hs) k i
  obtain ⟨χ, η, _, _, _, _, _, hηW, _, _, hCore⟩ :=
    core d x R K₁ hR (hRU.trans hUB) (isCompact_closedBall _ _) hKI
  let δ₀ := fun (s : List (Fin 4)) (f : E4 → ℝ) =>
    s.foldr (fun k g y => fderiv ℝ g y (S4StereographicMetric.basis k)) f
  let splits := fun (s : List (Fin 4)) =>
    s.foldr (fun k (ls : List (List (Fin 4) × List (Fin 4))) =>
      (ls.map (fun p => (k :: p.1, p.2))) ++ (ls.map (fun p => (p.1, k :: p.2)))) [([], [])]
  let jCompact := fun s y => ((splits s).map (fun p => δ₀ p.1 χ y • j p.2 y)).sum
  obtain ⟨F, hF, hApprox⟩ := hCore (n + 3) j hJmem hJrow
  have hF' (k : ℕ) : ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k) ∧ tsupport (F k) ⊆ Ball :=
    ⟨(hF k).1, (hF k).2.1, (hF k).2.2.trans
      (hηW.trans (Metric.ball_subset_closedBall.trans (hRU.trans hUB)))⟩
  obtain ⟨G, hG, hRep⟩ :=
    representative C n F jCompact hF' (fun s hs => ⟨(hApprox s hs).2.2.1, (hApprox s hs).2.2.2.2⟩)
  have hGae : G =ᵐ[(volume : Measure E4).restrict O] jCompact [] :=
    ae_mono Measure.restrict_le_self ((hRep [] (by simp)).2)
  have hCutEq : EqOn (jCompact []) (fun y => e (A y)) O := by
    intro y hy
    have hEq : jCompact [] y = j [] y := (hApprox [] (by simp)).1 (hO₁ hy)
    exact hEq.trans (by simp only [j, hJ₀, A])
  have hCutAE : jCompact [] =ᵐ[(volume : Measure E4).restrict O] (fun y => e (A y)) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun y hy => hCutEq hy)
  have hEqOn : EqOn G (fun y => e (A y)) O :=
    Measure.eqOn_open_of_ae_eq (hGae.trans hCutAE) Metric.isOpen_ball hG.continuous.continuousOn
      (e.continuous.comp_continuousOn (hA.mono hOU))
  have hOriginal : EqOn (fun y => eBack (G y)) A O := by
    intro y hy
    change eBack (G y) = A y
    rw [hEqOn hy]
    exact basis.repr.symm_apply_apply (A y)
  have hSmooth : ContDiffOn ℝ n A O :=
    ((eBack.contDiff.comp hG).contDiffOn.congr fun y hy => (hOriginal hy).symm)
  exact (hSmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hxO)).contDiffWithinAt
theorem the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window :
    ExpectedActualStoredFlatCoulombLimitIsSmoothOnItsSamePhysicalWindow :=
  smooth_same_window
    OriginalStoredCoulombLimitHasItsActualThirdWeakJet.the_actual_stored_flat_coulomb_limit_has_its_same_local_third_weak_jet
    OriginalLocalOrderedWeakRowsHaveTheirActualSupportedSmoothCore.the_actual_local_ordered_weak_rows_have_their_same_supported_smooth_core
    OriginalStoredFlatCoulombRaisesItsActualOrderedWeakJet.the_actual_stored_flat_coulomb_raises_its_same_ordered_weak_jet
    OriginalStrongOrderedSobolevRowsHaveTheirActualSmoothRepresentative.the_actual_strong_ordered_sobolev_rows_have_their_same_smooth_representative.{0}

end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow

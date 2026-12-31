import KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation
import KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound
import KnotHolonomy.ProofExecution20261113.OriginalLocalOrderedWeakRowsMultiplyByTheirActualCompactCutoff
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakPhysicalBallHasItsSameSmoothCurvatureAndUniformMassRead
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
import KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound
  (ActualB2150NativeProjectedEnvelope)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
  (actualClippedUnitLogShell actualLogCoreRing)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport
  (ActualRawPhysicalLogShellDecision ActualUniformSmallFixedWidthLogShellBranch
   ActualRawLargeUnitLogShellBranch)
open OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
  (originalWeakLogSignedCoordinateDensity originalLogDefectRing originalLogDefectVolume
   originalWeakLogSignedMassDefect)
open OriginalLogShellMetricHasItsActualSelfDualEnergySplit (physicalMetricPlusDensity)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy

def IndependentOriginalSelectedWeakLogRingSmallCellNoNeckEnergy : Prop :=
  ∀ (K₀ O U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (Mforce : ℝ)
    (source : ℕ → ℕ) (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ),
    let raw := fun j => nativeObservedEnergyDensity g (A (source j)) (J (source j))
    let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A (source j)) (J (source j))
    IsCompact K₀ → IsOpen U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    Measurable g → (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    0 ≤ Mforce → ActualB2150NativeProjectedEnvelope g U A J Mforce →
    (∀ j, 0 < r j ∧ r j < R j) → Tendsto R atTop (𝓝 0) →
    ActualRawPhysicalLogShellDecision U raw cutoff m c r R →
    ∃ (K : ℕ → ℕ) (Cneck Cdef : ℝ),
      let Y := fun j (i : Fin (K j)) =>
        actualClippedUnitLogShell (c j) (Real.log (r j)) (R j) i.val
      let M := fun j => ⨆ i : Fin (K j), (m j : Measure E4) (Y j i)
      let N := fun j => originalLogDefectRing (c j) (r j) (R j)
      let ν := fun j => originalLogDefectVolume (c j) (r j) (R j)
      let κ := fun j => originalWeakLogSignedCoordinateDensity (A (source j)) (J (source j))
      let signed := fun j => fun x => (4 * Real.pi ^ 2) * κ j x
      let δ := fun j => originalWeakLogSignedMassDefect (ν j) (raw j) (κ j)
      0 < Cneck ∧ 0 < Cdef ∧ Tendsto K atTop atTop ∧
      (∀ j, 0 < K j ∧ Real.exp (Real.log (r j) + ((K j - 1 : ℕ) : ℝ)) < R j ∧
        R j ≤ Real.exp (Real.log (r j) + (K j : ℝ)) ∧ M j ≠ ⊤) ∧
      (ActualRawLargeUnitLogShellBranch raw m c r R K ∨
        (ActualUniformSmallFixedWidthLogShellBranch m c r R M ∧
          (∀ᶠ j in atTop,
            ((m j : Measure E4) (N j)).toReal ≤ Cneck * (M j).toReal +
              Cdef * Mforce ^ 2 * (R j ^ 4 - r j ^ 4) ∧
            |∫ x, signed j x ∂(ν j)| ≤ Cneck * (M j).toReal +
              Cdef * Mforce ^ 2 * (R j ^ 4 - r j ^ 4)) ∧
          Tendsto (fun j => ((m j : Measure E4) (N j)).toReal) atTop (𝓝 0) ∧
          Tendsto (fun j => ((δ j).variation Set.univ).toReal) atTop (𝓝 0)))

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

open private actual_shell_measurable actual_shell_inside_ring from
  KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative

private abbrev v4 : Measure E4 := volume

private abbrev trimmedLower (a : ℝ) := a + 1
private abbrev trimmedUpper (a : ℝ) (k : ℕ) := Real.exp (a + ((k-2 : ℕ) : ℝ))
private abbrev trimmedCount (k : ℕ) := k-5
private abbrev trimmedClosed (c : E4) (a : ℝ) (k : ℕ) : Set E4 :=
  Metric.closedBall c (trimmedUpper a k) ∩ (Metric.ball c (Real.exp (trimmedLower a)))ᶜ

private theorem actual_clipped_shorten_shells_geom
    (c : E4) (a R : ℝ) (k : ℕ) (hk : 6 ≤ k)
    (hR : Real.exp (a + ((k-1 : ℕ) : ℝ)) < R) :
    let a' := trimmedLower a
    let R' := trimmedUpper a k
    let L := trimmedCount k
    let W := actualLogCoreRing c a' R'
    let H := trimmedClosed c a k
    0 < L ∧
    Real.exp (a'+((L+1 : ℕ) : ℝ)) < R' ∧
    R' ≤ Real.exp (a'+((L+2 : ℕ) : ℝ)) ∧
    IsCompact H ∧ MeasurableSet W ∧ W ⊆ H ∧ H ⊆ actualLogCoreRing c a R ∧
    (∀ i : Fin (L+2), (i.val + 1) < k ∧
      actualClippedUnitLogShell c a' R' i.val ⊆ actualClippedUnitLogShell c a R (i.val + 1)) := by
  intro a' R' L W H
  have hL : 0 < L := by dsimp only [L,trimmedCount]; omega
  have heL : a' + ((L+1 : ℕ) : ℝ) < a + ((k - 2 : ℕ) : ℝ) := by
    have hn' : L+1+1 < k-2 := by dsimp only [L,trimmedCount]; omega
    have hs' : ((L+1+1 : ℕ) : ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast hn'
    rw [Nat.cast_add,Nat.cast_one] at hs'
    change a + 1 + ((L+1 : ℕ) : ℝ) < a + ((k-2 : ℕ) : ℝ)
    linarith only [hs']
  have heU : a + ((k-2 : ℕ) : ℝ) = a' + ((L+2 : ℕ) : ℝ) := by
    have he : (L+2)+1 = k-2 := by dsimp only [L,trimmedCount]; omega
    have he' := congrArg (fun x : ℕ => (x : ℝ)) he
    rw [Nat.cast_add,Nat.cast_one] at he'
    change a + ((k-2 : ℕ) : ℝ) = a + 1 + ((L+2 : ℕ) : ℝ)
    linarith only [he']
  have hkCast : ((k-2 : ℕ) : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by
    exact_mod_cast (show k-2 ≤ k-1 by omega)
  have hRR : R' < R :=
    (Real.exp_le_exp.mpr (add_le_add (le_refl a) hkCast)).trans_lt hR
  have hC : IsCompact H :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl) Set.inter_subset_left
  have hW : MeasurableSet W := by
    change MeasurableSet ((fun x : E4 => dist x c) ⁻¹' Ioo (Real.exp a') R')
    exact (continuous_id.dist continuous_const).measurable measurableSet_Ioo
  refine ⟨hL,Real.exp_lt_exp.mpr heL, Real.exp_le_exp.mpr heU.le,hC,hW,?_,?_,?_⟩
  · intro x hx
    exact ⟨Metric.mem_closedBall.mpr hx.2.le,fun hh => (not_lt_of_ge hx.1.le) (Metric.mem_ball.mp hh)⟩
  · intro x hx
    have hxa : Real.exp a' ≤ dist x c := le_of_not_gt (fun h => hx.2 (Metric.mem_ball.mpr h))
    exact ⟨(Real.exp_lt_exp.mpr (by dsimp only [a',trimmedLower]; linarith)).trans_le hxa,
      (Metric.mem_closedBall.mp hx.1).trans_lt hRR⟩
  · intro i
    have hi := i.isLt
    have hidx : i.val+1 < k := by dsimp only [L,trimmedCount] at hi; omega
    refine ⟨hidx,?_⟩
    intro x hx
    have heq : a + ((i.val+1 : ℕ) : ℝ) = a' + (i.val : ℝ) := by
      dsimp only [a',trimmedLower]; push_cast; ring
    exact ⟨by rw [heq]; exact hx.1, by rw [heq]; exact hx.2.1,hx.2.2.trans hRR⟩

private theorem actual_trimmed_complement_its_three_original_cells_and_one_sphere
    (c : E4) (a R : ℝ) (k : ℕ) (hk : 6 ≤ k)
    (hCover : actualLogCoreRing c a R = ⋃ i : Fin k, actualClippedUnitLogShell c a R i.val) :
    (actualLogCoreRing c a R \ actualLogCoreRing c (trimmedLower a) (trimmedUpper a k)) ⊆
      (actualClippedUnitLogShell c a R 0 ∪ actualClippedUnitLogShell c a R (k-2)) ∪
        (actualClippedUnitLogShell c a R (k-1) ∪ Metric.sphere c (trimmedUpper a k)) := by
  intro x hx
  have hN := hx.1
  rw [hCover] at hN
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hN
  by_cases hLeft : dist x c ≤ Real.exp (trimmedLower a)
  · have : i.val = 0 := by
      by_contra hne
      have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hne)
      have hr : Real.exp (trimmedLower a) ≤ Real.exp (a + (i.val : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [trimmedLower]; linarith
      exact (not_lt_of_ge (hLeft.trans hr)) hi.1
    exact Or.inl (Or.inl (by simpa only [this] using hi))
  · have hRight : trimmedUpper a k ≤ dist x c :=
      le_of_not_gt (fun h => hx.2 ⟨lt_of_not_ge hLeft,h⟩)
    rcases hRight.lt_or_eq with hlt | heq
    · have hidx : k-2 ≤ i.val := by
        by_contra! hh
        have hh' : ((i.val+1 : ℕ) : ℝ) ≤ ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show i.val + 1 ≤ k-2 by omega)
        have hs := Real.exp_le_exp.mpr (add_le_add (le_refl a) hh')
        rw [Nat.cast_add,Nat.cast_one, ← add_assoc] at hs
        exact (not_lt_of_ge (hi.2.1.trans hs)) hlt
      have his := i.isLt
      have hcases : i.val = k-2 ∨ i.val = k-1 := by omega
      rcases hcases with h | h
      · exact Or.inl (Or.inr (by simpa only [h] using hi))
      · exact Or.inr (Or.inl (by simpa only [h] using hi))
    · exact Or.inr (Or.inr (Metric.mem_sphere.mpr heq.symm))

private theorem actual_full_grid_count_unique (a R : ℝ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l)
    (hkl : Real.exp (a+((k-1 : ℕ) : ℝ)) < R) (hku : R ≤ Real.exp (a+(k:ℝ)))
    (hll : Real.exp (a+((l-1 : ℕ) : ℝ)) < R) (hlu : R ≤ Real.exp (a+(l:ℝ))) : k = l := by
  apply le_antisymm
  · by_contra! h
    have hc : (l : ℝ) ≤ ((k-1 : ℕ) : ℝ) := by exact_mod_cast (show l ≤ k-1 by omega)
    exact (not_lt_of_ge (hlu.trans (Real.exp_le_exp.mpr (by linarith)))) hkl
  · by_contra! h
    have hc : (k : ℝ) ≤ ((l-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ l-1 by omega)
    exact (not_lt_of_ge (hku.trans (Real.exp_le_exp.mpr (by linarith)))) hll

private theorem original_raw_window_mass_eq_integral
    (m : FiniteMeasure E4) (N Z : Set E4) (raw : E4 → ℝ) (hZ : MeasurableSet Z) (hZN : Z ⊆ N)
    (hInt : Integrable raw (v4.restrict N)) (h0 : ∀ x, 0 ≤ raw x)
    (hm : (m : Measure E4).restrict N = (v4.restrict N).withDensity (fun x => ENNReal.ofReal (raw x))) :
    ((m : Measure E4) Z).toReal = ∫ x in Z, raw x ∂v4 := by
  have hr : (v4.restrict N).restrict Z = v4.restrict Z := Measure.restrict_restrict_of_subset hZN
  have h' := congrArg (fun u : Measure E4 => u Z) hm
  rw [Measure.restrict_apply hZ,Set.inter_eq_left.mpr hZN,withDensity_apply _ hZ,hr] at h'
  rw [h',← ofReal_integral_eq_lintegral_ofReal (by
    rw [← hr]; exact hInt.integrableOn) (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

private theorem actual_trimmed_omitted_original_mass
    (μ : FiniteMeasure E4) (ρ : E4 → ℝ≥0∞)
    (hμ : (μ : Measure E4) = v4.withDensity ρ)
    (c : E4) (a R : ℝ) (k : ℕ) (hk : 6 ≤ k)
    (hCover : actualLogCoreRing c a R = ⋃ i : Fin k, actualClippedUnitLogShell c a R i.val) :
    let W := actualLogCoreRing c (trimmedLower a) (trimmedUpper a k)
    let M := ⨆ i : Fin k, (μ : Measure E4) (actualClippedUnitLogShell c a R i.val)
    ((μ : Measure E4) (actualLogCoreRing c a R \ W)).toReal ≤ 3 * M.toReal := by
  intro W M
  let y := fun i => actualClippedUnitLogShell c a R i
  let B := Metric.sphere c (trimmedUpper a k)
  have hB0 : (μ : Measure E4) B = 0 := by
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _ (Measure.addHaar_sphere v4 c (trimmedUpper a k))
  have hK0 : 0 < k := by omega
  have hk2 : k-2 < k := by omega
  have hk1 : k-1 < k := by omega
  have hm0 : (μ : Measure E4) (y 0) ≤ M := le_iSup (fun i : Fin k => (μ : Measure E4) (y i.val)) ⟨0,hK0⟩
  have hm2 : (μ : Measure E4) (y (k-2)) ≤ M := le_iSup (fun i : Fin k => (μ : Measure E4) (y i.val)) ⟨_,hk2⟩
  have hm1 : (μ : Measure E4) (y (k-1)) ≤ M := le_iSup (fun i : Fin k => (μ : Measure E4) (y i.val)) ⟨_,hk1⟩
  have hMax : M ≠ ⊤ := ne_of_lt
    ((iSup_le (fun _ => measure_mono (Set.subset_univ _))).trans_lt (measure_lt_top (μ : Measure E4) Set.univ))
  have hb : (μ : Measure E4) (actualLogCoreRing c a R \ W) ≤ 3 * M := by
    calc
      _ ≤ (μ : Measure E4) ((y 0 ∪ y (k-2)) ∪ (y (k-1) ∪ B)) :=
        measure_mono (actual_trimmed_complement_its_three_original_cells_and_one_sphere c a R k hk hCover)
      _ ≤ (μ : Measure E4) (y 0 ∪ y (k-2)) + (μ : Measure E4) (y (k-1) ∪ B) := measure_union_le _ _
      _ ≤ (((μ : Measure E4) (y 0) + (μ : Measure E4) (y (k-2))) +
          ((μ : Measure E4) (y (k-1)) + (μ : Measure E4) B)) :=
        add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ ≤ (M+M)+(M+0) := add_le_add (add_le_add hm0 hm2) (add_le_add hm1 hB0.le)
      _ = 3 * M := by
        rw [add_zero, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, two_mul, one_mul]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hMax) hb
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using h

private theorem actual_small_smooth_sup_error
    (m mn : FiniteMeasure E4) (c : E4) (a R : ℝ) (k : ℕ)
    (ak : 6 ≤ k) (hR : Real.exp (a+((k-1 : ℕ) : ℝ)) < R)
    (f fn : E4 → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hRaw : ∀ Z : Set E4, MeasurableSet Z → Z ⊆ actualLogCoreRing c a R →
      ((m : Measure E4) Z).toReal = ∫ x in Z, f x ∂v4)
    (hRead : ∀ Z : Set E4, MeasurableSet Z → Z ⊆ actualLogCoreRing c (trimmedLower a) (trimmedUpper a k) →
      (mn : Measure E4) Z = ENNReal.ofReal (∫ x in Z, fn x ∂v4))
    (hError : ∀ Z : Set E4, MeasurableSet Z → Z ⊆ actualLogCoreRing c (trimmedLower a) (trimmedUpper a k) →
      |(∫ x in Z, fn x ∂v4) - ∫ x in Z, f x ∂v4| ≤ e) :
    let η := ⨆ i : Fin (trimmedCount k+2),
      (mn : Measure E4) (actualClippedUnitLogShell c (trimmedLower a) (trimmedUpper a k) i.val)
    let M := ⨆ i : Fin k, (m : Measure E4) (actualClippedUnitLogShell c a R i.val)
    η.toReal ≤ M.toReal + e := by
  intro η M
  obtain ⟨_,_,_,_,_,_,_,hCell⟩ := actual_clipped_shorten_shells_geom c a R k ak hR
  have hSup : η ≤ ENNReal.ofReal (M.toReal + e) := by
    apply iSup_le
    intro i
    let Z := actualClippedUnitLogShell c (trimmedLower a) (trimmedUpper a k) i.val
    change (mn : Measure E4) Z ≤ ENNReal.ofReal (M.toReal + e)
    have hZM := actual_shell_measurable c (trimmedLower a) (trimmedUpper a k) i.val
    have hZW := actual_shell_inside_ring c (trimmedLower a) (trimmedUpper a k) i.val
    have hZN : Z ⊆ actualLogCoreRing c a R :=
      (hCell i).2.trans (actual_shell_inside_ring c a R (i.val+1))
    have hC : (m : Measure E4) Z ≤ M :=
      (measure_mono (hCell i).2).trans (le_iSup (fun i : Fin k => (m : Measure E4) (actualClippedUnitLogShell c a R i.val))
        ⟨_,(hCell i).1⟩)
    have hM : M ≠ ⊤ := ne_of_lt
      ((iSup_le (fun _ => measure_mono (Set.subset_univ _))).trans_lt (measure_lt_top (m : Measure E4) Set.univ))
    have hCC := ENNReal.toReal_mono hM hC
    rw [hRaw Z hZM hZN] at hCC
    rw [hRead Z hZM hZW]
    apply ENNReal.ofReal_le_ofReal
    have he'z := (le_abs_self ((∫ x in Z, fn x ∂v4) - ∫ x in Z, f x ∂v4)).trans (hError Z hZM hZW)
    linarith only [he'z,hCC]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg he))

private theorem original_mass_eq_trimmed_and_omitted
    (μ : FiniteMeasure E4) (N W : Set E4) (hN : MeasurableSet N) (hW : MeasurableSet W) (hWN : W ⊆ N) :
    ((μ : Measure E4) N).toReal =
      ((μ : Measure E4) W).toReal + ((μ : Measure E4) (N \ W)).toReal := by
  have hDis : Disjoint W (N \ W) := disjoint_sdiff_right
  have hEq : W ∪ (N \ W) = N := by
    ext x
    constructor
    · exact fun hx => hx.elim (fun hw => hWN hw) (fun hh => hh.1)
    · intro hx
      by_cases hw : x ∈ W
      · exact Or.inl hw
      · exact Or.inr ⟨hx,hw⟩
  have h := measure_union (μ := (μ : Measure E4)) hDis (hN.diff hW)
  rw [hEq] at h
  rw [h,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]


theorem the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy :
    IndependentOriginalSelectedWeakLogRingSmallCellNoNeckEnergy := by
  classical
  intro K₀ O U θ g A J Mf source m c r R raw cutoff hK hU hUO hOK hθ hθK hθU hgMeas hg hp hWeak hA hMf hForce hr hR hDecision
  let N := fun j => originalLogDefectRing (c j) (r j) (R j)
  let ν := fun j => originalLogDefectVolume (c j) (r j) (R j)
  let κ := fun j => originalWeakLogSignedCoordinateDensity (A (source j)) (J (source j))
  let sg := fun j x => (4 * Real.pi ^ 2) * κ j x
  let δ := fun j => originalWeakLogSignedMassDefect (ν j) (raw j) (κ j)
  obtain ⟨K,Cf,hCf,hKInf,hBranch,hKbd,hRows,hδ0⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.the_same_original_weak_log_family_has_its_actual_signed_defect_variation
      K₀ O U θ g A J Mf source m c r R hK hU hUO hOK hθ hθK hθU hgMeas hg hp hWeak hA hMf hForce hr hR hDecision
  let Y := fun j (i : Fin (K j)) =>
    actualClippedUnitLogShell (c j) (Real.log (r j)) (R j) i.val
  let M := fun j => ⨆ i : Fin (K j), (m j : Measure E4) (Y j i)
  obtain ⟨k₁,ρ,hρ,hkInf,hkbd,hOriginalPart,hTrace,hOriginalBranch⟩ := hDecision
  have hKsame : k₁ = K := by
    funext j
    exact actual_full_grid_count_unique (Real.log (r j)) (R j)
      (hkbd j).1 (hKbd j).1 (hkbd j).2.1 (hkbd j).2.2.1 (hKbd j).2.1 (hKbd j).2.2
  subst k₁
  have hCover (j : ℕ) : N j = ⋃ i : Fin (K j), Y j i := (hOriginalPart j).2.1
  have hCells (j : ℕ) (i : Fin (K j)) : Y j i ⊆ U := ((hOriginalPart j).2.2.2 i.val).1
  have hρ' (j : ℕ) : ρ j =ᵐ[v4] (fun x => ENNReal.ofReal (cutoff j x)) ∧
      (m j : Measure E4) = v4.withDensity (ρ j) := ⟨(hρ j).2.1,(hρ j).2.2⟩
  have hCut (j : ℕ) := _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation.the_same_weak_selected_cutoff_provides_its_actual_real_ring_measure
    K₀ O U θ g A J source m c r R K ρ hK hUO hOK hθ hθK hθU hg hp hWeak hA hρ' hCover hCells j
  have hUK := hUO.trans hOK
  obtain ⟨τ,D,hτ,hD,hSmooth⟩ := _root_.KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound.the_actual_smooth_trimmed_native_ring_has_its_signed_bound K₀ g hK hg hp
  have hNeck : 0 < D + 3 := by linarith
  have hDef : 0 < 2 * Cf := by positivity
  have hMtop (j : ℕ) : M j ≠ ⊤ := (hkbd j).2.2.2
  refine ⟨K,D+3,2*Cf,hNeck,hDef,hKInf,fun j => ⟨(hKbd j).1,(hKbd j).2.1,(hKbd j).2.2,hMtop j⟩,?_⟩
  rcases hBranch with hSmall | hHeavy
  · have hK6 := (tendsto_atTop.1 hKInf) 6
    have hMτ : ∀ᶠ j in atTop, (M j).toReal < τ := hSmall.1.eventually_lt_const hτ
    have hBound :
        ∀ᶠ j in atTop,
          ((m j : Measure E4) (N j)).toReal ≤ (D+3) * (M j).toReal +
            (2*Cf) * Mf^2 * (R j^4-r j^4) ∧
          |∫ x, sg j x ∂(ν j)| ≤ (D+3) * (M j).toReal +
            (2*Cf) * Mf^2 * (R j^4-r j^4) := by
      filter_upwards [hK6,hMτ] with j hj hMargin
      let a := Real.log (r j)
      let L := trimmedCount (K j)
      let W := actualLogCoreRing (c j) (trimmedLower a) (trimmedUpper a (K j))
      let H := trimmedClosed (c j) a (K j)
      have hNring : N j = actualLogCoreRing (c j) a (R j) := by
        ext x
        simp only [N,originalLogDefectRing,Set.mem_sdiff,Metric.mem_ball,Metric.mem_closedBall,
          not_le,actualLogCoreRing,Set.mem_setOf_eq,a,Real.exp_log (hr j).1,and_comm]
      have hRlower : Real.exp (a+((K j-1 : ℕ) : ℝ)) < R j := (hKbd j).2.1
      obtain ⟨hL,hComplete,hClipped,hH,hW,hWH,hHN,hRc⟩ :=
        actual_clipped_shorten_shells_geom (c j) a (R j) (K j) hj hRlower
      have hHNj : H ⊆ N j := by rw [hNring]; exact hHN
      have hWU : W ⊆ U := hWH.trans (hHNj.trans (hCut j).1)
      have hWN : W ⊆ N j := hWH.trans hHNj
      have hRaw0 (x : E4) : 0 ≤ raw j x := by dsimp only [raw,nativeObservedEnergyDensity]; positivity
      have hRead0 (Z : Set E4) (hZ : MeasurableSet Z) (hZN : Z ⊆ N j) :
          ((m j : Measure E4) Z).toReal = ∫ x in Z, raw j x ∂v4 :=
        original_raw_window_mass_eq_integral (m j) (N j) Z (raw j) hZ hZN
          (hCut j).2.2.1 hRaw0 (hCut j).2.2.2.1
      obtain ⟨B,hB,hRawW,hSignW,hBs,hErr0,hErrLim,hErr⟩ :=
        _root_.KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation.the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring
          K₀ O U H W hK hU hUO hOK hH (hHNj.trans (hCut j).1) hW hWH
          g hg hp (A (source j)) (J (source j)) (hWeak (source j))
      let rawN := fun n => nativeObservedEnergyDensity g (B n) (B2873NativeWeakRingApproximation.smoothFirstRows (B n))
      let sgN := fun n => B2873NativeWeakRingApproximation.physicalSignedRows (B n)
        (B2873NativeWeakRingApproximation.smoothFirstRows (B n))
      let e := fun n => ∫ x in W, |rawN n x - raw j x| + |sgN n x - sg j x| ∂v4
      have hnErr (n : ℕ) : 0 ≤ e n := hErr0 n
      have heLim : Tendsto e atTop (𝓝 0) := hErrLim
      have hProvider (n : ℕ) := hSmooth U θ (c j) (trimmedLower a) (trimmedUpper a (K j)) L (B n)
        hUK hθ hθK hθU hWU hL hComplete hClipped (hB n) (hBs n).2
      choose mN hmN hmTop hSignedN using hProvider
      let η := fun n => ⨆ i : Fin (L+2), (mN n : Measure E4)
        (actualClippedUnitLogShell (c j) (trimmedLower a) (trimmedUpper a (K j)) i.val)
      have hη (n : ℕ) : (η n).toReal ≤ (M j).toReal + e n := by
        apply actual_small_smooth_sup_error (m j) (mN n) (c j) a (R j) (K j) hj hRlower
          (raw j) (rawN n) (e n) (hnErr n)
        · intro Z hZ hZN
          exact hRead0 Z hZ (by rw [hNring]; exact hZN)
        · exact fun Z hZ hz => hmN n Z hZ (hz.trans hWU)
        · intro Z hZ hZW
          exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hErr n Z hZ hZW)
      have hEn : ∀ᶠ n in atTop, e n < τ - (M j).toReal :=
        heLim.eventually_lt_const (sub_pos.mpr hMargin)
      have hLim : Tendsto (fun n => D * ((M j).toReal + e n) + e n) atTop (𝓝 (D * (M j).toReal)) := by
        simpa only [add_zero] using (((tendsto_const_nhds (x := D)).mul
          ((tendsto_const_nhds (x := (M j).toReal)).add heLim)).add heLim)
      have hwSig : |∫ x in W, sg j x ∂v4| ≤ D * (M j).toReal := by
        apply ge_of_tendsto hLim
        filter_upwards [hEn] with n hn
        have heτ : (η n).toReal < τ := (hη n).trans_lt (by linarith)
        have hb : |∫ x in W, sgN n x ∂v4| ≤ D * (η n).toReal := hSignedN n heτ
        have herr : |(∫ x in W, sg j x ∂v4) - ∫ x in W, sgN n x ∂v4| ≤ e n := by
          rw [abs_sub_comm]
          exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hErr n W hW Subset.rfl)
        calc
          _ ≤ |∫ x in W, sgN n x ∂v4| + |(∫ x in W, sg j x ∂v4) - ∫ x in W, sgN n x ∂v4| := by
            have hrw : (∫ x in W, sg j x ∂v4) =
                (∫ x in W, sgN n x ∂v4) + ((∫ x in W, sg j x ∂v4) - ∫ x in W, sgN n x ∂v4) := by ring
            exact (congrArg abs hrw).le.trans (abs_add_le _ _)
          _ ≤ _ := add_le_add (hb.trans (mul_le_mul_of_nonneg_left (hη n) hD.le)) herr
      have hOmit : ((m j : Measure E4) (N j \ W)).toReal ≤ 3 * (M j).toReal := by
        have hCover' : actualLogCoreRing (c j) a (R j) = ⋃ i : Fin (K j), Y j i :=
          hNring.symm.trans (hCover j)
        have hO := actual_trimmed_omitted_original_mass (m j) (ρ j) (hρ' j).2 (c j) a (R j) (K j) hj hCover'
        calc
          _ = ((m j : Measure E4) (actualLogCoreRing (c j) a (R j) \ W)).toReal :=
            congrArg (fun Z : Set E4 => ((m j : Measure E4) (Z \ W)).toReal) hNring
          _ ≤ _ := hO
      obtain ⟨hPD,hPC,hMu,hkap,hde,hDen,hVar,hFin,hPoint,hIntPlus,hForceBound,_,_⟩ := hRows j
      have hPlot (Z : Set E4) (hZ : MeasurableSet Z) (hZN : Z ⊆ N j) :
          ((m j : Measure E4) Z).toReal =
            (∫ x in Z, sg j x ∂v4) + (((δ j).variation) Z).toReal := by
        have h := (hPoint Z hZ).1
        rw [Measure.restrict_apply hZ,Set.inter_eq_left.mpr hZN] at h
        have hνZ : (ν j).restrict Z = v4.restrict Z := Measure.restrict_restrict_of_subset hZN
        change δ j Z = ((m j : Measure E4) Z).toReal -
          (4 * Real.pi^2) * (∫ x, κ j x ∂(ν j).restrict Z) at h
        rw [hνZ,(hPoint Z hZ).2.2] at h
        unfold sg
        rw [integral_const_mul]
        linarith
      have hDW : (((δ j).variation) W).toReal ≤ (((δ j).variation) Set.univ).toReal :=
        ENNReal.toReal_mono hFin.ne (measure_mono (Set.subset_univ _))
      have hWmass : ((m j : Measure E4) W).toReal ≤
          D * (M j).toReal + (((δ j).variation) Set.univ).toReal := by
        rw [hPlot W hW hWN]
        exact add_le_add ((le_abs_self _).trans hwSig) hDW
      have hRmass : ((m j : Measure E4) (N j)).toReal ≤
          (D+3) * (M j).toReal + (((δ j).variation) Set.univ).toReal := by
        rw [original_mass_eq_trimmed_and_omitted (m j) (N j) W (hCut j).2.1 hW hWN]
        have h := add_le_add hWmass hOmit
        linarith only [h]
      have hUN : (∫ x, sg j x ∂ν j) =
          ((m j : Measure E4) (N j)).toReal - (((δ j).variation) Set.univ).toReal := by
        have h := (hPoint Set.univ MeasurableSet.univ).1
        rw [Measure.restrict_apply_univ,setIntegral_univ,(hPoint Set.univ MeasurableSet.univ).2.2] at h
        unfold sg
        rw [integral_const_mul]
        linarith
      have hAbsN : |∫ x, sg j x ∂ν j| ≤
          ((m j : Measure E4) (N j)).toReal + (((δ j).variation) Set.univ).toReal := by
        rw [hUN]
        simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg] using
          abs_add_le (((m j : Measure E4) (N j)).toReal) (-(((δ j).variation) Set.univ).toReal)
      have hForceNon : 0 ≤ Cf * Mf^2 * (R j^4-r j^4) := ENNReal.toReal_nonneg.trans hForceBound
      constructor
      · nlinarith only [hRmass,hForceBound,hForceNon]
      · nlinarith only [hAbsN,hRmass,hForceBound]
    refine Or.inr ⟨hSmall,hBound,?_,hδ0⟩
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
        (fun j => (hr j).1.le) (fun j => (hr j).2.le)
    have hSub : Tendsto (fun j => R j^4-r j^4) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),sub_zero] using (hR.pow 4).sub (hr0.pow 4)
    have hLimit : Tendsto (fun j => (D+3) * (M j).toReal +
        (2*Cf) * Mf^2 * (R j^4-r j^4)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (((tendsto_const_nhds (x := D+3)).mul hSmall.1).add
        ((tendsto_const_nhds (x := (2*Cf)*Mf^2)).mul hSub))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (hBound.mono (fun _ h => h.1))
  · exact Or.inl hHeavy

example : IndependentOriginalSelectedWeakLogRingSmallCellNoNeckEnergy :=
  the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy

#print axioms the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy
end KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy

open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogRingHasItsActualSmallCellNoNeckEnergy.the_same_original_weak_physical_log_ring_has_its_small_cell_no_neck_energy
  let mA := `KnotHolonomy.ProofExecution20261113.B2873NativeWeakRingApproximation
  let mB := `KnotHolonomy.ProofExecution20261113.B2873NativeSmoothFiniteNeckSignedBound
  let m62 := `KnotHolonomy.ProofExecution20261113.OriginalWeakPhysicalLogNeckHasItsActualSignedMassDefectVariation
  let m26 := `KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
  let duties : Array (Name × String × Nat) := #[
    (mA,"the_same_native_weak_rows_have_raw_signed_approximation_on_trimmed_ring",19),
    (mB,"the_actual_smooth_trimmed_native_ring_has_its_signed_bound",5),
    (m62,"the_same_weak_selected_cutoff_provides_its_actual_real_ring_measure",28),
    (m62,"the_same_original_weak_log_family_has_its_actual_signed_defect_variation",30),
    (m26,"actual_shell_measurable",4),
    (m26,"actual_shell_inside_ring",4)]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let used ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 1000 do
    let stack ← pending.get
    if stack.isEmpty then break
    let n := stack.back!
    pending.set stack.pop
    let some decl := env.find? n | throwError "B2873_WHOLE_MISSING_LOCAL {n}"
    let some pf := decl.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          pending.modify (·.push f)
        if duties.any (fun row => row.2.2 == 0 && f.toString.endsWith ("." ++ row.2.1)) then
          used.modify (·.push (f,n,0))
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            used.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2873_WHOLE_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← used.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let ar := us.foldl (fun m z => max m z.2.2) 0
    unless !us.isEmpty && ar == k do throwError "B2873_WHOLE_ACTUAL_ARGC {leaf} expected={k} actual={ar}"
    let good := us.filter (fun z => z.2.2 == k)
    unless good.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2873_WHOLE_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2873_NATIVE_WHOLE_ACTUAL {leaf} argv={ar} home={home} proof={good.toList}"
  let ax ← Lean.collectAxioms root
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2873_WHOLE_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2873_NATIVE_WHOLE_STD3 {root} {ax}"

import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualFirstWeakJet

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram quadraticRead nativePairRead sameSDRead)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (SmoothFirstApproximation WeakFirstJet)

def ExpectedActualStoredFlatCoulombForcingHasItsSameLocalFirstWeakJet : Prop :=
  ∀ {K U P Kc W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let Q := fun (r : Fin 4) x => -quadraticRead (1 : Gram) (fun i => A i x) r
    let DQ := fun (r k : Fin 4) x =>
      -Fin.cases 0 (sameSDRead (1 : Gram) (nativePairRead (fun i j =>
        bracket (J k i x) (A j x) + bracket (A i x) (J k j x)))) r
    IsCompact K → IsOpen U → U ⊆ K → U ⊆ Ball →
    IsCompact Kc → Kc ⊆ U → IsOpen W → W ⊆ Kc →
    NativeCoulombLimitOf U P basis stage L →
    ∃ f : ℕ → Fin 4 → E4 → V,
      (∀ n r, ContDiff ℝ ∞ (f n r) ∧ HasCompactSupport (f n r)) ∧
      (∀ r, ContinuousOn (Q r) Kc) ∧
      (∀ r, SmoothFirstApproximation W (fun n => f n r) (Q r) (DQ r)) ∧
      ∀ r, WeakFirstJet W (Q r) (DQ r)

set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants
  (the_actual_local_weak_six_first_jet_has_its_same_supported_compact_approximation)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (derivativeRow StrongSixOn the_actual_smooth_approximants_keep_their_same_first_weak_jet)
open private smooth_first_bilinear smooth_first_linear strong_six_add strong_six_congr from
  KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

private theorem smoothFirst_zero (W : Set E4) :
    SmoothFirstApproximation W (fun _ _ => (0 : V)) (fun _ => 0) (fun _ _ => 0) := by
  have h0 : StrongSixOn W (fun _ _ => (0 : V)) (fun _ => 0) := by
    refine ⟨fun _ => MemLp.zero, MemLp.zero, ?_⟩
    simp only [sub_zero]
    change Tendsto (fun _ : ℕ => eLpNorm (0 : E4 → V) 6 (volume.restrict W)) atTop (𝓝 0)
    have hNormZero : eLpNorm (0 : E4 → V) 6 (volume.restrict W) = 0 := eLpNorm_zero
    rw [show (fun _ : ℕ => eLpNorm (0 : E4 → V) 6 (volume.restrict W)) = (fun _ => 0) from
      funext fun _ => hNormZero]
    exact tendsto_const_nhds
  refine ⟨fun _ => contDiffOn_const, ?_, h0, fun k => ?_⟩
  · exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : V)) atTop (𝓝 0)).tendstoUniformlyOn_const W
  · have hDerivative : derivativeRow (fun _ : E4 => (0 : V)) k = (fun _ => 0) := by
      funext x
      change fderiv ℝ (fun _ : E4 => (0 : V)) x (S4StereographicMetric.basis k) = 0
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : V) x).fderiv]
      rfl
    simpa only [hDerivative] using h0

private theorem smoothFirst_add {W : Set E4}
    {f g : ℕ → E4 → V} {a b : E4 → V} {A B : Fin 4 → E4 → V}
    (hW : IsOpen W) (hf : SmoothFirstApproximation W f a A) (hg : SmoothFirstApproximation W g b B) :
    SmoothFirstApproximation W (fun n x => f n x + g n x) (fun x => a x + b x)
      (fun k x => A k x + B k x) := by
  refine ⟨fun n => (hf.1 n).add (hg.1 n), hf.2.1.add hg.2.1,
    strong_six_add hf.2.2.1 hg.2.2.1, fun k => ?_⟩
  apply strong_six_congr hW (strong_six_add (hf.2.2.2 k) (hg.2.2.2 k)) _ (fun _ _ => rfl)
  intro n x hx
  have hdf := ((hf.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hdg := ((hg.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  exact (congrArg (fun T : E4 →L[ℝ] V => T (S4StereographicMetric.basis k))
    (hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv).symm

private theorem smoothFirst_smul {W : Set E4} {f : ℕ → E4 → V} {a : E4 → V}
    {A : Fin 4 → E4 → V} (hW : IsOpen W) (c : ℝ) (hf : SmoothFirstApproximation W f a A) :
    SmoothFirstApproximation W (fun n x => c • f n x) (fun x => c • a x)
      (fun k x => c • A k x) := by
  exact smooth_first_linear (c • ContinuousLinearMap.id ℝ V) hW hf

private theorem smoothFirst_finset {ι : Type*} {W : Set E4}
    {f : ℕ → ι → E4 → V} {a : ι → E4 → V} {A : Fin 4 → ι → E4 → V}
    (hW : IsOpen W) (s : Finset ι)
    (hf : ∀ i ∈ s, SmoothFirstApproximation W (fun n => f n i) (a i) (fun k => A k i)) :
    SmoothFirstApproximation W (fun n x => ∑ i ∈ s, f n i x) (fun x => ∑ i ∈ s, a i x)
      (fun k x => ∑ i ∈ s, A k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using smoothFirst_zero W
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      smoothFirst_add hW (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private def forcingPairRead (b : Fin 6 → V) (r : Fin 4) : V :=
  -Fin.cases 0 (sameSDRead (1 : Gram) b) r

private theorem forcingPair_smoothFirst {W : Set E4}
    {f : ℕ → Fin 6 → E4 → V} {a : Fin 6 → E4 → V} {A : Fin 4 → Fin 6 → E4 → V}
    (hW : IsOpen W)
    (hf : ∀ p, SmoothFirstApproximation W (fun n => f n p) (a p) (fun k => A k p))
    (r : Fin 4) :
    SmoothFirstApproximation W
      (fun n x => forcingPairRead (fun p => f n p x) r)
      (fun x => forcingPairRead (fun p => a p x) r)
      (fun k x => forcingPairRead (fun p => A k p x) r) := by
  refine Fin.cases ?_ (fun j => ?_) r
  · simpa only [forcingPairRead, Fin.cases_zero, neg_zero] using smoothFirst_zero W
  · let c := fun p => physicalHodgeCoefficient (1 : Gram) (firstPairs j) p
    have hSum := smoothFirst_finset hW (Finset.univ : Finset (Fin 6))
      (fun p _ => smoothFirst_smul hW (c p) (hf p))
    have hProj := smoothFirst_add hW (hf (firstPairs j)) hSum
    simpa only [forcingPairRead, Fin.cases_succ, sameSDRead, c, neg_one_smul] using
      smoothFirst_smul hW (-1 : ℝ) hProj

private theorem forcingPair_continuousOn {Kc : Set E4} {a : Fin 6 → E4 → V}
    (ha : ∀ p, ContinuousOn (a p) Kc) (r : Fin 4) :
    ContinuousOn (fun x => forcingPairRead (fun p => a p x) r) Kc := by
  refine Fin.cases ?_ (fun j => ?_) r
  · simpa only [forcingPairRead, Fin.cases_zero, neg_zero] using
      (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : V)) Kc)
  · let c : Fin 6 → ℝ := physicalHodgeCoefficient (1 : Gram) (firstPairs j)
    let f : Fin 6 → E4 → V := fun p x => c p • a p x
    have hTerms (p : Fin 6) : ContinuousOn (f p) Kc := (ha p).const_smul (c p)
    have hSum : ContinuousOn (fun x => ∑ p : Fin 6, f p x) Kc :=
      continuousOn_finsetSum (f := f) Finset.univ fun p _ => hTerms p
    change ContinuousOn (fun x => -(a (firstPairs j) x + ∑ p : Fin 6, f p x)) Kc
    exact ((ha (firstPairs j)).add hSum).neg

private theorem forcingPair_smoothCompact {a : Fin 6 → E4 → V}
    (ha : ∀ p, ContDiff ℝ ∞ (a p) ∧ HasCompactSupport (a p)) (r : Fin 4) :
    ContDiff ℝ ∞ (fun x => forcingPairRead (fun p => a p x) r) ∧
      HasCompactSupport (fun x => forcingPairRead (fun p => a p x) r) := by
  refine Fin.cases ?_ (fun j => ?_) r
  · simp only [forcingPairRead, Fin.cases_zero, neg_zero]
    exact ⟨contDiff_const, HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
  · let c : Fin 6 → ℝ := physicalHodgeCoefficient (1 : Gram) (firstPairs j)
    let f : Fin 6 → E4 → V := fun p x => c p • a p x
    have hTerms (p : Fin 6) : ContDiff ℝ ∞ (f p) := (ha p).1.const_smul (c p)
    have hTermSupport (p : Fin 6) : HasCompactSupport (f p) :=
      (ha p).2.smul_left (f := fun _ : E4 => c p)
    have hDiffSum : ContDiff ℝ ∞ (fun x => ∑ p : Fin 6, f p x) :=
      ContDiff.sum (f := f) (s := Finset.univ) fun p _ => hTerms p
    have hSum : HasCompactSupport (fun x => ∑ p : Fin 6, f p x) := by
      have h := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin 6)))
        (f := f) (fun p _ => hTermSupport p)
      have he : (∑ p : Fin 6, f p) = (fun x => ∑ p : Fin 6, f p x) :=
        funext fun x => Finset.sum_apply x (Finset.univ : Finset (Fin 6)) f
      rwa [← he]
    have hNegDiff : ContDiff ℝ ∞ (fun x => -(a (firstPairs j) x + ∑ p : Fin 6, f p x)) :=
      ((ha (firstPairs j)).1.add hDiffSum).neg
    have hNegSupport : HasCompactSupport (fun x => -(a (firstPairs j) x + ∑ p : Fin 6, f p x)) :=
      ((ha (firstPairs j)).2.add hSum).neg
    simpa only [forcingPairRead, Fin.cases_succ, sameSDRead, f, c] using
      And.intro hNegDiff hNegSupport

theorem the_actual_stored_flat_coulomb_forcing_has_its_same_local_first_weak_jet :
    ExpectedActualStoredFlatCoulombForcingHasItsSameLocalFirstWeakJet := by
  intro K U P Kc W m basis X stage L A J Q DQ hK hU hUK hUB hKc hKcU hW hWKc hL
  classical
  obtain ⟨hA, _⟩ := the_same_actual_atlas_limit_has_its_native_strong_six_read
    K U P U m basis X stage L hK hU.measurableSet hUK hL
  obtain ⟨hRows, hSix, _⟩ := the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
    K U P U m basis X stage L hK hU Subset.rfl hUK hL
  let μU : Measure E4 := volume.restrict U
  let _ : IsFiniteMeasure μU := isFiniteMeasure_restrict.mpr
    (hK.isBounded.subset hUK).measure_lt_top.ne
  have hWeak (i k : Fin 4) : MemLp (J k i) 6 μU ∧ weakSixLocalDirection U (A i) (J k i) k :=
    ⟨hSix k i, fun φ hφ hφcs hφU => hRows.2.2 φ hφ hφcs hφU k i⟩
  have hApprox (i : Fin 4) :=
    the_actual_local_weak_six_first_jet_has_its_same_supported_compact_approximation
      V U Kc W (A i) (fun k => J k i) hU hUB hKc hKcU hW.measurableSet hWKc
      (hA i).1 ((hA i).2.1.mono_exponent le_top) (hWeak i)
  choose g hg using hApprox
  choose C hC hBound using fun i => (hg i).2.2.2.2
  have hgFirst (i : Fin 4) : SmoothFirstApproximation W (g i) (A i) (fun k => J k i) :=
    ⟨fun n => ((hg i).1 n).1.contDiffOn, (hg i).2.1.mono hWKc,
      (hg i).2.2.1, (hg i).2.2.2.1⟩
  let gPair := fun n p x => bracket (g (pairFirst p) n x) (g (pairSecond p) n x)
  let aPair := fun p x => bracket (A (pairFirst p) x) (A (pairSecond p) x)
  let jPair := fun k p x =>
    bracket (J k (pairFirst p) x) (A (pairSecond p) x) +
      bracket (A (pairFirst p) x) (J k (pairSecond p) x)
  let f := fun n r x => forcingPairRead (fun p => gPair n p x) r
  have hPairFirst (p : Fin 6) :
      SmoothFirstApproximation W (fun n => gPair n p) (aPair p) (fun k => jPair k p) :=
    smooth_first_bilinear bracket hW (hgFirst (pairFirst p)) (hgFirst (pairSecond p))
      (hC (pairFirst p)) (hC (pairSecond p))
      (fun n x hx => (hBound (pairFirst p) n x (hWKc hx)).1)
      (fun x hx => (hBound (pairFirst p) 0 x (hWKc hx)).2)
      (fun n x hx => (hBound (pairSecond p) n x (hWKc hx)).1)
      (fun x hx => (hBound (pairSecond p) 0 x (hWKc hx)).2)
  have hPairCont (p : Fin 6) : ContinuousOn (aPair p) Kc :=
    (bracket.continuous.comp_continuousOn ((hA (pairFirst p)).1.mono hKcU)).clm_apply
      ((hA (pairSecond p)).1.mono hKcU)
  have hPairSmooth (n : ℕ) (p : Fin 6) :
      ContDiff ℝ ∞ (gPair n p) ∧ HasCompactSupport (gPair n p) := by
    refine ⟨(bracket.contDiff.comp ((hg (pairFirst p)).1 n).1).clm_apply
      ((hg (pairSecond p)).1 n).1, ?_⟩
    apply (((hg (pairFirst p)).1 n).2).mono
    intro x hx
    apply Function.mem_support.mpr
    intro h0
    apply (Function.mem_support.mp hx)
    change bracket (g (pairFirst p) n x) (g (pairSecond p) n x) = 0
    rw [h0, map_zero]
    rfl
  have hFirst (r : Fin 4) : SmoothFirstApproximation W (fun n => f n r) (Q r) (DQ r) :=
    forcingPair_smoothFirst hW hPairFirst r
  exact ⟨f, fun n r => forcingPair_smoothCompact (hPairSmooth n) r,
    fun r => forcingPair_continuousOn hPairCont r, hFirst,
    fun r => the_actual_smooth_approximants_keep_their_same_first_weak_jet
      V W (fun n => f n r) (Q r) (DQ r) hW (hFirst r)⟩


end KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombForcingHasItsActualFirstWeakJet

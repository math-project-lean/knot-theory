import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitSatisfiesItsActualFlatWeakEquation

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram flatPrincipal quadraticRead)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue nativeLimitOrderedJet)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)

def ExpectedActualStoredCoulombLimitGivesItsSameFlatFourRows : Prop :=
  ∀ {K U P W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let μW := (volume : Measure E4).restrict W
    W ⊆ U → W ⊆ K → NativeCoulombLimitOf U P basis stage L →
    ∀ᵐ x ∂μW, ∀ r : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal r j i • J j i x) =
        -quadraticRead (1 : Gram) (fun i => A i x) r

def ExpectedActualStoredCoulombLimitGivesItsSameColorWeakFlatRows : Prop :=
  ∀ {K U P W : Set E4} {m : ℕ} (basis : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (stage : ℕ → NativeCoulombStage X)
    (L : NativeCoulombLimit K m),
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let μW := (volume : Measure E4).restrict W
    let a := fun (c : Fin m) (i : Fin 4) x => colorRead basis c (A i x)
    let d := fun (c : Fin m) (j i : Fin 4) x => colorRead basis c (J j i x)
    let g := fun (c : Fin m) (k : Fin 4) x =>
      -colorRead basis c (quadraticRead (1 : Gram) (fun i => A i x) k)
    IsCompact K → IsOpen W → W ⊆ U → U ⊆ K → NativeCoulombLimitOf U P basis stage L →
    (∀ c i, ContinuousOn (a c i) W ∧ MemLp (a c i) ⊤ μW ∧ MemLp (a c i) 2 μW) ∧
    (∀ c j i, MemLp (d c j i) 6 μW ∧ MemLp (d c j i) 2 μW) ∧
    (∀ c i, ContinuousOn (g c i) W ∧ MemLp (g c i) 2 μW) ∧
    (∀ᵐ x ∂μW, ∀ c r, (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal r j i * d c j i x) = g c r x) ∧
    ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∀ c j i, (∫ x, φ x * d c j i x ∂μW) =
        -(∫ x, fderiv ℝ φ x (S4StereographicMetric.basis j) * a c i x ∂μW)


open KnotHolonomy.FullContracts20261013.ASDGeometry (complementaryPair pairFirst pairSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (nativePairRead positiveProjectedPair sameSDRead curvedPrincipal firstPairs
   the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol
   the_same_coulomb_hodge_reads_its_actual_projected_pairs)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
   the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)

private theorem selfdual_read_add (F G : Fin 6 → V) (r : Fin 3) :
    sameSDRead (1 : Gram) (F + G) r = sameSDRead (1 : Gram) F r + sameSDRead (1 : Gram) G r := by
  simp only [sameSDRead, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem same_flat_rows_of_divergence_and_asd (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (hDiv : (∑ i : Fin 4, J i i) = 0)
    (hASD : ∀ p, nativePairRead (curvatureRow A J) p +
      nativePairRead (curvatureRow A J) (complementaryPair p) = 0) (r : Fin 4) :
    (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal r j i • J j i) =
      -quadraticRead (1 : Gram) A r := by
  have hFlat := the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.1
  simp_rw [← hFlat]
  refine Fin.cases ?_ (fun k => ?_) r
  · have hDiag (j : Fin 4) : (∑ i : Fin 4, curvedPrincipal (1 : Gram) 0 j i • J j i) =
        -(J j j) := by
      simp [curvedPrincipal, Matrix.one_apply, apply_ite, ite_smul]
    simp only [hDiag, Finset.sum_neg_distrib, hDiv, quadraticRead, Fin.cases_zero, neg_zero]
  · have hProjected (p : Fin 6) :
        positiveProjectedPair (1 : Gram) (nativePairRead (curvatureRow A J)) p = 0 := by
      simp [positiveProjectedPair,
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1,
        ite_smul, hASD p]
    have hZero := the_same_coulomb_hodge_reads_its_actual_projected_pairs.1
      (1 : Gram) (nativePairRead (curvatureRow A J)) 0 hProjected k
    have hPair : nativePairRead (curvatureRow A J) =
        nativePairRead (fun i j => J i j - J j i) +
          nativePairRead (fun i j => bracket (A i) (A j)) := rfl
    rw [hPair, selfdual_read_add, Pi.zero_apply, smul_zero] at hZero
    rw [the_same_coulomb_hodge_reads_its_actual_projected_pairs.2]
    exact eq_neg_of_add_eq_zero_left hZero

theorem the_actual_stored_coulomb_limit_gives_its_same_flat_four_rows :
    ExpectedActualStoredCoulombLimitGivesItsSameFlatFourRows := by
  intro K U P W m basis X stage L A J μW hWU hWK hL
  have hDiv : ∀ᵐ x ∂μW, (∑ i : Fin 4, J i i x) = 0 :=
    ae_mono (Measure.restrict_mono hWU le_rfl) hL.2.2.2.2.1
  have hASD : ∀ᵐ x ∂μW, ∀ p, nativePairRead (curvatureRow (fun i => A i x) (fun j i => J j i x)) p +
      nativePairRead (curvatureRow (fun i => A i x) (fun j i => J j i x)) (complementaryPair p) = 0 :=
    ae_mono (Measure.restrict_mono hWK le_rfl) hL.2.2.2.2.2.1
  filter_upwards [hDiv, hASD] with x hxDiv hxASD
  exact same_flat_rows_of_divergence_and_asd (fun i => A i x) (fun j i => J j i x) hxDiv hxASD

private theorem quadratic_read_continuousOn {K : Set E4} {A : Fin 4 → E4 → V}
    (hA : ∀ i, ContinuousOn (A i) K) (r : Fin 4) :
    ContinuousOn (fun x => quadraticRead (1 : Gram) (fun i => A i x) r) K := by
  refine Fin.cases ?_ (fun k => ?_) r
  · exact continuousOn_const
  · have hPair (p : Fin 6) :
        ContinuousOn (fun x => bracket (A (pairFirst p) x) (A (pairSecond p) x)) K :=
      (bracket.continuous.comp_continuousOn' (hA (pairFirst p))).clm_apply (hA (pairSecond p))
    change ContinuousOn (fun x =>
      bracket (A (pairFirst (firstPairs k)) x) (A (pairSecond (firstPairs k)) x) +
        ∑ p : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          (1 : Gram) (firstPairs k) p • bracket (A (pairFirst p) x) (A (pairSecond p) x)) K
    exact (hPair (firstPairs k)).add (continuousOn_finsetSum _ fun p _ => (hPair p).const_smul
      (FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (1 : Gram) (firstPairs k) p))

private theorem continuous_test_integrable {K W : Set E4} (hK : IsCompact K)
    (hW : MeasurableSet W) (hWK : W ⊆ K) [IsFiniteMeasure ((volume : Measure E4).restrict W)]
    {f : E4 → V} (hf : MemLp f 2 ((volume : Measure E4).restrict W))
    {ψ : E4 → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x => ψ x • f x) ((volume : Measure E4).restrict W) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  exact (hf.integrable (by norm_num)).bdd_smul C hψ.aestronglyMeasurable
    (ae_restrict_of_forall_mem hW fun x hx => hC x (hWK hx))

theorem the_actual_stored_coulomb_limit_gives_its_same_color_weak_flat_rows :
    ExpectedActualStoredCoulombLimitGivesItsSameColorWeakFlatRows := by
  intro K U P W m basis X stage L A J μW a d g hK hW hWU hUK hL
  have hWK := hWU.trans hUK
  let _ : IsFiniteMeasure μW := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hWK).trans_lt hK.measure_lt_top⟩
  have hValues := (the_same_actual_atlas_limit_has_its_native_strong_six_read
    K U P K m basis X stage L hK hK.measurableSet Subset.rfl hL).1
  obtain ⟨hWeak, hJ6, _⟩ :=
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
      K U P W m basis X stage L hK hW hWU hUK hL
  have hRestr : μW ≤ (volume : Measure E4).restrict K := Measure.restrict_mono hWK le_rfl
  have hForceC (c : Fin m) (i : Fin 4) : ContinuousOn (g c i) K :=
    ((colorRead basis c).continuous.comp_continuousOn'
      (quadratic_read_continuousOn (fun j => (hValues j).1) i)).neg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c i
    exact ⟨(colorRead basis c).continuous.comp_continuousOn' ((hValues i).1.mono hWK),
      (colorRead basis c).comp_memLp' ((hValues i).2.1.mono_measure hRestr),
      (colorRead basis c).comp_memLp' (hWeak.1 i)⟩
  · intro c j i
    exact ⟨(colorRead basis c).comp_memLp' (hJ6 j i),
      (colorRead basis c).comp_memLp' (hWeak.2.1 j i)⟩
  · intro c i
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hForceC c i)
    have hGC := (hForceC c i).mono hWK
    exact ⟨hGC, MemLp.of_bound (hGC.aestronglyMeasurable hW.measurableSet) C
      (ae_restrict_of_forall_mem hW.measurableSet fun x hx => hC x (hWK hx))⟩
  · filter_upwards [the_actual_stored_coulomb_limit_gives_its_same_flat_four_rows
        basis stage L hWU hWK hL] with x hx
    intro c r
    have h := congrArg (colorRead basis c) (hx r)
    simpa only [map_sum, map_smul, smul_eq_mul, map_neg, d, g] using h
  · intro φ hφ hφc hSupp c j i
    let ψ : E4 → ℝ := fun x => fderiv ℝ φ x (S4StereographicMetric.basis j)
    let T : V →L[ℝ] ℝ := colorRead basis c
    have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hLeft := continuous_test_integrable hK hW.measurableSet hWK (hWeak.2.1 j i) hφ.continuous
    have hRight := continuous_test_integrable hK hW.measurableSet hWK (hWeak.1 i) hψ
    have hVector := hWeak.2.2 φ hφ hφc hSupp j i
    change (∫ x, φ x * T (J j i x) ∂μW) = -(∫ x, ψ x * T (A i x) ∂μW)
    calc
      _ = T (∫ x, φ x • J j i x ∂μW) := by
        simpa only [Function.comp_apply, map_smul, smul_eq_mul] using T.integral_comp_comm hLeft
      _ = -T (∫ x, ψ x • A i x ∂μW) := by rw [hVector, map_neg]
      _ = _ := by
        congr 1
        simpa only [Function.comp_apply, map_smul, smul_eq_mul] using (T.integral_comp_comm hRight).symm

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombLimitSatisfiesItsActualFlatWeakEquation


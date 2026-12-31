import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue actualStageNativeValue)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack)

def ExpectedActualStoredCoulombStageRepsKeepTheirOriginalLimitValues : Prop :=
  ∀ (K E P : Set E4) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m)
    (π : ℕ → ℕ),
    let a := fun (n : ℕ) (k : Fin 4) (x : E4) =>
      recoverNativeColorValue b (fun c y =>
        @dite ℝ (y ∈ K) (Classical.propDecidable (y ∈ K))
          (fun hy => L.reps (π n) c k ⟨y, hy⟩) (fun _ => 0)) x
    IsCompact K → NativeCoulombLimitOf E P b s L → Tendsto π atTop atTop →
    ∀ k,
      ContinuousOn (nativeLimitValue b L k) K ∧
      (∀ n, ContinuousOn (a n k) K ∧
        a n k =ᵐ[(volume : Measure E4).restrict K] actualStageNativeValue s (π n) k) ∧
      TendstoUniformlyOn (fun n => a n k) (nativeLimitValue b L k) atTop K

def ExpectedActualStoredOrbitStageRepsKeepTheirOriginalPhysicalRows : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) (K E P : Set E4)
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (s : I → ℕ → NativeCoulombStage X)
    (L : I → NativeCoulombLimit K m) (π : ℕ → ℕ)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let V' := fun i => orbitStageChart O c r i '' U
    let back := orbitStageBack O c r
    let a := fun (n : ℕ) (i : I) (k : Fin 4) (x : E4) =>
      recoverNativeColorValue b (fun q y =>
        @dite ℝ (y ∈ K) (Classical.propDecidable (y ∈ K))
          (fun hy => (L i).reps (π n) q k ⟨y, hy⟩) (fun _ => 0)) x
    let A := fun (n : ℕ) (i : OrbitIndex ν I) k x =>
      (r i.2)⁻¹ • rotatedNativeForm 0 (O i.1).symm (τ i.1) (a n i.2) k (back i x)
    let Araw := fun (n : ℕ) (i : OrbitIndex ν I) k x =>
      (r i.2)⁻¹ • rotatedNativeForm 0 (O i.1).symm (τ i.1)
        (actualStageNativeValue (s i.2) (π n)) k (back i x)
    let Alim := fun (i : OrbitIndex ν I) k x =>
      (r i.2)⁻¹ • rotatedNativeForm 0 (O i.1).symm (τ i.1)
        (nativeLimitValue b (L i.2)) k (back i x)
    IsCompact K → U ⊆ K → (∀ i, NativeCoulombLimitOf E P b (s i) (L i)) →
    Tendsto π atTop atTop → (∀ i, 0 < r i) →
    ∀ i k,
      ContinuousOn (Alim i k) (V' i) ∧
      (∀ n, ContinuousOn (A n i k) (V' i) ∧
        A n i k =ᵐ[(volume : Measure E4).restrict (V' i)] Araw n i k) ∧
      TendstoUniformlyOn (fun n => A n i k) (Alim i k) atTop (V' i)

open scoped BoundedContinuousFunction
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
  (the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms)
open private nativeColorRep nativeColorRep_continuousOn nativeColorRep_norm_le
  nativeColorRep_sub actualStageNativeValue_ae_eq from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows

set_option Elab.async false

theorem the_actual_stored_coulomb_stage_reps_keep_their_original_limit_values :
    ExpectedActualStoredCoulombStageRepsKeepTheirOriginalLimitValues := by
  intro K E P m b X s L π a hK hL hπ k
  have hStage (n : ℕ) : a n k = nativeColorRep b (fun q => L.reps (π n) q k) := rfl
  have hLimit : nativeLimitValue b L k = nativeColorRep b (fun q => L.value q k) := rfl
  refine ⟨hLimit.symm ▸ nativeColorRep_continuousOn b _, fun n => ⟨?_, ?_⟩, ?_⟩
  · exact (hStage n).symm ▸ nativeColorRep_continuousOn b _
  · exact (hStage n).symm ▸ (actualStageNativeValue_ae_eq b s L hK.measurableSet hL (π n) k).symm
  · let err (n : ℕ) : ℝ := ∑ q : Fin m, ‖L.reps (π n) q k - L.value q k‖
    have hErr : Tendsto err atTop (𝓝 0) := by
      have hColor (q : Fin m) :
          Tendsto (fun n => ‖L.reps (π n) q k - L.value q k‖) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, sub_self, norm_zero] using
          (((hL.2.1 q k).comp hπ).sub (tendsto_const_nhds (x := L.value q k))).norm
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun q _ => hColor q)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_order.mp hErr).2 ε hε] with n hn x hx
    rw [dist_comm, dist_eq_norm, hStage n, hLimit, nativeColorRep_sub b _ _ hx]
    exact (nativeColorRep_norm_le b _ hx).trans_lt hn

theorem the_actual_stored_orbit_stage_reps_keep_their_original_physical_rows :
    ExpectedActualStoredOrbitStageRepsKeepTheirOriginalPhysicalRows.{u} := by
  intro ν ell _hν I K E P m b X s L π O c r U τ V' back a A Araw Alim hK hUK hL hπ hr i k
  have hNative := the_actual_stored_coulomb_stage_reps_keep_their_original_limit_values
    K E P m b X (s i.2) (L i.2) π hK (hL i.2) hπ
  obtain ⟨φ, hChart, hMeasured, _⟩ :=
    the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms ν I O c r hr
  let R := (O i.1).symm
  let D := actualOrthogonalAffine 0 R
  let g := D ∘ back i
  have hBack : ((φ i).symm : E4 → E4) = back i := (hChart i).2
  have hBackMaps : MapsTo (back i) (V' i) U := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    rwa [← (hChart i).1, ← hBack, Homeomorph.symm_apply_apply]
  have hRotationMaps : MapsTo D U U := by
    intro x hx
    simpa only [U, D, actualOrthogonalAffine, zero_add, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hx
  have hgMaps : MapsTo g (V' i) K := fun _ hx => hUK (hRotationMaps (hBackMaps hx))
  have hgCont : Continuous g := by
    have hD : Continuous D := continuous_const.add R.continuous
    exact hD.comp (hBack ▸ (φ i).symm.continuous)
  have hgMeasure : Measure.QuasiMeasurePreserving g (volume.restrict (V' i)) (volume.restrict K) := by
    have hD := (the_actual_orthogonal_affine_keeps_its_own_restricted_volume
      0 R U Metric.isOpen_ball.measurableSet).2.1.quasiMeasurePreserving
    have hBackVolume : Measure.QuasiMeasurePreserving (back i) volume volume :=
      hBack ▸ (hMeasured i).2
    exact (hD.comp hBackVolume).restrict hgMaps
  have hContinuous (f : Fin 4 → E4 → V) (hf : ∀ j, ContinuousOn (f j) K) :
      ContinuousOn (fun x => (r i.2)⁻¹ • rotatedNativeForm 0 R (τ i.1) f k (back i x)) (V' i) := by
    have hSum : ContinuousOn (fun x => ∑ j : Fin 4,
        rotationEntry R j k • actualAd (τ i.1) (f j (g x))) (V' i) := by
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      exact ((actualAd (τ i.1)).continuous.comp_continuousOn
        ((hf j).comp hgCont.continuousOn hgMaps)).const_smul (rotationEntry R j k)
    exact hSum.const_smul (r i.2)⁻¹
  refine ⟨hContinuous _ (fun j => (hNative j).1), fun n => ⟨?_, ?_⟩, ?_⟩
  · exact hContinuous _ (fun j => ((hNative j).2.1 n).1)
  · have hRows : ∀ᵐ x ∂(volume.restrict (V' i)), ∀ j : Fin 4,
        a n i.2 j (g x) = actualStageNativeValue (s i.2) (π n) j (g x) :=
      Filter.eventually_all.mpr fun j => hgMeasure.ae ((hNative j).2.1 n).2
    filter_upwards [hRows] with x hx
    change (r i.2)⁻¹ • (∑ j : Fin 4, rotationEntry R j k • actualAd (τ i.1) (a n i.2 j (g x))) =
      (r i.2)⁻¹ • (∑ j : Fin 4, rotationEntry R j k •
        actualAd (τ i.1) (actualStageNativeValue (s i.2) (π n) j (g x)))
    simp only [hx]
  · let F (n : ℕ) (j : Fin 4) (x : E4) := rotationEntry R j k • actualAd (τ i.1) (a n i.2 j (g x))
    let f (j : Fin 4) (x : E4) := rotationEntry R j k • actualAd (τ i.1) (nativeLimitValue b (L i.2) j (g x))
    have hDir (j : Fin 4) :
        TendstoUniformlyOn (fun n => F n j) (f j) atTop (V' i) := by
      have hj := (((hNative j).2.2).comp g).mono hgMaps
      have hScale : UniformContinuous (fun v : V => rotationEntry R j k • v) :=
        uniformContinuous_const_smul _
      exact (hScale.comp (actualAd (τ i.1)).isometry.uniformContinuous).comp_tendstoUniformlyOn hj
    have hSum (S : Finset (Fin 4)) :
        TendstoUniformlyOn (fun n x => ∑ j ∈ S, F n j x) (fun x => ∑ j ∈ S, f j x) atTop (V' i) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
      | insert j S hj ih =>
        simpa only [Finset.sum_insert hj, Pi.add_def] using (hDir j).add ih
    have hScale : UniformContinuous (fun v : V => (r i.2)⁻¹ • v) :=
      uniformContinuous_const_smul _
    exact hScale.comp_tendstoUniformlyOn (hSum Finset.univ)

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues

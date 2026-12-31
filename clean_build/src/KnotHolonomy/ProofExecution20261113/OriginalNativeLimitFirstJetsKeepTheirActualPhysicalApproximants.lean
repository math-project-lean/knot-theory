import KnotHolonomy.ProofExecution20261113.OriginalOrbitBaseOverlapHasItsActualSmoothJetApproximation
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeLimitFirstJetsKeepTheirActualPhysicalApproximants

universe u
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue nativeLimitOrderedJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (SmoothFirstApproximation)

def ExpectedActualNativeLimitFirstJetsKeepTheirSamePhysicalSmoothApproximation : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u)
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ)
    (K W₀ P : Set E4) (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (stage : I → ℕ → NativeCoulombStage X)
    (L : I → NativeCoulombLimit K m),
    let U := Metric.ball (0 : E4) (1 / 8)
    let V' := fun i => orbitStageChart O c r i '' U
    let back := orbitStageBack O c r
    let τ := actualFiniteDeckLift ν ell
    let Astar := fun i : OrbitIndex ν I =>
      rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
    let Jstar := fun i : OrbitIndex ν I =>
      rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
    let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
    let Jlim := fun (i : OrbitIndex ν I) j k x => ((r i.2)⁻¹)^2 • Jstar i j k (back i x)
    IsCompact K → U ⊆ W₀ → W₀ ⊆ K → (∀ i, 0 < r i) →
    (∀ i, NativeCoulombLimitOf W₀ P basis (stage i) (L i)) →
    ∀ (i : OrbitIndex ν I) (Kc Wc : Set E4),
      IsCompact Kc → Kc ⊆ V' i → IsOpen Wc → Wc ⊆ Kc →
      ∃ F : ℕ → Fin 4 → E4 → Matrix2,
        (∀ n k, ContDiff ℝ ∞ (F n k) ∧ HasCompactSupport (F n k)) ∧
        (∀ k, ContinuousOn (fun x => matrixRead (Alim i k x)) Kc ∧
          TendstoUniformlyOn (fun n => F n k) (fun x => matrixRead (Alim i k x)) atTop Kc ∧
          SmoothFirstApproximation Wc (fun n => F n k) (fun x => matrixRead (Alim i k x))
            (fun j x => matrixRead (Jlim i j k x))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, x ∈ Kc → ∀ k,
          ‖F n k x‖ ≤ C ∧ ‖matrixRead (Alim i k x)‖ ≤ C

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets
  (actualOrthogonalAffine the_actual_orthogonal_affine_keeps_its_own_restricted_volume)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (weakSixLocalDirection strongSixOnWindow)
open OriginalLocalWeakSixFirstJetsKeepTheirActualCompactApproximants
  (the_actual_local_weak_six_first_jet_has_its_same_supported_compact_approximation)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D Ball)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (StrongSixOn derivativeRow)
open OriginalExhaustedCoulombOverlapKeepsItsActualWeakJet (StrongLocalSix)
open OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
  (the_actual_strong_six_reads_keep_the_same_affine_pullback)
open OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
  (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open private physicalMatrixRead from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
open private basis_rotation from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
open private strongSix_pullback strongSix_sum from
  KnotHolonomy.ProofExecution20261113.OriginalOrbitNativeStrongLimitsKeepTheirActualOverlapReads
open private affineHomeomorph from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

private theorem strongSix_restrict {E : Type*} [NormedAddCommGroup E]
    {K S : Set E4} {f : ℕ → E4 → E} {a : E4 → E} (hSK : S ⊆ K)
    (h : strongSixOnWindow K f a) : strongSixOnWindow S f a := by
  have hle : (volume : Measure E4).restrict S ≤ volume.restrict K :=
    Measure.restrict_mono hSK le_rfl
  obtain ⟨hf, ha, hlim⟩ := h
  exact ⟨fun n => (hf n).mono_measure hle, ha.mono_measure hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hle)⟩

private theorem strongLocal_linear {K : Set E4} {f : ℕ → E4 → V} {a : E4 → V}
    (L : V →L[ℝ] Matrix2) (h : StrongLocalSix K f a) :
    StrongLocalSix K (fun n x => L (f n x)) (fun x => L (a x)) := by
  intro S hS hSK
  let μ : Measure E4 := volume.restrict S
  obtain ⟨hf, ha, hlim⟩ := h S hS hSK
  refine ⟨fun n => L.comp_memLp' (hf n), L.comp_memLp' ha, ?_⟩
  have hUpper : Tendsto (fun n => ENNReal.ofReal ‖L‖ *
      eLpNorm (fun x => f n x - a x) 6 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal ‖L‖) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => zero_le)
  intro n
  simp_rw [← L.map_sub]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.comp_memLp' ((hf n).sub ha)).aestronglyMeasurable
    (ae_of_all μ fun x => L.le_opNorm (f n x - a x)) 6

private theorem strongLocal_physical_pullback (z : E4) (s : ℝ) (hs : 0 < s)
    (R : E4 ≃ₗᵢ[ℝ] E4) {Kc Kn : Set E4} {f : ℕ → E4 → V} {a : E4 → V}
    (hMaps : MapsTo (fun x : E4 => R (z + s • x)) Kc Kn)
    (h : strongSixOnWindow Kn f a) :
    StrongLocalSix Kc (fun n x => f n (R (z + s • x))) (fun x => a (R (z + s • x))) := by
  let T := actualOrthogonalAffine 0 R
  have hT (x : E4) : T x = R x := zero_add _
  have hCont : Continuous T := continuous_const.add R.continuous
  obtain ⟨hEmb, hVol, _⟩ :=
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume 0 R ∅ MeasurableSet.empty
  change MeasurableEmbedding T at hEmb
  change MeasurePreserving T volume volume at hVol
  have hMap (S : Set E4) (_hS : IsCompact S) :
      Measure.map T (volume.restrict S) = (1 : ℝ≥0∞) • volume.restrict (T '' S) := by
    have hEq := (hVol.restrict_preimage_emb hEmb (T '' S)).map_eq
    change Measure.map T (volume.restrict (T ⁻¹' (T '' S))) = volume.restrict (T '' S) at hEq
    rw [Set.preimage_image_eq S hEmb.injective] at hEq
    simpa only [one_smul] using hEq
  have hRot := strongSix_pullback T hCont hEmb
    (U := Kn) (W := T ⁻¹' Kn) (fun _ hx => hx) 1 (by norm_num) hMap
    (fun _ _ hSubset => strongSix_restrict hSubset h)
  have hBack : MapsTo (fun x : E4 => z + s • x) Kc (T ⁻¹' Kn) := by
    intro x hx
    change T (z + s • x) ∈ Kn
    rw [hT]
    exact hMaps hx
  have hAff := the_actual_strong_six_reads_keep_the_same_affine_pullback
    V z s 1 Kc (T ⁻¹' Kn) id (fun n => f n ∘ T) (a ∘ T) hs hBack tendsto_id hRot
  simpa only [Function.comp_apply, id_eq, one_smul, hT] using hAff

private theorem uniform_finset {ι : Type*} (t : Finset ι)
    {K : Set E4} {f : ℕ → ι → E4 → Matrix2} {a : ι → E4 → Matrix2}
    (h : ∀ b ∈ t, TendstoUniformlyOn (fun n => f n b) (a b) atTop K) :
    TendstoUniformlyOn (fun n x => ∑ b ∈ t, f n b x)
      (fun x => ∑ b ∈ t, a b x) atTop K := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Matrix2)) atTop (𝓝 0)).tendstoUniformlyOn_const K
  | insert b t hb ih =>
    have hRest := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    have hSum := (h b (Finset.mem_insert_self b t)).add hRest
    change TendstoUniformlyOn (fun n x => f n b x + ∑ c ∈ t, f n c x)
      (fun x => a b x + ∑ c ∈ t, a c x) atTop K at hSum
    simpa only [Finset.sum_insert hb] using hSum

private def physicalRead (τ : SU2) : V →L[ℝ] Matrix2 :=
  physicalMatrixRead.toContinuousLinearMap.comp (actualAd τ).toContinuousLinearMap

private def valueTerm (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    (k b : Fin 4) : V →L[ℝ] Matrix2 :=
  (s * rotationEntry R b k) • M

private def rowTerm (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    (j k a b : Fin 4) : V →L[ℝ] Matrix2 :=
  (s ^ 2 * (rotationEntry R a j * rotationEntry R b k)) • M

private def movedValue (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    (T : E4 → E4) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) : Matrix2 :=
  ∑ b : Fin 4, valueTerm s R M k b (A b (T x))

private def movedRow (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    (T : E4 → E4) (J : Fin 4 → Fin 4 → E4 → V) (j k : Fin 4) (x : E4) : Matrix2 :=
  ∑ a : Fin 4, ∑ b : Fin 4, rowTerm s R M j k a b (J a b (T x))

private theorem movedValue_actual (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (back : E4 → E4) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) :
    movedValue s R (physicalRead τ) (R ∘ back) A k x =
      matrixRead (s • rotatedNativeForm 0 R τ A k (back x)) := by
  change _ = physicalMatrixRead (s • rotatedNativeForm 0 R τ A k (back x))
  simp only [movedValue, valueTerm, _root_.smul_apply, physicalRead,
    ContinuousLinearMap.comp_apply, Function.comp_apply, rotatedNativeForm,
    actualOrthogonalAffine, zero_add, map_smul, map_sum, Finset.smul_sum, smul_smul]
  rfl

private theorem movedRow_actual (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (back : E4 → E4) (J : Fin 4 → Fin 4 → E4 → V) (j k : Fin 4) (x : E4) :
    movedRow s R (physicalRead τ) (R ∘ back) J j k x =
      matrixRead (s ^ 2 • rotatedNativeOrderedJet 0 R τ J j k (back x)) := by
  change _ = physicalMatrixRead (s ^ 2 • rotatedNativeOrderedJet 0 R τ J j k (back x))
  simp only [movedRow, rowTerm, _root_.smul_apply, physicalRead,
    ContinuousLinearMap.comp_apply, Function.comp_apply, rotatedNativeOrderedJet,
    actualOrthogonalAffine, zero_add, map_smul, map_sum, Finset.smul_sum, smul_smul]
  rfl

private theorem movedValue_derivative (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    {T : E4 → E4} (A : Fin 4 → E4 → V) (hA : ∀ b, Differentiable ℝ (A b))
    (x : E4) (hT : HasFDerivAt T (s • R.toContinuousLinearEquiv.toContinuousLinearMap) x)
    (j k : Fin 4) :
    derivativeRow (movedValue s R M T A k) j x =
      movedRow s R M T (fun a b => D (A b) a) j k x := by
  let R' := R.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun b => valueTerm s R M k b
  let A' := fun b => fderiv ℝ (A b) (T x)
  have hTerm (b : Fin 4) : HasFDerivAt (fun y => L b (A b (T y)))
      ((L b).comp ((A' b).comp (s • R'))) x :=
    (L b).hasFDerivAt.comp x (((hA b (T x)).hasFDerivAt).comp x hT)
  have hSum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun b _ => hTerm b)
  change fderiv ℝ (fun y => ∑ b : Fin 4, L b (A b (T y))) x
    (S4StereographicMetric.basis j) = _
  rw [hSum.fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, map_smul, R',
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [← basis_rotation R j]
  simp only [map_sum, map_smul, Finset.smul_sum, L, valueTerm,
    _root_.smul_apply, smul_smul]
  rw [Finset.sum_comm]
  unfold movedRow rowTerm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [_root_.smul_apply, A', D]
  congr 1
  ring

private theorem movedValue_bound (s : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (M : V →L[ℝ] Matrix2)
    (T : E4 → E4) (A : Fin 4 → E4 → V) (k : Fin 4) (x : E4) (B : Fin 4 → ℝ)
    (hB : ∀ b, ‖A b (T x)‖ ≤ B b) :
    ‖movedValue s R M T A k x‖ ≤ ∑ b : Fin 4, ‖valueTerm s R M k b‖ * B b := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun b _ =>
    ((valueTerm s R M k b).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB b) (valueTerm s R M k b).opNorm_nonneg)

theorem the_same_actual_native_limit_first_jets_keep_their_physical_smooth_approximation :
    ExpectedActualNativeLimitFirstJetsKeepTheirSamePhysicalSmoothApproximation.{u} := by
  intro ν ell _ I O c r K W₀ P m basis X stage L U V' back τ Astar Jstar Alim Jlim
    hK hUW hWK hr hL i Kc Wc hKc hKcV _hWc hWcK
  classical
  let A := nativeLimitValue basis (L i.2)
  let J := nativeLimitOrderedJet basis (L i.2)
  let R := (O i.1).symm
  let s := (r i.2)⁻¹
  let z := -(s • O i.1 (c i.2))
  let T : E4 → E4 := R ∘ back i
  let Kn := T '' Kc
  let M := physicalRead (τ i.1)
  have hs : 0 < s := inv_pos.mpr (hr i.2)
  have hAffine : back i = fun x => z + s • x := by
    funext x
    change s • (x - O i.1 (c i.2)) = z + s • x
    rw [smul_sub, sub_eq_add_neg, add_comm]
  let e : E4 ≃ₜ E4 := (affineHomeomorph z s hs.ne').trans
    R.toContinuousLinearEquiv.toHomeomorph
  have he : (e : E4 → E4) = T := by
    rw [show T = R ∘ back i from rfl, hAffine]
    rfl
  have hT : Continuous T := he ▸ e.continuous
  have hTDeriv (x : E4) :
      HasFDerivAt T (s • R.toContinuousLinearEquiv.toContinuousLinearMap) x := by
    let R' := R.toContinuousLinearEquiv.toContinuousLinearMap
    have hBack : HasFDerivAt (fun y : E4 => z + s • y) (s • ContinuousLinearMap.id ℝ E4) x :=
      ((hasFDerivAt_id x).const_smul s).const_add z
    have hTR : T = R' ∘ fun y => z + s • y := by
      funext y
      exact congrArg R (congrFun hAffine y)
    rw [hTR]
    change HasFDerivAt (R' ∘ fun y => z + s • y) (s • R') x
    simpa only [ContinuousLinearMap.comp_smulₛₗ, ContinuousLinearMap.comp_id, RingHom.id_apply] using
      (R'.hasFDerivAt.comp x hBack)
  have hTSmooth : ContDiff ℝ ∞ T := by
    rw [show T = R ∘ back i from rfl, hAffine]
    exact R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_const.add (contDiff_id.const_smul s))
  have hMaps : MapsTo T Kc Kn := fun x hx => mem_image_of_mem T hx
  obtain ⟨_, _, _, _, hLeft, _⟩ :=
    the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i i hr
  have hKnU : Kn ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hKcV hx
    change R (orbitStageBack O c r i (orbitStageChart O c r i y)) ∈ U
    rw [hLeft y]
    change dist (R y) 0 < (1 : ℝ) / 8
    change dist y 0 < (1 : ℝ) / 8 at hy
    simpa only [dist_zero_right, R.norm_map] using hy
  have hKn : IsCompact Kn := hKc.image hT
  have hU : IsOpen U := Metric.isOpen_ball
  have hUBall : U ⊆ Ball := Metric.ball_subset_ball (by norm_num : (1 : ℝ) / 8 ≤ 1)
  obtain ⟨hValues, _⟩ := the_same_actual_atlas_limit_has_its_native_strong_six_read
    K W₀ P U m basis X (stage i.2) (L i.2) hK hU.measurableSet (hUW.trans hWK) (hL i.2)
  obtain ⟨hRows, hJetSix, _⟩ :=
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
      K W₀ P U m basis X (stage i.2) (L i.2) hK hU hUW hWK (hL i.2)
  let μU : Measure E4 := volume.restrict U
  let _ : IsFiniteMeasure μU := isFiniteMeasure_restrict.mpr
    ((Metric.isBounded_ball : Bornology.IsBounded U).measure_lt_top (μ := volume)).ne
  have hWeak (b a : Fin 4) : MemLp (J a b) 6 μU ∧ weakSixLocalDirection U (A b) (J a b) a :=
    ⟨hJetSix a b, fun φ hφ hφcs hφU => hRows.2.2 φ hφ hφcs hφU a b⟩
  have hApprox (b : Fin 4) :=
    the_actual_local_weak_six_first_jet_has_its_same_supported_compact_approximation
      V U Kn Kn (A b) (fun a => J a b) hU hUBall hKn hKnU hKn.measurableSet Subset.rfl
      (hValues b).1 ((hValues b).2.1.mono_exponent le_top) (hWeak b)
  choose g hg using hApprox
  choose B hB hBound using fun b => (hg b).2.2.2.2
  let F := fun n k => movedValue s R M T (fun b => g b n) k
  have hF (n : ℕ) (k : Fin 4) : ContDiff ℝ ∞ (F n k) ∧ HasCompactSupport (F n k) := by
    refine ⟨?_, ?_⟩
    · exact ContDiff.sum fun b _ =>
        (valueTerm s R M k b).contDiff.comp (((hg b).1 n).1.comp hTSmooth)
    · have hTerm (b : Fin 4) : HasCompactSupport (fun x => valueTerm s R M k b (g b n (T x))) := by
        have hp : HasCompactSupport ((g b n) ∘ T) := by
          rw [← he]
          exact ((hg b).1 n).2.comp_homeomorph e
        exact hp.comp_left ((valueTerm s R M k b).map_zero)
      have hSum := HasCompactSupport.finset_sum (s := Finset.univ) (fun b _ => hTerm b)
      have hEq : F n k = ∑ b : Fin 4, fun x => valueTerm s R M k b (g b n (T x)) := by
        funext x
        exact (Finset.sum_apply x (Finset.univ : Finset (Fin 4))
          (fun b y => valueTerm s R M k b (g b n (T y)))).symm
      rwa [hEq]
  have hLimitValue (k : Fin 4) : movedValue s R M T A k = fun x => matrixRead (Alim i k x) :=
    funext (movedValue_actual s R (τ i.1) (back i) A k)
  have hLimitRow (j k : Fin 4) : movedRow s R M T J j k = fun x => matrixRead (Jlim i j k x) :=
    funext (movedRow_actual s R (τ i.1) (back i) J j k)
  have hUniform (k : Fin 4) :
      TendstoUniformlyOn (fun n => F n k) (movedValue s R M T A k) atTop Kc := by
    apply uniform_finset Finset.univ
    intro b _
    exact (valueTerm s R M k b).uniformContinuous.comp_tendstoUniformlyOn
      ((((hg b).2.1).comp T).mono hMaps)
  have hL6 {f : ℕ → E4 → V} {a : E4 → V} (h : strongSixOnWindow Kn f a) :
      StrongLocalSix Kc (fun n x => f n (T x)) (fun x => a (T x)) := by
    have hTform : T = fun x => R (z + s • x) := by rw [show T = R ∘ back i from rfl, hAffine]; rfl
    rw [hTform] at hMaps ⊢
    exact strongLocal_physical_pullback z s hs R hMaps h
  have hValueSix (k : Fin 4) : StrongLocalSix Kc (fun n => F n k) (movedValue s R M T A k) :=
    strongSix_sum Finset.univ fun b _ =>
      strongLocal_linear (valueTerm s R M k b) (hL6 (hg b).2.2.1)
  have hJetsSix (j k : Fin 4) :
      StrongLocalSix Kc (fun n => derivativeRow (F n k) j) (movedRow s R M T J j k) := by
    have hEq (n : ℕ) : derivativeRow (F n k) j =
        movedRow s R M T (fun a b => D (g b n) a) j k := by
      funext x
      exact movedValue_derivative s R M (fun b => g b n)
        (fun b => ((hg b).1 n).1.differentiable (by simp)) x (hTDeriv x) j k
    simp only [hEq]
    exact strongSix_sum Finset.univ fun a _ => strongSix_sum Finset.univ fun b _ =>
      strongLocal_linear (rowTerm s R M j k a b) (hL6 ((hg b).2.2.2.1 a))
  have hKcCont (k : Fin 4) : ContinuousOn (movedValue s R M T A k) Kc := by
    exact continuousOn_finsetSum _ fun b _ =>
      (valueTerm s R M k b).continuous.comp_continuousOn
        ((hValues b).1.comp hT.continuousOn (hMaps.mono_right hKnU))
  refine ⟨F, hF, fun k => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hLimitValue]
    exact hKcCont k
  · rw [← hLimitValue]
    exact hUniform k
  · rw [← hLimitValue]
    refine ⟨fun n => (hF n k).1.contDiffOn, (hUniform k).mono hWcK,
      strongSix_restrict hWcK (hValueSix k Kc hKc Subset.rfl), ?_⟩
    intro j
    change StrongSixOn Wc (fun n => derivativeRow (F n k) j) (fun x => matrixRead (Jlim i j k x))
    rw [← hLimitRow j k]
    exact strongSix_restrict hWcK (hJetsSix j k Kc hKc Subset.rfl)
  · let Ck := fun k : Fin 4 => ∑ b : Fin 4, ‖valueTerm s R M k b‖ * B b
    have hCk (k : Fin 4) : 0 ≤ Ck k :=
      Finset.sum_nonneg fun b _ => mul_nonneg (valueTerm s R M k b).opNorm_nonneg (hB b)
    refine ⟨∑ k : Fin 4, Ck k, Finset.sum_nonneg fun k _ => hCk k, ?_⟩
    intro n x hx k
    have hle : Ck k ≤ ∑ l : Fin 4, Ck l :=
      Finset.single_le_sum (fun l _ => hCk l) (Finset.mem_univ k)
    rw [← congrFun (hLimitValue k) x]
    exact ⟨(movedValue_bound s R M T (fun b => g b n) k x B
      (fun b => (hBound b n (T x) (hMaps hx)).1)).trans hle,
      (movedValue_bound s R M T A k x B
        (fun b => (hBound b n (T x) (hMaps hx)).2)).trans hle⟩


end KnotHolonomy.ProofExecution20261113.OriginalNativeLimitFirstJetsKeepTheirActualPhysicalApproximants

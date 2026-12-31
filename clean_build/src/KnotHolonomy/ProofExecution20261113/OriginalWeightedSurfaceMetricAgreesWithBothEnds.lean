import KnotHolonomy.ProofExecution20261113.OriginalSeamProductFormsGiveTheSurfaceMetric

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNativeEndNormalMetric CompletionNormalMetricSeam
open CompletionOrientedNormalFrame CompletionNormalQuotientLocalFactory
open OriginalNormalChartWeightsCompleteTheSeamCutoff
open OriginalSeamProductFormsGiveTheSurfaceMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedSurfaceMetricAgreesWithBothEnds

-- Take the derivative of the inverse chart. It maps the tangent space
-- of the surface into the fixed Euclidean model at every chart point.
set_option maxHeartbeats 650000 in
private theorem chartVelocity :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (f : Completion.Surface d → Model 2) (U : Set (Completion.Surface d)),
    IsOpen U → ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ f U →
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, Model 2) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => mvfderiv (𝓡 2) f x.proj x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' U) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro f U ho hf
  have ht := hf.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    ho.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 2) 𝓘(ℝ, Model 2) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro x hx
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x.proj))
      (mfderiv (𝓡 2) 𝓘(ℝ, Model 2) f x.proj x.2) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x.proj))
      (mfderivWithin (𝓡 2) 𝓘(ℝ, Model 2) f U x.proj x.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx)]

-- Outside the chart the raw pullback need only be nonnegative. It will
-- be multiplied by a weight which vanishes on a neighborhood there.
set_option maxHeartbeats 650000 in
private theorem chartForm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ a : Completion.Surface d,
    ∃ C : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
      (∀ p (u v : TangentSpace (𝓡 2) p), C p u v = C p v u) ∧
      (∀ p (u : TangentSpace (𝓡 2) p), 0 ≤ C p u u) ∧
      (∀ p ∈ localBaseSet d a, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < C p u u) ∧
      ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => C x.proj x.2 x.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a
  let c := surfaceChart d a
  obtain ⟨ht, _, hf, hg⟩ := surfaceChart_spec d a
  have hd : c.MDifferentiable 𝓘(ℝ, Model 2) (𝓡 2) :=
    ⟨hf.mdifferentiableOn (by simp), hg.mdifferentiableOn (by simp)⟩
  let D : Completion.Surface d → Model 2 →L[ℝ] Model 2 :=
    fun p => mvfderiv (𝓡 2) (⇑c.symm) p
  let C : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
    fun p => show Model 2 →L[ℝ] Model 2 →L[ℝ] ℝ from
      (innerSL ℝ (E := Model 2)).bilinearComp (D p) (D p)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro p u v
    exact real_inner_comm (D p v) (D p u)
  · intro p u
    exact real_inner_self_nonneg (x := D p u)
  · intro p hp u hu
    have hi : Injective (D p) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c.symm p)).injective.comp
        (hd.symm.mfderiv_injective (show p ∈ c.target from ht.symm ▸ hp))
    exact real_inner_self_pos.mpr (show D p u ≠ 0 from
      fun h => hu (hi (h.trans (map_zero _).symm)))
  · rw [← ht]
    have hv := chartVelocity d c.symm c.target c.open_target hg
    exact (((innerSL ℝ (E := Model 2)).contDiff.contMDiff.comp_contMDiffOn hv).clm_apply hv)

-- Smooth extension by zero uses the topological support of the weight.
-- There is no need to assume any regularity of Q outside the patch.
set_option maxHeartbeats 650000 in
private theorem supportedQuadratic :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (U : Set (Completion.Surface d)) (w : Completion.Surface d → ℝ)
    (Q : TangentBundle (𝓡 2) (Completion.Surface d) → ℝ),
    IsOpen U → ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w → tsupport w ⊆ U →
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞ Q
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' U) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => w x.proj * Q x) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro U w Q ho hw hs hQ x
  have hπ : ContMDiff (𝓡 2).tangent (𝓡 2) ∞
      (fun y : TangentBundle (𝓡 2) (Completion.Surface d) => y.proj) := contMDiff_proj _
  by_cases hp : x.proj ∈ U
  · have hU : (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' U ∈ 𝓝 x :=
      hπ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)
    exact ((hw.comp hπ) x).mul (hQ.contMDiffAt hU)
  · have hz : w =ᶠ[𝓝 x.proj] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hs h))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h0 : ∀ᶠ y in 𝓝 x, w y.proj = 0 := (hπ x).continuousAt.eventually hz
    filter_upwards [h0] with y hy
    exact (congrArg (fun t : ℝ => t * Q y) hy).trans (zero_mul _)

-- Use exactly the finite weights subordinate to the normal chart cover.
-- On the unit locus of the cutoff all interior terms vanish, including
-- the terms from charts whose unweighted values were unconstrained.
set_option maxHeartbeats 1100000 in
private theorem extendForm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ A : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), A p u v = A p v u) →
    (∀ p ∈ seamDomain d, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < A p u u) →
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => A x.proj x.2 x.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 2) (Completion.Surface d) →
          Completion.Surface d) ⁻¹' seamDomain d) →
    ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
      (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
      (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) ∧
      ∀ p, normalCutoff d p = 1 → B p = A p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro A hsym hpos hsm
  let τ := normalCutoff d
  obtain ⟨hτ, hbounds, hseam, _, _, _, _, _, _, s, ρ, hρ, hnn, _, hsupp,
    _, _, _, _, _, _, _, hfixed, hactive, _⟩ :=
    the_normal_chart_weights_complete_the_seam_cutoff d
  choose C hCs hCn hCp hCm using chartForm d
  let B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
    fun p => τ p • A p + ∑ i ∈ s, ρ i p • C i p
  have heval (p : Completion.Surface d) (u v : TangentSpace (𝓡 2) p) :
      B p u v = τ p * A p u v + ∑ i ∈ s, ρ i p * C i p u v := by
    simp only [B, _root_.add_apply, sum_apply, _root_.smul_apply, smul_eq_mul]
  have hunit (p : Completion.Surface d) (hp : τ p = 1) : B p = A p := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [heval, hp, one_mul, hfixed p hp, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨B, ?_, ?_, ?_, hunit⟩
  · intro p u v
    rw [heval, heval, hsym p u v]
    apply congrArg (fun z => τ p * A p v u + z)
    apply Finset.sum_congr rfl
    intro i _
    rw [hCs i p u v]
  · intro p u hu
    have hmem (hp : τ p ≠ 0) : p ∈ seamDomain d := by
      apply hseam
      exact subset_tsupport _ (mem_support.mpr hp)
    by_cases h : τ p = 1
    · rw [hunit p h]
      exact hpos p (hmem (by rw [h]; exact one_ne_zero)) u hu
    rw [heval]
    have h₀ : 0 ≤ τ p * A p u u := by
      by_cases hz : τ p = 0
      · rw [hz, zero_mul]
      exact mul_nonneg (hbounds p).1 (hpos p (hmem hz) u hu).le
    obtain ⟨i, hi, hp, hiw⟩ := hactive p h
    exact add_pos_of_nonneg_of_pos h₀ (Finset.sum_pos'
      (fun j _ => mul_nonneg (hnn j p) (hCn j p u))
      ⟨i, hi, mul_pos hiw (hCp i p hp u hu)⟩)
  · simp only [heval]
    have h₀ := supportedQuadratic d (seamDomain d) τ _
      (seamDomain_open d) hτ hseam hsm
    apply h₀.add
    apply contMDiff_finsetSum
    intro i _
    exact supportedQuadratic d (localBaseSet d i) (ρ i) _
      (localBaseSet_isOpen d i) (hρ i) (hsupp i) (hCm i)

-- The time inclusion preserves the scalar coordinate exactly, including
-- at the derivative level. Both source and target are open real intervals.
private theorem timeInclusion {K : Representative} (d : ImmersedDisk K)
    (x : Completion.PositiveTime) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveToSeam d) x
      (ContinuousLinearMap.id ℝ ℝ) := by
  let I := 𝓘(ℝ, ℝ)
  have hs : ContMDiffAt I I ∞ (positiveToSeam d) x := by
    apply (ContMDiffAt.subtypeVal_comp_iff (Completion.seamTimeOpen d)
      (positiveToSeam d) x).mp
    exact (contMDiff_subtype_val (U := Completion.positiveTimeOpen)).contMDiffAt
  refine ⟨hs.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (positiveToSeam d)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x ((extChartAt I x).symm v) = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

-- Transfer the identity to the given open end parametrization. The two
-- time intervals have different bases but the same model tangent vector.
set_option maxHeartbeats 800000 in
private theorem positiveEnds :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      normalCutoff d (seamSurface d e t) = 1 →
      ∀ (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) →
    ∀ (e : Bool) (t : Circle × Completion.PositiveTime) (u v : TangentSpace Completion.surfaceEndModel t),
        B (endSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro B h e t u v
  let j : Circle × Completion.PositiveTime → Circle × Completion.SeamTime d :=
    Prod.map id (positiveToSeam d)
  have he : endSurface d e = seamSurface d e ∘ j :=
    funext (fun p => (seamSurface_positive d e p).symm)
  have hj : MDifferentiableAt Completion.surfaceEndModel Completion.surfaceEndModel j t :=
    (mdifferentiableAt_id (I := 𝓡 1)).prodMap' (timeInclusion d t.2).mdifferentiableAt
  have hD : mfderiv Completion.surfaceEndModel Completion.surfaceEndModel j t =
      ContinuousLinearMap.id ℝ (Model 1 × ℝ) := by
    change mfderiv Completion.surfaceEndModel Completion.surfaceEndModel
      (Prod.map id (positiveToSeam d)) t = _
    rw [mfderiv_prodMap (mdifferentiableAt_id (I := 𝓡 1))
      (timeInclusion d t.2).mdifferentiableAt, mfderiv_id, (timeInclusion d t.2).mfderiv]
    rfl
  have hm : endSurface d e t ∈ closedEnds d := by
    cases e
    · exact ⟨(Completion.innerSourceBoundary d t.1, Completion.positiveTimeToEndTime t.2), rfl⟩
    · exact ⟨(Completion.outerSourceBoundary d t.1, Completion.positiveTimeToEndTime t.2), rfl⟩
  have hnear : {p | normalCutoff d p = 1} ∈ 𝓝ˢ (closedEnds d) :=
    (normalCutoff_spec d).2.1
  have hτ : normalCutoff d (seamSurface d e (j t)) = 1 := by
    rw [he] at hm
    have hone := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hnear _ hm)
    exact hone
  have hf := (seamSurface_smooth d e (j t)).mdifferentiableAt (by simp)
  rw [he, mfderiv_comp t hf hj, hD]
  exact h e (j t) hτ u v

-- A single smooth quadratic form on the entire surface, strictly
-- positive off the zero section and with the prescribed value on both
-- open ends and throughout the unit locus in the extended seams.
set_option maxHeartbeats 650000 in
theorem weighted_surface_metric_agrees_with_both_ends :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      normalCutoff d (seamSurface d e t) = 1 →
      ∀ (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) ∧
    ∀ (e : Bool) (t : Circle × Completion.PositiveTime) (u v : TangentSpace Completion.surfaceEndModel t),
        B (endSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  obtain ⟨A, ha, hp, hs, he⟩ := seam_product_forms_give_the_surface_metric d
  obtain ⟨B, hb, hbpos, hbsm, hunit⟩ := extendForm d A ha hp hs
  have hends :
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      normalCutoff d (seamSurface d e t) = 1 →
      ∀ (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) := by
    intro e t ht u v
    rw [hunit _ ht]
    exact he e t u v
  exact ⟨B, hb, hbpos, hbsm, hends, positiveEnds d B hends⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∃ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) ∧
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) ∧
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      normalCutoff d (seamSurface d e t) = 1 →
      ∀ (u v : TangentSpace Completion.surfaceEndModel t),
        B (seamSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1) ∧
    ∀ (e : Bool) (t : Circle × Completion.PositiveTime) (u v : TangentSpace Completion.surfaceEndModel t),
        B (endSurface d e t)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t u)
          (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) t v) =
          u.2 * v.2 + tubeLongitudinalSpeed (ASDGeometry.endKnot (K := K) e) t.1 ^ 2 *
            tubeLongitudeForm t.1 u.1 * tubeLongitudeForm t.1 v.1 := weighted_surface_metric_agrees_with_both_ends

end KnotHolonomy.ProofExecution20261113.OriginalWeightedSurfaceMetricAgreesWithBothEnds

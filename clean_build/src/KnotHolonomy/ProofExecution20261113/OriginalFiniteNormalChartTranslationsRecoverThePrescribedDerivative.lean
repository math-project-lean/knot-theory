import KnotHolonomy.ProofExecution20261113.OriginalOneNormalChartTranslationAddsItsProjectedDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTopology
open CompletionNormalQuotientTransport
open OriginalOneNormalChartTranslationAddsItsProjectedDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteNormalChartTranslationsRecoverThePrescribedDerivative

section NearAxis

attribute [local instance] Classical.propDecidable

-- Use smoothness at every nearby input. The coordinate expression agrees locally
-- with V throughout a neighborhood on which the source condition persists.
private theorem smooth_translation_near
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (c : OpenPartialHomeomorph P (Model 4))
    (B : Model 2 →L[ℝ] Model 4) (U V : X → P) (R : X → Model 2) (x : X)
    (hformula : ∀ u, V u = if R u = 0 then U u else c.symm (c (U u) + B (R u)))
    (hU : ∀ᶠ y in 𝓝 x, ContMDiffAt I (𝓡 4) ∞ U y)
    (hR : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Model 2) ∞ R y)
    (hzero : R x = 0) (hx : U x ∈ c.source)
    (hc : ∀ y ∈ c.source, ContMDiffAt (𝓡 4) (𝓡 4) ∞ c y)
    (hi : ∀ y ∈ c.target, ContMDiffAt (𝓡 4) (𝓡 4) ∞ c.symm y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I (𝓡 4) ∞ V y := by
  let D := fun u => c (U u) + B (R u)
  have hs : ∀ᶠ y in 𝓝 x, U y ∈ c.source :=
    hU.self_of_nhds.continuousAt (c.open_source.mem_nhds hx)
  have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt I (𝓡 4) ∞ D y := by
    filter_upwards [hs, hU, hR] with y hy hUy hRy
    have hB : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ B (R y) :=
      (B.contDiff (n := ∞)).contMDiff.contMDiffAt
    exact ((hc (U y) hy).comp y hUy).add (hB.comp y hRy)
  have hxD : D x ∈ c.target := by
    dsimp only [D]
    rw [hzero, map_zero, add_zero]
    exact c.map_source hx
  have ht : ∀ᶠ y in 𝓝 x, D y ∈ c.target :=
    hd.self_of_nhds.continuousAt (c.open_target.mem_nhds hxD)
  have he : ∀ᶠ y in 𝓝 x, V y = (c.symm ∘ D) y := by
    filter_upwards [hs] with y hy
    rw [hformula]
    by_cases hz : R y = 0
    · rw [ite_eq_left hz]
      change U y = c.symm (c (U y) + B (R y))
      rw [hz, map_zero, add_zero, c.left_inv hy]
    · exact ite_eq_right hz
  filter_upwards [hd, ht, he.eventually_nhds] with y hdy hty hey
  exact ((hi (D y) hty).comp y hdy).congr_of_eventuallyEq hey

end NearAxis

-- The prior map is used as the input of the next translation. Its values
-- on the axis stay fixed, so every projection in the sum is based at the
-- original surface point, even when the translations use different charts.
private theorem finite_translations :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F x) →
    ∀ {ι : Type} (s : Finset ι) (b : ι → Completion.Surface d) (R : ι → X → Model 2),
    (∀ i ∈ s, ∀ p, R i (z p) = 0) →
    (∀ i ∈ s, ∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I 𝓘(ℝ, Model 2) ∞ (R i) x) →
    (∀ i ∈ s, ∀ p, p ∉ localBaseSet d (b i) → R i =ᶠ[𝓝 (z p)] 0) →
    ∃ F' : X → Completion.Ambient d,
      (∀ x, (∀ i ∈ s, R i x = 0) → F' x = F x) ∧
      (∀ p, F' (z p) = Completion.surfaceMap d p) ∧
      (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F' x) ∧
      ∀ (p : Completion.Surface d) (γ : Model 2 → X), γ 0 = z p →
        ContMDiffAt 𝓘(ℝ, Model 2) I ∞ γ 0 →
        ∀ a, p ∈ localBaseSet d a → ∀ v : Model 2,
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
            fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v +
              ∑ i ∈ s, localProjection d a p
                (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v)) := by
  classical
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro E _ _ H _ I X _ _ z F haxis hF ι s b R
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _
    refine ⟨F, fun _ _ => rfl, haxis, hF, ?_⟩
    intro p γ _ _ a _ v
    rw [Finset.sum_empty, add_zero]
  | @insert i s hi ih =>
    intro hzero hR hoff
    have hmem : ∀ j ∈ s, j ∈ insert i s := fun _ hj =>
      Finset.mem_insert_of_mem hj
    obtain ⟨U, hfixU, haxisU, hU, hsumU⟩ := ih
      (fun j hj => hzero j (hmem j hj))
      (fun j hj => hR j (hmem j hj))
      (fun j hj => hoff j (hmem j hj))
    have hself : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨V, hformula, hfixV, haxisV, _, hstep⟩ :=
      one_normal_chart_translation_adds_its_projected_derivative
        d I z U haxisU (fun p => (hU p).self_of_nhds) (b i) (R i)
        (hzero i hself) (fun p => (hR i hself p).self_of_nhds) (hoff i hself)
    have hV : ∀ p, ∀ᶠ y in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ V y := by
      intro p
      by_cases hp : p ∈ localBaseSet d (b i)
      · let C := fixedRankTwoImmersionChart d (b i)
        let B : Model 2 →L[ℝ] Model 4 :=
          C.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))
        have hx : U (z p) ∈ C.codChart.source := by
          rw [haxisU p]
          exact C.source_subset_preimage_source hp
        exact smooth_translation_near C.codChart B U V (R i) (z p)
          hformula (hU p) (hR i hself p) (hzero i hself p) hx
          (fun _ hy => contMDiffAt_of_mem_maximalAtlas C.codChart_mem_maximalAtlas hy)
          (fun _ hy => contMDiffAt_symm_of_mem_maximalAtlas C.codChart_mem_maximalAtlas hy)
      · have he : ∀ᶠ y in 𝓝 (z p), V y = U y := by
          filter_upwards [hoff i hself p hp] with y hy
          exact hfixV y hy
        filter_upwards [hU p, he.eventually_nhds] with y hUy hey
        exact hUy.congr_of_eventuallyEq hey
    refine ⟨V, ?_, haxisV, hV, ?_⟩
    · intro x hx
      calc
        V x = U x := hfixV x (hx i hself)
        _ = F x := hfixU x (fun j hj => hx j (hmem j hj))
    · intro p γ hγ0 hγ a ha v
      rw [hstep p γ hγ0 hγ a ha v, hsumU p γ hγ0 hγ a ha v,
        Finset.sum_insert hi, add_assoc]
      exact congrArg (fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v + ·)
        (add_comm _ _)

-- This computation uses no positivity. The original derivative can retain
-- any prescribed scalar share, including zero.
private theorem recover_weighted_derivative
    {ι : Type} (s : Finset ι) (D D' ξ : Model 2) (A : ι → Model 2)
    (t : ℝ) (w : ι → ℝ)
    (hsum : D' = D + ∑ i ∈ s, A i)
    (hD : D = t • ξ)
    (hA : ∀ i ∈ s, A i = w i • ξ)
    (hone : t + ∑ i ∈ s, w i = 1) :
    D' = ξ := by
  calc
    D' = D + ∑ i ∈ s, A i := hsum
    _ = t • ξ + ∑ i ∈ s, w i • ξ := by
      rw [hD, Finset.sum_congr rfl hA]
    _ = (t + ∑ i ∈ s, w i) • ξ := by rw [add_smul, Finset.sum_smul]
    _ = ξ := by rw [hone, one_smul]

-- A lift need not be canonical as an ambient vector. Its class in the
-- tangent quotient is forced by the section property in the input chart.
private theorem read_weighted_lift :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ (p a b : Completion.Surface d)
    (ha : p ∈ localBaseSet d a) (hb : p ∈ localBaseSet d b)
    (u : CompletedNormalFiber d p) (ρ : ℝ),
    localProjection d a p
      (localLift d b p (ρ • localFiberEquiv d b p hb u)) =
        ρ • localFiberEquiv d a p ha u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro p a b ha hb u ρ
  have hq : (completedTangentImage d p).mkQ
      (localLift d b p (localFiberEquiv d b p hb u)) = u := by
    apply (localFiberEquiv d b p hb).injective
    rw [localFiberEquiv_mkQ d b p hb, localProjection_lift d b p hb]
  rw [map_smul, map_smul, ← localFiberEquiv_mkQ d a p ha, hq]

-- Off the chart no coordinate for u is required. The zero germ on X
-- pulls back along the disk and forces the corresponding summand to vanish.
private theorem read_supported_displacement :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ {X : Type} [TopologicalSpace X] (x : X)
    (p a b : Completion.Surface d) (ha : p ∈ localBaseSet d a)
    (γ : Model 2 → X) (R : X → Model 2) (v : Model 2)
    (u : CompletedNormalFiber d p) (ρ : ℝ),
    Tendsto γ (𝓝 0) (𝓝 x) →
    (p ∉ localBaseSet d b → R =ᶠ[𝓝 x] 0) →
    (p ∉ localBaseSet d b → ρ = 0) →
    (∀ hb : p ∈ localBaseSet d b,
      fderiv ℝ (R ∘ γ) 0 v = ρ • localFiberEquiv d b p hb u) →
    localProjection d a p (localLift d b p (fderiv ℝ (R ∘ γ) 0 v)) =
      ρ • localFiberEquiv d a p ha u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro X _ x p a b ha γ R v u ρ ht hoff hρ hcoord
  by_cases hb : p ∈ localBaseSet d b
  · rw [hcoord hb]
    exact read_weighted_lift d p a b ha hb u ρ
  · have hgerm : R ∘ γ =ᶠ[𝓝 (0 : Model 2)] (fun _ => (0 : Model 2)) :=
      (hoff hb).comp_tendsto ht
    rw [hgerm.fderiv_eq, fderiv_const_apply, hρ hb]
    simp

/-- A single map works simultaneously for all points, disks and observation
charts. It is smooth on a neighborhood of every axis point. The additive formula gives weighted recovery, including when the
increments are specified in different charts of the same normal fiber.
For a disk parametrized in the observation chart the full derivative is
the identity once the initial share and all supported shares sum to one. -/
theorem finite_normal_chart_translations_recover_the_prescribed_derivative :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F x) →
    ∀ {ι : Type} (s : Finset ι) (b : ι → Completion.Surface d) (R : ι → X → Model 2),
    (∀ i ∈ s, ∀ p, R i (z p) = 0) →
    (∀ i ∈ s, ∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I 𝓘(ℝ, Model 2) ∞ (R i) x) →
    (∀ i ∈ s, ∀ p, p ∉ localBaseSet d (b i) → R i =ᶠ[𝓝 (z p)] 0) →
    ∃ F' : X → Completion.Ambient d,
      (∀ x, (∀ i ∈ s, R i x = 0) → F' x = F x) ∧
      (∀ p, F' (z p) = Completion.surfaceMap d p) ∧
      (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F' x) ∧
      ∀ (p : Completion.Surface d) (γ : Model 2 → X), γ 0 = z p →
        ContMDiffAt 𝓘(ℝ, Model 2) I ∞ γ 0 →
        ∀ (a : Completion.Surface d) (ha : p ∈ localBaseSet d a),
        (∀ v : Model 2,
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
            fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v +
              ∑ i ∈ s, localProjection d a p
                (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v))) ∧
        (∀ (v ξ : Model 2) (t : ℝ) (w : ι → ℝ),
          fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v = t • ξ →
          (∀ i ∈ s, localProjection d a p
            (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v)) = w i • ξ) →
          t + ∑ i ∈ s, w i = 1 →
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v = ξ) ∧
        (∀ (v : Model 2) (u : CompletedNormalFiber d p) (w : ι → ℝ),
          (∀ i ∈ s, p ∉ localBaseSet d (b i) → w i = 0) →
          (∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i),
            fderiv ℝ (R i ∘ γ) 0 v =
              w i • localFiberEquiv d (b i) p hi u) →
          (∀ i ∈ s, localProjection d a p
            (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v)) =
              w i • localFiberEquiv d a p ha u) ∧
          (∀ t : ℝ, fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v =
              t • localFiberEquiv d a p ha u →
            t + ∑ i ∈ s, w i = 1 →
            fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
              localFiberEquiv d a p ha u)) ∧
        ∀ (t : ℝ) (w : ι → ℝ),
          (∀ v, fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v = t • v) →
          (∀ i ∈ s, p ∉ localBaseSet d (b i) → w i = 0) →
          (∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i), ∀ v,
            fderiv ℝ (R i ∘ γ) 0 v = w i • localFiberEquiv d (b i) p hi
              ((localFiberEquiv d a p ha).symm v)) →
          t + ∑ i ∈ s, w i = 1 →
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 =
            ContinuousLinearMap.id ℝ (Model 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro E _ _ H _ I X _ _ z F haxis hF ι s b R hzero hR hoff
  obtain ⟨F', hfix, haxis', hF', hsum⟩ :=
    finite_translations d I z F haxis hF s b R hzero hR hoff
  refine ⟨F', hfix, haxis', hF', ?_⟩
  intro p γ hγ0 hγ a ha
  let D := fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0
  let D' := fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0
  let A := fun (v : Model 2) (i : ι) => localProjection d a p
    (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v))
  have hread : ∀ v, D' v = D v + ∑ i ∈ s, A v i :=
    hsum p γ hγ0 hγ a ha
  have hweighted : ∀ (v ξ : Model 2) (t : ℝ) (w : ι → ℝ),
      D v = t • ξ →
      (∀ i ∈ s, A v i = w i • ξ) →
      t + ∑ i ∈ s, w i = 1 →
      D' v = ξ := by
    intro v ξ t w
    exact recover_weighted_derivative s (D v) (D' v) ξ (A v) t w (hread v)
  have ht : Tendsto γ (𝓝 0) (𝓝 (z p)) := by
    rw [← hγ0]
    exact hγ.continuousAt
  let e := localFiberEquiv d a p ha
  have hquotient : ∀ (v : Model 2) (u : CompletedNormalFiber d p) (w : ι → ℝ),
      (∀ i ∈ s, p ∉ localBaseSet d (b i) → w i = 0) →
      (∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i),
        fderiv ℝ (R i ∘ γ) 0 v = w i • localFiberEquiv d (b i) p hi u) →
      (∀ i ∈ s, A v i = w i • e u) ∧
      (∀ t : ℝ, D v = t • e u → t + ∑ i ∈ s, w i = 1 → D' v = e u) := by
    intro v u w hw hcoord
    have hterms : ∀ i ∈ s, A v i = w i • e u := by
      intro i hi
      exact read_supported_displacement d (z p) p a (b i) ha γ (R i) v u (w i)
        ht (hoff i hi p) (hw i hi) (hcoord i hi)
    refine ⟨hterms, ?_⟩
    intro t hD hone
    exact hweighted v (e u) t w hD hterms hone
  refine ⟨hread, hweighted, hquotient, ?_⟩
  intro t w hD hw hcoord hone
  -- Test every direction against the inverse of the observation chart.
  -- The lifted class then has exactly that direction as its coordinate.
  apply ContinuousLinearMap.ext
  intro v
  have hcoords : ∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i),
      fderiv ℝ (R i ∘ γ) 0 v =
        w i • localFiberEquiv d (b i) p hi (e.symm v) :=
    fun i hi hb => hcoord i hi hb v
  have hstart : D v = t • e (e.symm v) := by
    rw [e.apply_symm_apply]
    exact hD v
  have hfinish : D' v = e (e.symm v) :=
    (hquotient v (e.symm v) w hw hcoords).2 t hstart hone
  exact hfinish.trans (e.apply_symm_apply v)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (z : Completion.Surface d → X) (F : X → Completion.Ambient d),
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F x) →
    ∀ {ι : Type} (s : Finset ι) (b : ι → Completion.Surface d) (R : ι → X → Model 2),
    (∀ i ∈ s, ∀ p, R i (z p) = 0) →
    (∀ i ∈ s, ∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I 𝓘(ℝ, Model 2) ∞ (R i) x) →
    (∀ i ∈ s, ∀ p, p ∉ localBaseSet d (b i) → R i =ᶠ[𝓝 (z p)] 0) →
    ∃ F' : X → Completion.Ambient d,
      (∀ x, (∀ i ∈ s, R i x = 0) → F' x = F x) ∧
      (∀ p, F' (z p) = Completion.surfaceMap d p) ∧
      (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt I (𝓡 4) ∞ F' x) ∧
      ∀ (p : Completion.Surface d) (γ : Model 2 → X), γ 0 = z p →
        ContMDiffAt 𝓘(ℝ, Model 2) I ∞ γ 0 →
        ∀ (a : Completion.Surface d) (ha : p ∈ localBaseSet d a),
        (∀ v : Model 2,
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
            fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v +
              ∑ i ∈ s, localProjection d a p
                (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v))) ∧
        (∀ (v ξ : Model 2) (t : ℝ) (w : ι → ℝ),
          fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v = t • ξ →
          (∀ i ∈ s, localProjection d a p
            (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v)) = w i • ξ) →
          t + ∑ i ∈ s, w i = 1 →
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v = ξ) ∧
        (∀ (v : Model 2) (u : CompletedNormalFiber d p) (w : ι → ℝ),
          (∀ i ∈ s, p ∉ localBaseSet d (b i) → w i = 0) →
          (∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i),
            fderiv ℝ (R i ∘ γ) 0 v =
              w i • localFiberEquiv d (b i) p hi u) →
          (∀ i ∈ s, localProjection d a p
            (localLift d (b i) p (fderiv ℝ (R i ∘ γ) 0 v)) =
              w i • localFiberEquiv d a p ha u) ∧
          (∀ t : ℝ, fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v =
              t • localFiberEquiv d a p ha u →
            t + ∑ i ∈ s, w i = 1 →
            fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
              localFiberEquiv d a p ha u)) ∧
        ∀ (t : ℝ) (w : ι → ℝ),
          (∀ v, fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v = t • v) →
          (∀ i ∈ s, p ∉ localBaseSet d (b i) → w i = 0) →
          (∀ i ∈ s, ∀ hi : p ∈ localBaseSet d (b i), ∀ v,
            fderiv ℝ (R i ∘ γ) 0 v = w i • localFiberEquiv d (b i) p hi
              ((localFiberEquiv d a p ha).symm v)) →
          t + ∑ i ∈ s, w i = 1 →
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 =
            ContinuousLinearMap.id ℝ (Model 2) := finite_normal_chart_translations_recover_the_prescribed_derivative

end KnotHolonomy.ProofExecution20261113.OriginalFiniteNormalChartTranslationsRecoverThePrescribedDerivative

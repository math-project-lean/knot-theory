import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNormalChartTranslationAddsItsProjectedDerivative

attribute [local instance] Classical.propDecidable

section Charts

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {X : Type} [TopologicalSpace X] [ChartedSpace H X]

-- At a centre in the source, the branch protecting the zero displacement
-- is locally invisible. Continuity of the displaced coordinates also keeps
-- them inside the inverse chart's actual domain.
private theorem translation_germ
    (c : OpenPartialHomeomorph P (Model 4))
    (B : Model 2 →L[ℝ] Model 4) (F F' : X → P) (R : X → Model 2) (x : X)
    (hformula : ∀ u, F' u = if R u = 0 then F u else c.symm (c (F u) + B (R u)))
    (hF : ContMDiffAt I (𝓡 4) ∞ F x)
    (hR : ContMDiffAt I 𝓘(ℝ, Model 2) ∞ R x)
    (hzero : R x = 0) (hx : F x ∈ c.source)
    (hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c (F x))
    (hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c.symm (c (F x))) :
    ContMDiffAt I (𝓡 4) ∞ F' x ∧
      c ∘ F' =ᶠ[𝓝 x] (fun u => c (F u) + B (R u)) := by
  let D := fun u => c (F u) + B (R u)
  have hB : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ B (R x) :=
    (B.contDiff (n := ∞)).contMDiff.contMDiffAt
  have hD : ContMDiffAt I (𝓡 4) ∞ D x :=
    (hc.comp x hF).add (hB.comp x hR)
  have hDx : D x = c (F x) := by
    dsimp only [D]
    rw [hzero, map_zero, add_zero]
  have hsource : ∀ᶠ u in 𝓝 x, F u ∈ c.source :=
    hF.continuousAt (c.open_source.mem_nhds hx)
  have htarget : ∀ᶠ u in 𝓝 x, D u ∈ c.target :=
    hD.continuousAt (c.open_target.mem_nhds (by rw [hDx]; exact c.map_source hx))
  have hloc : F' =ᶠ[𝓝 x] c.symm ∘ D := by
    filter_upwards [hsource] with u hu
    rw [hformula]
    by_cases hz : R u = 0
    · rw [ite_eq_left hz]
      change F u = c.symm (c (F u) + B (R u))
      rw [hz, map_zero, add_zero, c.left_inv hu]
    · exact ite_eq_right hz
  refine ⟨(hi.comp_of_eq hD hDx).congr_of_eventuallyEq hloc, ?_⟩
  filter_upwards [hloc, htarget] with u hu ht
  change c (F' u) = D u
  rw [hu]
  exact c.right_inv ht

-- Use the common image y for both velocities, even when their source
-- maps agree only at the centre of the disk.
private theorem read_velocity
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : Model 2 → P) (y : P) (g : P → V)
    (hφ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ φ 0)
    (h0 : φ 0 = y) (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ g y)
    (v : Model 2) :
    fderiv ℝ (g ∘ φ) 0 v =
      mvfderiv (𝓡 4) g y
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) φ 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v)) := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v
  calc
    _ = mvfderiv 𝓘(ℝ, Model 2) (g ∘ φ) 0 w := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = _ := mvfderiv_comp_apply_of_eq 0 (hg.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) h0 w

-- Differentiate the coordinate equality first. The inverse of the chart
-- tangent then turns its added term into a vector in a single tangent space.
private theorem translate_velocity
    (c : P → Model 4) (y : P) (T : TangentSpace (𝓡 4) y ≃L[ℝ] Model 4)
    (hT : T.toContinuousLinearMap = mvfderiv (𝓡 4) c y)
    (hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c y)
    (φ ψ : Model 2 → P) (r : Model 2 → Model 2)
    (B : Model 2 →L[ℝ] Model 4)
    (hφ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ φ 0)
    (hψ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ ψ 0)
    (hr : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ r 0)
    (hφ0 : φ 0 = y) (hψ0 : ψ 0 = y)
    (he : c ∘ ψ =ᶠ[𝓝 (0 : Model 2)] ((c ∘ φ) + (B ∘ r)))
    (g : P → Model 2) (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ g y)
    (v : Model 2) :
    fderiv ℝ (g ∘ ψ) 0 v =
      fderiv ℝ (g ∘ φ) 0 v + mvfderiv (𝓡 4) g y
        (T.symm (B (fderiv ℝ r 0 v))) := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v
  let u : TangentSpace (𝓡 4) y := mfderiv 𝓘(ℝ, Model 2) (𝓡 4) φ 0 w
  let u' : TangentSpace (𝓡 4) y := mfderiv 𝓘(ℝ, Model 2) (𝓡 4) ψ 0 w
  have hdφ : DifferentiableAt ℝ (c ∘ φ) 0 :=
    (hc.comp_of_eq hφ hφ0).contDiffAt.differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ r 0 := hr.contDiffAt.differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ B (r 0) := B.differentiableAt
  have hsum : fderiv ℝ (c ∘ ψ) 0 v =
      fderiv ℝ (c ∘ φ) 0 v + B (fderiv ℝ r 0 v) := by
    simp only [he.fderiv_eq, fderiv_add hdφ (hdB.comp 0 hdr), fderiv_comp 0 hdB hdr,
      ContinuousLinearMap.fderiv, add_apply, ContinuousLinearMap.comp_apply]
  have hv : u' = u + T.symm (B (fderiv ℝ r 0 v)) := by
    apply T.injective
    rw [map_add, T.apply_symm_apply]
    change T.toContinuousLinearMap u' = T.toContinuousLinearMap u + _
    rw [hT]
    rw [read_velocity ψ y c hψ hψ0 hc v, read_velocity φ y c hφ hφ0 hc v] at hsum
    exact hsum
  rw [read_velocity ψ y g hψ hψ0 hg v, read_velocity φ y g hφ hφ0 hg v]
  exact (congrArg (mvfderiv (𝓡 4) g y) hv).trans (map_add _ _ _)

end Charts

/-- Translate along a single normal chart, fixing every zero of the
displacement. Each test disk through an axis point sees the projected
lift of the displacement derivative in every available observation chart. -/
theorem one_normal_chart_translation_adds_its_projected_derivative :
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
    (∀ p, ContMDiffAt I (𝓡 4) ∞ F (z p)) →
    ∀ (b : Completion.Surface d) (R : X → Model 2),
    (∀ p, R (z p) = 0) →
    (∀ p, ContMDiffAt I 𝓘(ℝ, Model 2) ∞ R (z p)) →
    (∀ p, p ∉ localBaseSet d b → R =ᶠ[𝓝 (z p)] 0) →
    let c := (fixedRankTwoImmersionChart d b).codChart
    let L := (fixedRankTwoImmersionChart d b).equiv
    ∃ F' : X → Completion.Ambient d,
      (∀ x, F' x = if R x = 0 then F x else c.symm (c (F x) + L (0, R x))) ∧
      (∀ x, R x = 0 → F' x = F x) ∧
      (∀ p, F' (z p) = Completion.surfaceMap d p) ∧
      (∀ p, ContMDiffAt I (𝓡 4) ∞ F' (z p)) ∧
      ∀ (p : Completion.Surface d) (γ : Model 2 → X), γ 0 = z p →
        ContMDiffAt 𝓘(ℝ, Model 2) I ∞ γ 0 →
        ∀ a, p ∈ localBaseSet d a → ∀ v : Model 2,
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
            fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v +
              localProjection d a p (localLift d b p (fderiv ℝ (R ∘ γ) 0 v)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro E _ _ H _ I X _ _ z F haxis hF b R hzero hR hoff
  let C := fixedRankTwoImmersionChart d b
  let c := C.codChart
  let B : Model 2 →L[ℝ] Model 4 :=
    C.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))
  let F' : X → Completion.Ambient d := fun x =>
    if R x = 0 then F x else c.symm (c (F x) + B (R x))
  have hfix : ∀ x, R x = 0 → F' x = F x := fun _ h => ite_eq_left h
  have haxis' : ∀ p, F' (z p) = Completion.surfaceMap d p :=
    fun p => (hfix _ (hzero p)).trans (haxis p)
  have hloc : ∀ p, p ∈ localBaseSet d b →
      ContMDiffAt I (𝓡 4) ∞ F' (z p) ∧
        c ∘ F' =ᶠ[𝓝 (z p)] (fun u => c (F u) + B (R u)) := by
    intro p hp
    have hx : F (z p) ∈ c.source := by
      rw [haxis p]
      exact C.source_subset_preimage_source hp
    exact translation_germ c B F F' R (z p) (fun _ => rfl)
      (hF p) (hR p) (hzero p) hx
      (contMDiffAt_of_mem_maximalAtlas C.codChart_mem_maximalAtlas hx)
      (contMDiffAt_symm_of_mem_maximalAtlas C.codChart_mem_maximalAtlas (c.map_source hx))
  have hstay : ∀ p, p ∉ localBaseSet d b → F' =ᶠ[𝓝 (z p)] F := by
    intro p hp
    filter_upwards [hoff p hp] with x hx
    exact hfix x hx
  have hF' : ∀ p, ContMDiffAt I (𝓡 4) ∞ F' (z p) := by
    intro p
    by_cases hp : p ∈ localBaseSet d b
    · exact (hloc p hp).1
    · exact (hF p).congr_of_eventuallyEq (hstay p hp)
  refine ⟨F', fun _ => rfl, hfix, haxis', hF', ?_⟩
  intro p γ hγ0 hγ a ha v
  have ht : Tendsto γ (𝓝 0) (𝓝 (z p)) := by
    rw [← hγ0]
    exact hγ.continuousAt
  by_cases hp : p ∈ localBaseSet d b
  · have hx : Completion.surfaceMap d p ∈ c.source :=
      C.source_subset_preimage_source hp
    have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c (Completion.surfaceMap d p) :=
      contMDiffAt_of_mem_maximalAtlas C.codChart_mem_maximalAtlas hx
    have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞
        (localDefiningMap d a) (Completion.surfaceMap d p) :=
      (localDefiningMap_smoothOn d a).contMDiffAt
        ((fixedRankTwoImmersionChart d a).codChart.open_source.mem_nhds
          ((fixedRankTwoImmersionChart d a).source_subset_preimage_source ha))
    let T := ambientChartTangent d b p hp
    have hT : T.toContinuousLinearMap =
        mvfderiv (𝓡 4) c (Completion.surfaceMap d p) :=
      ambientChartTangent_map d b p hp
    have hφ0 : (F ∘ γ) 0 = Completion.surfaceMap d p :=
      (congrArg F hγ0).trans (haxis p)
    have hψ0 : (F' ∘ γ) 0 = Completion.surfaceMap d p :=
      (congrArg F' hγ0).trans (haxis' p)
    have hφ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ (F ∘ γ) 0 :=
      (hF p).comp_of_eq hγ hγ0
    have hψ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ (F' ∘ γ) 0 :=
      (hF' p).comp_of_eq hγ hγ0
    have hr : ContMDiffAt 𝓘(ℝ, Model 2) 𝓘(ℝ, Model 2) ∞ (R ∘ γ) 0 :=
      (hR p).comp_of_eq hγ hγ0
    have he : c ∘ (F' ∘ γ) =ᶠ[𝓝 (0 : Model 2)]
        ((c ∘ (F ∘ γ)) + (B ∘ (R ∘ γ))) :=
      (hloc p hp).2.comp_tendsto ht
    have hvel := translate_velocity c (Completion.surfaceMap d p) T hT hc
      (F ∘ γ) (F' ∘ γ) (R ∘ γ) B
      hφ hψ hr hφ0 hψ0 he (localDefiningMap d a) hg v
    have hlift : ∀ u, localLift d b p u = T.symm (B u) := by
      intro u
      simp only [localLift, dite_eq_left hp]
      rfl
    rw [hlift]
    exact hvel
  · have hchange : localDefiningMap d a ∘ F' ∘ γ =ᶠ[𝓝 (0 : Model 2)]
        localDefiningMap d a ∘ F ∘ γ :=
      ((hstay p hp).comp_tendsto ht).fun_comp (localDefiningMap d a)
    have hr : R ∘ γ =ᶠ[𝓝 (0 : Model 2)] (fun _ => (0 : Model 2)) :=
      (hoff p hp).comp_tendsto ht
    rw [hchange.fderiv_eq, hr.fderiv_eq, fderiv_const_apply]
    simp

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
    (∀ p, ContMDiffAt I (𝓡 4) ∞ F (z p)) →
    ∀ (b : Completion.Surface d) (R : X → Model 2),
    (∀ p, R (z p) = 0) →
    (∀ p, ContMDiffAt I 𝓘(ℝ, Model 2) ∞ R (z p)) →
    (∀ p, p ∉ localBaseSet d b → R =ᶠ[𝓝 (z p)] 0) →
    let c := (fixedRankTwoImmersionChart d b).codChart
    let L := (fixedRankTwoImmersionChart d b).equiv
    ∃ F' : X → Completion.Ambient d,
      (∀ x, F' x = if R x = 0 then F x else c.symm (c (F x) + L (0, R x))) ∧
      (∀ x, R x = 0 → F' x = F x) ∧
      (∀ p, F' (z p) = Completion.surfaceMap d p) ∧
      (∀ p, ContMDiffAt I (𝓡 4) ∞ F' (z p)) ∧
      ∀ (p : Completion.Surface d) (γ : Model 2 → X), γ 0 = z p →
        ContMDiffAt 𝓘(ℝ, Model 2) I ∞ γ 0 →
        ∀ a, p ∈ localBaseSet d a → ∀ v : Model 2,
          fderiv ℝ (localDefiningMap d a ∘ F' ∘ γ) 0 v =
            fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 v +
              localProjection d a p (localLift d b p (fderiv ℝ (R ∘ γ) 0 v)) := one_normal_chart_translation_adds_its_projected_derivative

end KnotHolonomy.ProofExecution20261113.OriginalOneNormalChartTranslationAddsItsProjectedDerivative

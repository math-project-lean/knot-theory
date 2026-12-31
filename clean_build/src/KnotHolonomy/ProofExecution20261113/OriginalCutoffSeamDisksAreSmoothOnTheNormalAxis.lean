import KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksHaveTheirProjectedVerticalDerivative
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open OriginalCutoffSeamDisksHaveTheirProjectedVerticalDerivative
open OriginalCompletedNormalBundleHasSmoothQuotientCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksAreSmoothOnTheNormalAxis

-- Only the inverse on the chosen open seam is used. It is smooth by the
-- immersion criterion, since composing back gives the identity locally.
set_option maxHeartbeats 800000 in
private theorem parameterInverse :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (p : Completion.Surface d), p ∈ seamDomain d →
    ∃ (e : Bool) (χ : Completion.Surface d → Circle × Completion.SeamTime d),
      ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ χ p ∧
      ∀ᶠ q in 𝓝 p, seamSurface d e (χ q) = q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro p hp
  obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hp⟩
  let φ := seamSurface d e
  have hopen : IsOpenEmbedding φ := by
    cases e
    · exact G.innerSurfaceSeam_openEmbedding
    · exact G.outerSurfaceSeam_openEmbedding
  have himm : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases e
    · exact G.innerSurfaceSeam_immersion
    · exact G.outerSurfaceSeam_immersion
  have hr : p ∈ Set.range φ := ⟨t, ht⟩
  have : Nonempty (Circle × Completion.SeamTime d) := ⟨t⟩
  let c := hopen.toOpenPartialHomeomorph φ
  have htarget : p ∈ c.target := by simpa [c] using hr
  have hright : (φ ∘ c.symm) =ᶠ[𝓝 p] id := by
    filter_upwards [hopen.isOpen_range.mem_nhds hr] with q hq
    exact hopen.toOpenPartialHomeomorph_right_inv φ hq
  refine ⟨e, c.symm, ?_, hright⟩
  exact (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (c.symm p))).2
    ⟨c.continuousAt_symm htarget, contMDiffAt_id.congr_of_eventuallyEq hright⟩

-- At a base point in the overlap the inverse chart frame recovers
-- precisely the vector in the given ordered seam frame.
set_option maxHeartbeats 400000 in
private theorem recoverVector :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool) (a : Completion.Surface d) (t : Circle × Completion.SeamTime d),
    let p := seamSurface d e t
    p ∈ localBaseSet d a →
    ∀ q : CompletedNormalFiber d p,
      seamNormalFrame d e t
        (chartSeamInverse d e a t (localQuotientCoordinate d a p q)) = q := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro e a t hp q
  change seamNormalFrame d e t
    ((chartSeamLift d e a t).inverse
      (localQuotientCoordinate d a (seamSurface d e t) q)) = q
  rw [chartSeamLift_actual d e a t hp, ContinuousLinearMap.inverse_equiv]
  simp only [localQuotientCoordinate, dite_eq_left hp]
  let N := seamNormalFrame d e t
  let L := localFiberEquiv d a (seamSurface d e t) hp
  change N (N.symm (L.symm (L q))) = q
  rw [L.symm_apply_apply, N.apply_symm_apply]

-- Eliminate the equality of base points before rewriting the fiber
-- input. This avoids introducing any auxiliary trivialization or cast
-- into the smooth expression.
set_option maxHeartbeats 400000 in
private theorem chartFormula :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (normalCutoff d (seamSurface d e t) • v)) →
    ∀ (e : Bool) (a p : Completion.Surface d) (t : Circle × Completion.SeamTime d),
    seamSurface d e t = p → p ∈ localBaseSet d a →
    ∀ q : CompletedNormalFiber d p,
      F ⟨p, q⟩ = seamDiskMap d e t
        (normalCutoff d p • chartSeamInverse d e a t (localQuotientCoordinate d a p q)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F hdisk e a p t ht hp q
  subst p
  let v := chartSeamInverse d e a t
    (localQuotientCoordinate d a (seamSurface d e t) q)
  have hv : seamNormalFrame d e t v = q := recoverVector d e a t hp q
  calc
    _ = F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ := by rw [hv]
    _ = _ := hdisk e t v

-- On the seam, the same formula covers all fiber vectors locally in
-- the base. In particular no radius bound is needed for smoothness.
set_option maxHeartbeats 800000 in
private theorem smoothAtSeam :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (normalCutoff d (seamSurface d e t) • v)) →
    ContMDiff J (𝓡 2) ∞ (TotalSpace.proj : NormalTotal d → Completion.Surface d) →
    ∀ (x : NormalTotal d) (a : Completion.Surface d),
      x.proj ∈ localBaseSet d a →
      ContMDiffAt J 𝓘(ℝ, Model 2) ∞
        (fun y : NormalTotal d => localQuotientCoordinate d a y.proj y.snd) x →
      x.proj ∈ seamDomain d → ContMDiffAt J (𝓡 4) ∞ F x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro F hdisk hproj x a ha hq hs
  let π₀ : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let q : NormalTotal d → Model 2 := fun y => localQuotientCoordinate d a y.proj y.snd
  have hπ : ContMDiffAt J (𝓡 2) ∞ π₀ x := hproj x
  obtain ⟨e, χ, hχ, hright⟩ := parameterInverse d x.proj hs
  let t : NormalTotal d → Circle × Completion.SeamTime d := χ ∘ π₀
  have ht : ContMDiffAt J Completion.surfaceEndModel ∞ t x := hχ.comp x hπ
  have htbase : t x ∈ (seamSurface d e) ⁻¹' localBaseSet d a := by
    change seamSurface d e (χ x.proj) ∈ localBaseSet d a
    rw [hright.self_of_nhds]
    exact ha
  have hopen : IsOpen ((seamSurface d e) ⁻¹' localBaseSet d a) :=
    (localBaseSet_isOpen d a).preimage (seamSurface_smooth d e).continuous
  have hframe : ContMDiffAt J 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (chartSeamInverse d e a ∘ t) x :=
    ((chartSeamInverse_smoothOn d e a).contMDiffAt (hopen.mem_nhds htbase)).comp x ht
  have hcut : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (normalCutoff d) x.proj :=
    (normalCutoff d).contMDiff.contMDiffAt
  have hτ : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (normalCutoff d ∘ π₀) x :=
    hcut.comp x hπ
  let r : NormalTotal d → Model 2 := fun y =>
    normalCutoff d y.proj • chartSeamInverse d e a (t y) (q y)
  have hv : ContMDiffAt J 𝓘(ℝ, Model 2) ∞
      (fun y => chartSeamInverse d e a (t y) (q y)) x := by
    have h := hframe.clm_apply hq
    exact h
  have hr : ContMDiffAt J 𝓘(ℝ, Model 2) ∞ r x := by
    have h := hτ.smul hv
    exact h
  let pair : NormalTotal d → (Circle × Completion.SeamTime d) × Model 2 :=
    fun y => (t y, r y)
  have hpair : ContMDiffAt J (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) ∞ pair x :=
    ht.prodMk hr
  have hD : ContMDiffAt J (𝓡 4) ∞ (Function.uncurry (seamDiskMap d e) ∘ pair) x :=
    (seamDiskMap_uncurry_smooth d e (pair x)).comp x hpair
  have hbase : ∀ᶠ y in 𝓝 x, y.proj ∈ localBaseSet d a :=
    hπ.continuousAt ((localBaseSet_isOpen d a).mem_nhds ha)
  have hparam : ∀ᶠ y in 𝓝 x, seamSurface d e (t y) = y.proj :=
    hπ.continuousAt.eventually hright
  apply hD.congr_of_eventuallyEq
  filter_upwards [hbase, hparam] with y hy hty
  exact chartFormula d F hdisk e a y.proj (t y) hty hy y.snd

-- Across the frontier the map is locally the surface map after
-- projection, using the open region on which the cutoff vanishes.
set_option maxHeartbeats 800000 in
private theorem smoothEverywhere :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ p, normalCutoff d p = 0 → ∀ q : CompletedNormalFiber d p,
      F ⟨p, q⟩ = Completion.surfaceMap d p) →
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (normalCutoff d (seamSurface d e t) • v)) →
    ContMDiff J (𝓡 4) ∞ F := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro F hzero hdisk
  have hbundle := the_completed_normal_bundle_has_smooth_quotient_charts d
  have hproj : ContMDiff J (𝓡 2) ∞
      (TotalSpace.proj : NormalTotal d → Completion.Surface d) := hbundle.2.2.1
  intro x
  by_cases hs : x.proj ∈ seamDomain d
  · let a := x.proj
    have ha : x.proj ∈ localBaseSet d a := localBaseSet_self d a
    have hc := hbundle.2.2.2.2.2.2 a
    have hq : ContMDiffAt J 𝓘(ℝ, Model 2) ∞
        (fun y : NormalTotal d => localQuotientCoordinate d a y.proj y.snd) x :=
      hc.2.2.2.2.2.2.2.2.1 x ha
    exact smoothAtSeam d F hdisk hproj x a ha hq hs
  · have hcut : ∀ᶠ p in 𝓝 x.proj, normalCutoff d p = 0 :=
      (eventually_nhdsSet_iff_forall.mp (normalCutoff_spec d).1) x.proj hs
    have hcut' : ∀ᶠ y in 𝓝 x, normalCutoff d y.proj = 0 :=
      (hproj x).continuousAt.eventually hcut
    have h : ContMDiffAt J (𝓡 4) ∞
        (Completion.surfaceMap d ∘ (TotalSpace.proj : NormalTotal d → Completion.Surface d)) x :=
      (G.surfaceEmbedding.contMDiff.comp hproj) x
    apply h.congr_of_eventuallyEq
    filter_upwards [hcut'] with y hy
    exact hzero y.proj hy y.snd

-- A single open neighborhood works on both ends, simultaneously for
-- all vectors of all fibers there, with no restriction on their norms.
set_option maxHeartbeats 400000 in
private theorem unchangedOnEnds :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (normalCutoff d (seamSurface d e t) • v)) →
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, normalCutoff d p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F hdisk
  have hnear : {p | normalCutoff d p = 1} ∈ 𝓝ˢ (closedEnds d) :=
    (normalCutoff_spec d).2.1
  obtain ⟨V, hV, hends, hone⟩ := mem_nhdsSet_iff_exists.mp hnear
  refine ⟨V ∩ seamDomain d, hV.inter (seamDomain_open d),
    Set.subset_inter hends (closedEnds_subset_seam d), Set.inter_subset_right,
    fun _ h => hone h.1, ?_⟩
  intro e t ht v
  have h : normalCutoff d (seamSurface d e t) = 1 := hone ht.1
  rw [hdisk, h, one_smul]

set_option maxHeartbeats 800000 in
/-- The cutoff disks give one globally smooth initial map. The same
map fixes the axis, has the prescribed scalar vertical derivative, and
retains the full ordered disks on an open neighborhood of both ends. -/
theorem cutoff_seam_disks_are_smooth_on_the_normal_axis :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∃ F₀ : NormalTotal d → Completion.Ambient d,
    (∀ p, p ∉ seamDomain d → ∀ q : CompletedNormalFiber d p,
      F₀ ⟨p, q⟩ = Completion.surfaceMap d p) ∧
    (∀ p, τ p = 0 → ∀ q : CompletedNormalFiber d p,
      F₀ ⟨p, q⟩ = Completion.surfaceMap d p) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F₀ ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (τ (seamSurface d e t) • v)) ∧
    (∀ p, F₀ (z p) = Completion.surfaceMap d p) ∧
    ContMDiff J (𝓡 4) ∞ F₀ ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F₀ x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun u => ⟨p, (localFiberEquiv d a p hp).symm u⟩
      ∀ v : Model 2, fderiv ℝ (localDefiningMap d a ∘ F₀ ∘ γ) 0 v = τ p • v) ∧
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F₀ ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  obtain ⟨F, hoff, hzero, hdisk, haxis, hderiv⟩ :=
    cutoff_seam_disks_have_their_projected_vertical_derivative d
  have hs := smoothEverywhere d F hzero hdisk
  exact ⟨F, hoff, hzero, hdisk, haxis, hs, fun _ => Eventually.of_forall (fun x => hs x),
    hderiv, unchangedOnEnds d F hdisk⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∃ F₀ : NormalTotal d → Completion.Ambient d,
    (∀ p, p ∉ seamDomain d → ∀ q : CompletedNormalFiber d p,
      F₀ ⟨p, q⟩ = Completion.surfaceMap d p) ∧
    (∀ p, τ p = 0 → ∀ q : CompletedNormalFiber d p,
      F₀ ⟨p, q⟩ = Completion.surfaceMap d p) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F₀ ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (τ (seamSurface d e t) • v)) ∧
    (∀ p, F₀ (z p) = Completion.surfaceMap d p) ∧
    ContMDiff J (𝓡 4) ∞ F₀ ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F₀ x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun u => ⟨p, (localFiberEquiv d a p hp).symm u⟩
      ∀ v : Model 2, fderiv ℝ (localDefiningMap d a ∘ F₀ ∘ γ) 0 v = τ p • v) ∧
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F₀ ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := cutoff_seam_disks_are_smooth_on_the_normal_axis

end KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksAreSmoothOnTheNormalAxis

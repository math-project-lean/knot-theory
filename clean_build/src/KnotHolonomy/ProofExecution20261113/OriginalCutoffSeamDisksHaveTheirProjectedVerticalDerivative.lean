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

namespace KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksHaveTheirProjectedVerticalDerivative

attribute [local instance] Classical.propDecidable

-- The two parameter spaces are open and disjoint in the surface. This
-- identifies the chosen parameter even for an arbitrary point in a fiber.
set_option maxHeartbeats 400000 in
private theorem uniqueParameter {K : Representative} (d : ImmersedDisk K) :
    Function.Injective (fun w : Bool × (Circle × Completion.SeamTime d) =>
      seamSurface d w.1 w.2) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  cases a <;> cases b
  · have hpq : p = q :=
      (CompletionGeometryAssembly.geometryData d).innerSurfaceSeam_openEmbedding.injective h
    cases hpq
    rfl
  · exact False.elim ((Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨q, rfl⟩ ⟨p, h⟩)
  · exact False.elim ((Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨p, rfl⟩ ⟨q, h.symm⟩)
  · have hpq : p = q :=
      (CompletionGeometryAssembly.geometryData d).outerSurfaceSeam_openEmbedding.injective h
    cases hpq
    rfl

-- Transport the input only in the true branch. The radius is evaluated
-- at the original base point, independently of the parameter choice.
set_option maxHeartbeats 400000 in
private def diskAt {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) (q : CompletedNormalFiber d p) : Completion.Ambient d :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  if h : p ∈ seamDomain d then
    let w := seamParameter d ⟨p, h⟩
    let he := seamParameter_spec d ⟨p, h⟩
    let q' := Eq.mp (congrArg (fun x => CompletedNormalFiber d x) he.symm) q
    seamDiskMap d w.1 w.2 (normalCutoff d p • (seamNormalFrame d w.1 w.2).symm q')
  else Completion.surfaceMap d p

set_option maxHeartbeats 800000 in
private theorem diskAt_parameter {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (t : Circle × Completion.SeamTime d)
    (q : CompletedNormalFiber d (seamSurface d e t)) :
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  diskAt d (seamSurface d e t) q =
    seamDiskMap d e t (normalCutoff d (seamSurface d e t) •
      (seamNormalFrame d e t).symm q) := by
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  have hs : seamSurface d e t ∈ seamDomain d := by
    cases e <;> simp [seamSurface, seamDomain]
  have hw : seamParameter d ⟨seamSurface d e t, hs⟩ = (e, t) :=
    uniqueParameter d (seamParameter_spec d ⟨seamSurface d e t, hs⟩)
  unfold diskAt
  simp only [dite_eq_left hs]
  have hparam : ∀ (w : Bool × (Circle × Completion.SeamTime d))
      (he : seamSurface d w.1 w.2 = seamSurface d e t), w = (e, t) →
      seamDiskMap d w.1 w.2 (normalCutoff d (seamSurface d e t) •
        (seamNormalFrame d w.1 w.2).symm
          (Eq.mp (congrArg (fun x => CompletedNormalFiber d x) he.symm) q)) =
      seamDiskMap d e t (normalCutoff d (seamSurface d e t) •
        (seamNormalFrame d e t).symm q) := by
    intro w he hw'
    subst w
    rfl
  exact hparam _ (seamParameter_spec d ⟨seamSurface d e t, hs⟩) hw

set_option maxHeartbeats 400000 in
private theorem diskAt_outside {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) (hp : p ∉ seamDomain d) (q : CompletedNormalFiber d p) :
    diskAt d p q = Completion.surfaceMap d p := by
  unfold diskAt
  simp only [dite_eq_right hp]

set_option maxHeartbeats 400000 in
private theorem diskAt_zero_cutoff {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  normalCutoff d p = 0 → ∀ q : CompletedNormalFiber d p,
    diskAt d p q = Completion.surfaceMap d p := by
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro h q
  by_cases hp : p ∈ seamDomain d
  · obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hp⟩
    change seamSurface d e t = p at ht
    subst p
    rw [diskAt_parameter, h, zero_smul, seamDiskMap_zero]
  · exact diskAt_outside d p hp q

set_option maxHeartbeats 400000 in
private theorem diskAt_axis {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
    diskAt d p 0 = Completion.surfaceMap d p := by
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  by_cases hp : p ∈ seamDomain d
  · obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hp⟩
    change seamSurface d e t = p at ht
    subst p
    rw [diskAt_parameter, map_zero, smul_zero, seamDiskMap_zero]
  · exact diskAt_outside d p hp 0

-- The tangent to a model space is canonically that space itself.
-- Keep the target point explicit so the composition law applies to
-- local defining maps at the prescribed surface point.
set_option maxHeartbeats 400000 in
private theorem readDisk
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (φ : Model 2 → P) (y : P) (g : P → Model 2)
    (hφ : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ φ 0)
    (h0 : φ 0 = y)
    (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ g y)
    (v : Model 2) :
    fderiv ℝ (g ∘ φ) 0 v =
      mvfderiv (𝓡 4) g y
        ((Eq.mp (congrArg (fun x : P => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x) h0)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) φ 0)) v) := by
  subst y
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm v
  calc
    _ = mvfderiv 𝓘(ℝ, Model 2) (g ∘ φ) 0 w := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = _ := mvfderiv_comp_apply 0 (hg.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) w

-- Precompose the disk by the inverse chart frame and the prescribed
-- scalar. Both are linear at the fixed base point.
set_option maxHeartbeats 400000 in
private theorem rescaleDisk (f : Model 2 → Model 2)
    (L : Model 2 ≃L[ℝ] Model 2) (r : ℝ)
    (hd : DifferentiableAt ℝ f 0)
    (hf : ∀ w, fderiv ℝ f 0 w = L w)
    (v : Model 2) :
    fderiv ℝ (fun u => f (r • L.symm u)) 0 v = r • v := by
  let A : Model 2 →L[ℝ] Model 2 := r • L.symm.toContinuousLinearMap
  have hA : DifferentiableAt ℝ A 0 := A.differentiableAt
  have hcomp : DifferentiableAt ℝ f (A 0) := by
    rw [map_zero]
    exact hd
  change fderiv ℝ (f ∘ A) 0 v = _
  rw [fderiv_comp 0 hcomp hA, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, map_zero, hf]
  change L (r • L.symm v) = r • v
  rw [map_smul, L.apply_symm_apply]

-- The derivative of the unscaled disk is exactly the change from the
-- seam frame to the actual quotient chart selected by a.
set_option maxHeartbeats 800000 in
private theorem diskDerivative :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool) (t : Circle × Completion.SeamTime d) (a : Completion.Surface d)
    (hp : seamSurface d e t ∈ localBaseSet d a),
    let f := localDefiningMap d a ∘ seamDiskMap d e t
    DifferentiableAt ℝ f 0 ∧
      ∀ w, fderiv ℝ f 0 w = chartSeamFrame d e t a hp w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro e t a hp
  let p := seamSurface d e t
  let y := Completion.surfaceMap d p
  have hi : ContMDiff 𝓘(ℝ, Model 2) (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) ∞
      (fun u : Model 2 => (t, u)) :=
    (contMDiff_const (c := t)).prodMk contMDiff_id
  have hdisk : ContMDiff 𝓘(ℝ, Model 2) (𝓡 4) ∞ (seamDiskMap d e t) := by
    have h := (seamDiskMap_uncurry_smooth d e).comp hi
    exact h
  have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ (localDefiningMap d a) y :=
    (localDefiningMap_smoothOn d a).contMDiffAt
      ((fixedRankTwoImmersionChart d a).codChart.open_source.mem_nhds
        ((fixedRankTwoImmersionChart d a).source_subset_preimage_source hp))
  have hz : seamDiskMap d e t 0 = y := seamDiskMap_zero d e t
  refine ⟨(hg.comp_of_eq hdisk.contMDiffAt hz).contDiffAt.differentiableAt (by simp), ?_⟩
  intro w
  calc
    _ = chartSeamLift d e a t w := by
      have h := readDisk (seamDiskMap d e t) y (localDefiningMap d a)
        hdisk.contMDiffAt hz hg w
      change _ = localProjection d a p (seamNormalAmbient d e t w)
      exact h
    _ = _ := by
      exact congrArg (fun A : Model 2 →L[ℝ] Model 2 => A w)
        (chartSeamLift_actual d e a t hp)

-- Equality of functions on the whole model fiber. The same chart is
-- used to encode the input vector and to read the output displacement.
set_option maxHeartbeats 400000 in
private theorem diskAt_chart :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool) (t : Circle × Completion.SeamTime d) (a : Completion.Surface d)
    (hp : seamSurface d e t ∈ localBaseSet d a),
    let p := seamSurface d e t
    let L := localFiberEquiv d a p hp
    let T := chartSeamFrame d e t a hp
    (fun u => diskAt d p (L.symm u)) =
      (fun u => seamDiskMap d e t (normalCutoff d p • T.symm u)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro e t a hp
  funext u
  exact diskAt_parameter d e t ((localFiberEquiv d a (seamSurface d e t) hp).symm u)

set_option maxHeartbeats 800000 in
private theorem projectedDerivative :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let L := localFiberEquiv d a p hp
    ∀ v : Model 2,
      fderiv ℝ (localDefiningMap d a ∘ (fun u => diskAt d p (L.symm u))) 0 v =
        normalCutoff d p • v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro p a hp v
  by_cases hs : p ∈ seamDomain d
  · obtain ⟨⟨e, t⟩, ht⟩ := seamParameter_exists d ⟨p, hs⟩
    change seamSurface d e t = p at ht
    subst p
    obtain ⟨hd, hf⟩ := diskDerivative d e t a hp
    rw [diskAt_chart d e t a hp]
    exact rescaleDisk (localDefiningMap d a ∘ seamDiskMap d e t)
      (chartSeamFrame d e t a hp) (normalCutoff d (seamSurface d e t)) hd hf v
  · have hzero : normalCutoff d p = 0 :=
      (normalCutoff_spec d).1.self_of_nhdsSet p hs
    have hconst :
        (localDefiningMap d a ∘
          (fun u => diskAt d p ((localFiberEquiv d a p hp).symm u))) =
        (fun _ : Model 2 => localDefiningMap d a (Completion.surfaceMap d p)) := by
      funext u
      exact congrArg (localDefiningMap d a)
        (diskAt_outside d p hs ((localFiberEquiv d a p hp).symm u))
    rw [hconst, hzero, zero_smul]
    simp

/-- One map on the whole completed normal bundle, with the specified
disk at each seam point and scalar vertical derivative in every
immersion chart containing the base point. -/
theorem cutoff_seam_disks_have_their_projected_vertical_derivative :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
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
    ∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun u => ⟨p, (localFiberEquiv d a p hp).symm u⟩
      ∀ v : Model 2, fderiv ℝ (localDefiningMap d a ∘ F₀ ∘ γ) 0 v = τ p • v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  let F₀ : NormalTotal d → Completion.Ambient d := fun x => diskAt d x.proj x.snd
  refine ⟨F₀, diskAt_outside d, diskAt_zero_cutoff d, ?_, diskAt_axis d, ?_⟩
  · intro e t v
    change diskAt d (seamSurface d e t) (seamNormalFrame d e t v) = _
    rw [diskAt_parameter, ContinuousLinearEquiv.symm_apply_apply]
  · intro p a hp
    exact projectedDerivative d p a hp

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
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
    ∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun u => ⟨p, (localFiberEquiv d a p hp).symm u⟩
      ∀ v : Model 2, fderiv ℝ (localDefiningMap d a ∘ F₀ ∘ γ) 0 v = τ p • v := cutoff_seam_disks_have_their_projected_vertical_derivative

end KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksHaveTheirProjectedVerticalDerivative

import KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalConnectionHasTheAngularTransition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection
open OriginalOrientedNormalConnectionHasTheAngularTransition

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts

-- Smoothness of the bundled connection is stated for global sections.
-- Extend the germ of the first vector by multiplying it by a scalar
-- bump supported inside the open frame domain.
set_option maxHeartbeats 650000 in
private theorem extendFirstVector :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∀ (a p : Completion.Surface d), p ∈ localBaseSet d a →
    ∃ σ : ∀ z, Q z,
      ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2)) ∞
        (fun z => TotalSpace.mk' (Model 2) z (σ z)) ∧
      ∀ᶠ z in 𝓝 p, orientedNormalFrame d a 0 z = σ z := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a p hp
  let := CompletionRelativeNormalConnection.normalSmoothBundle d
  have ho := localBaseSet_isOpen d a
  obtain ⟨ρ, _, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓡 2) p).mem_iff.mp (ho.mem_nhds hp)
  have hf := (orientedNormalFrame_spec d a).1 0
  refine ⟨fun z => ρ z • orientedNormalFrame d a 0 z, ?_, ?_⟩
  · exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport ho hρ hf
  · filter_upwards [ρ.eventuallyEq_one] with z hz
    change ρ z = 1 at hz
    rw [hz, one_smul]

-- Equality of covariant derivatives holds on a neighborhood, not just
-- at its center. This transports smoothness of the entire Hom section.
set_option maxHeartbeats 650000 in
private theorem firstDerivativeSmooth :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  ∀ a : Completion.Surface d,
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 2)) ∞
      (fun z => TotalSpace.mk' (Model 2 →L[ℝ] Model 2)
        (E := fun x : Completion.Surface d => TangentSpace (𝓡 2) x →L[ℝ] Q x)
        z (D (F a 0) z)) (U a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  dsimp only
  intro a p hp
  let := CompletionRelativeNormalConnection.normalSmoothBundle d
  obtain ⟨σ, hσ, he⟩ := extendFirstVector d a p hp
  have hd := (metricNormalConnection_smooth d).contMDiff.contMDiff
    (σ := σ) (by simpa using hσ.contMDiffOn (s := Set.univ))
  have hdσ := hd.contMDiffAt (x := p) Filter.univ_mem
  apply ContMDiffAt.contMDiffWithinAt
  apply hdσ.congr_of_eventuallyEq
  have ho := localBaseSet_isOpen d a
  filter_upwards [ho.mem_nhds hp, he.eventually_nhds] with z hz hez
  have hf := ((orientedNormalFrame_spec d a).1 0).contMDiffAt (ho.mem_nhds hz)
  have hcov : D (F a 0) z = D σ z :=
    D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (σ := F a 0) (σ' := σ) (hf.mdifferentiableAt (by simp))
      ((hσ z).mdifferentiableAt (by simp)) Filter.univ_mem hez
  exact congrArg (fun w : TangentSpace (𝓡 2) z →L[ℝ] Q z =>
    TotalSpace.mk' (Model 2 →L[ℝ] Model 2)
      (E := fun x : Completion.Surface d => TangentSpace (𝓡 2) x →L[ℝ] Q x)
      z w) hcov

-- A fixed model vector supplies a smooth tangent field. Its image by
-- the tangent map of χ is a vector over χ, with the ordinary derivative
-- on the open source.
set_option maxHeartbeats 650000 in
private theorem chartDirection :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (w : Model 2),
    let χ := surfaceChart d a
    ContMDiffOn 𝓘(ℝ, Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2)) ∞
      (fun y => (⟨χ y, mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)⟩ :
          TangentBundle (𝓡 2) (Completion.Surface d))) χ.source := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a w
  let χ := surfaceChart d a
  let V : ∀ y : Model 2, TangentSpace 𝓘(ℝ, Model 2) y :=
    fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
  let s := fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, Model 2) (Model 2))
  have hV : ContMDiffOn 𝓘(ℝ, Model 2) (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2))
      ∞ s χ.source := by
    apply (contMDiffOn_vectorSpace_iff_contDiffOn (V := V)).mpr
    exact contDiffOn_const (c := w)
  have hχ := (surfaceChart_spec d a).2.2.1
  have ht := hχ.contMDiffOn_tangentMapWithin
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) χ.open_source.uniqueMDiffOn
  have h := ht.comp hV (fun _ hy => hy)
  apply h.congr
  intro y hy
  change (⟨χ y, mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y (V y)⟩ :
      TangentBundle (𝓡 2) (Completion.Surface d)) =
    ⟨χ y, mfderivWithin 𝓘(ℝ, Model 2) (𝓡 2) χ χ.source y (V y)⟩
  rw [mfderivWithin_of_mem_nhds (χ.open_source.mem_nhds hy)]

-- Apply the connection's Hom section to the moving tangent vector.
-- Both of these bundle maps have base point χ y.
set_option maxHeartbeats 650000 in
private theorem firstDerivativeAlongChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  ∀ (a : Completion.Surface d) (w : Model 2),
    let χ := surfaceChart d a
    let X := fun y => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
    ContMDiffOn 𝓘(ℝ, Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2)) ∞
      (fun y => TotalSpace.mk' (Model 2) (E := Q) (χ y)
        (D (F a 0) (χ y) (X y))) χ.source := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  dsimp only
  intro a w
  let := CompletionRelativeNormalConnection.normalSmoothBundle d
  let χ := surfaceChart d a
  let X := fun y => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
  have hχ := (surfaceChart_spec d a).2.2.1
  have hmaps : MapsTo χ χ.source (localBaseSet d a) := by
    rw [← (surfaceChart_spec d a).1]
    exact χ.mapsTo
  apply ContMDiffOn.clm_bundle_apply (F₁ := Model 2) (F₂ := Model 2)
    (E₁ := TangentSpace (𝓡 2) (M := Completion.Surface d)) (E₂ := Q)
    (b := fun y => χ y)
    (ϕ := fun y => D (F a 0) (χ y))
    (v := X)
  · exact (firstDerivativeSmooth d a).comp hχ hmaps
  · exact chartDirection d a w

-- Evaluate the original bilinear metric along the same chart. Its
-- target is the trivial real bundle, so the last projection is scalar.
set_option maxHeartbeats 650000 in
private theorem coefficientAtVector :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  ∀ (a : Completion.Surface d) (w : Model 2),
    let χ := surfaceChart d a
    let X := fun y => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
    ContDiffOn ℝ ∞ (fun y => relativeInnerCLM d (χ y) (F a 1 (χ y))
      (D (F a 0) (χ y) (X y))) χ.source := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  dsimp only
  intro a w
  let := CompletionRelativeNormalConnection.normalSmoothBundle d
  let χ := surfaceChart d a
  let X := fun y => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)
  have hχ := (surfaceChart_spec d a).2.2.1
  have hmaps : MapsTo χ χ.source (localBaseSet d a) := by
    rw [← (surfaceChart_spec d a).1]
    exact χ.mapsTo
  have hmetric := (relativeInnerCLM_smooth d).comp_contMDiffOn hχ
  have hf := ((orientedNormalFrame_spec d a).1 1).comp hχ hmaps
  have hv := firstDerivativeAlongChart d a w
  have hpair : ContMDiffOn 𝓘(ℝ, Model 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ)
        (χ y) (relativeInnerCLM d (χ y) (F a 1 (χ y))
          (D (F a 0) (χ y) (X y)))) χ.source := by
    apply ContMDiffOn.clm_bundle_apply₂ (𝕜 := ℝ)
      (F₁ := Model 2) (F₂ := Model 2) (F₃ := ℝ)
      (E₁ := Q) (E₂ := Q) (E₃ := Bundle.Trivial (Completion.Surface d) ℝ)
      (b := fun y : Model 2 => χ y)
      (ψ := fun y => relativeInnerCLM d (χ y))
      (v := fun y => F a 1 (χ y))
      (w := fun y => D (F a 0) (χ y) (X y))
    · exact hmetric
    · exact hf
    · exact hv
  apply contMDiffOn_iff_contDiffOn.mp
  intro y hy
  have h := hpair y hy
  rw [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

-- The domain is finite dimensional. Evaluation at every fixed vector
-- therefore tests smoothness of the linear map itself.
set_option maxHeartbeats 650000 in
private theorem coefficientSmooth :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let _U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    ContDiffOn ℝ ∞ (fun y =>
      (α a (χ y)).comp ((mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      χ.source := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a
  apply contDiffOn_clm_apply.mpr
  exact coefficientAtVector d a

set_option maxHeartbeats 650000 in
theorem normal_angular_coefficients_are_smooth_in_surface_charts :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    ContDiffOn ℝ ∞ (fun y =>
      (α a (χ y)).comp ((mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      χ.source) ∧
  (∀ (a p : Completion.Surface d), p ∈ U a →
      ∀ X : TangentSpace (𝓡 2) p,
        D (F a 0) p X = α a p X • F a 1 p ∧
        D (F a 1) p X = -(α a p X) • F a 0 p) ∧
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := fun z => frameTransition d a b z 0 0
    let v := fun z => frameTransition d a b z 1 0
    ∀ X : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) u p X = (α a p X - α b p X) * v p ∧
      mvfderiv (𝓡 2) v p X = (α b p X - α a p X) * u p ∧
      α b p X = α a p X + u p * mvfderiv (𝓡 2) v p X - v p * mvfderiv (𝓡 2) u p X := by
  intro K d
  exact ⟨coefficientSmooth d, oriented_normal_connection_has_the_angular_transition d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    ContDiffOn ℝ ∞ (fun y =>
      (α a (χ y)).comp ((mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
      χ.source) ∧
  (∀ (a p : Completion.Surface d), p ∈ U a →
      ∀ X : TangentSpace (𝓡 2) p,
        D (F a 0) p X = α a p X • F a 1 p ∧
        D (F a 1) p X = -(α a p X) • F a 0 p) ∧
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := fun z => frameTransition d a b z 0 0
    let v := fun z => frameTransition d a b z 1 0
    ∀ X : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) u p X = (α a p X - α b p X) * v p ∧
      mvfderiv (𝓡 2) v p X = (α b p X - α a p X) * u p ∧
      α b p X = α a p X + u p * mvfderiv (𝓡 2) v p X - v p * mvfderiv (𝓡 2) u p X := normal_angular_coefficients_are_smooth_in_surface_charts

end KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts

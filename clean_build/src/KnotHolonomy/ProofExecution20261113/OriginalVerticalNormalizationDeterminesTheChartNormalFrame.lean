import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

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
open CompletionNormalQuotientLocalFactory
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionRelativeNormalMetric CompletionOrientedNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalVerticalNormalizationDeterminesTheChartNormalFrame

set_option maxHeartbeats 900000 in
private theorem normalVector_basis :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a p : Completion.Surface d) (i : Fin 2),
    normalVector d a p (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      orientedNormalFrame d a i p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro a p i
  fin_cases i <;>
    simp [normalVector, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

-- The vertical hypothesis is a statement about fderiv.  Its value rules
-- out the zero map returned by fderiv at a nondifferentiable point.
set_option maxHeartbeats 400000 in
private theorem identityDerivative (f : Model 2 → Model 2)
    (h : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (Model 2)) :
    HasFDerivAt f (ContinuousLinearMap.id ℝ (Model 2)) 0 := by
  have hd : DifferentiableAt ℝ f 0 := by
    by_contra hn
    have hz := h.symm.trans (fderiv_zero_of_not_differentiableAt hn)
    obtain ⟨u, hu⟩ := exists_ne (0 : Model 2)
    exact hu (congrArg (fun L : Model 2 →L[ℝ] Model 2 => L u) hz)
  rw [← h]
  exact hd.hasFDerivAt

-- Pass from the local quotient coordinates used to normalize F to
-- arbitrary input vectors written in the oriented normal frame.
set_option maxHeartbeats 900000 in
private theorem verticalInFrame :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
    let δ : Model 2 → NormalTotal d := fun v => ⟨p, normalVector d a p v⟩
    fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 = ContinuousLinearMap.id ℝ (Model 2) →
    ∀ v : Model 2, fderiv ℝ (localDefiningMap d a ∘ F ∘ δ) 0 v =
      localFiberEquiv d a p hp (normalVector d a p v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F a p hp h v
  let E := localFiberEquiv d a p hp
  let γ : Model 2 → NormalTotal d := fun u => ⟨p, E.symm u⟩
  let δ : Model 2 → NormalTotal d := fun u => ⟨p, normalVector d a p u⟩
  let L := E.toContinuousLinearMap.comp (normalVector d a p)
  let f := localDefiningMap d a ∘ F ∘ γ
  have he : localDefiningMap d a ∘ F ∘ δ = f ∘ L := by
    funext u
    change localDefiningMap d a (F ⟨p, normalVector d a p u⟩) =
      localDefiningMap d a (F ⟨p, E.symm (E (normalVector d a p u))⟩)
    rw [E.symm_apply_apply]
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ (Model 2)) (L 0) := by
    rw [map_zero]
    exact identityDerivative f h
  have hc := hd.comp (0 : Model 2) L.hasFDerivAt
  change fderiv ℝ (localDefiningMap d a ∘ F ∘ δ) 0 v = E (normalVector d a p v)
  rw [he]
  exact congrArg (fun A : Model 2 →L[ℝ] Model 2 => A v) hc.fderiv

-- The ordered inclusion sends the two standard vectors to the last
-- two vectors in the four-dimensional model, in the same order.
set_option maxHeartbeats 400000 in
private theorem orderedInclusion (i : Fin 2) :
    ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩ := by
  fin_cases i <;>
    simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]

-- Differentiate the translated normal plane before applying the chart.
set_option maxHeartbeats 500000 in
private theorem translatedDerivative (f : Model 4 → Model 2) (w : Model 4)
    (hd : DifferentiableAt ℝ f w) (v : Model 2) :
    fderiv ℝ (f ∘ fun u : Model 2 => w + ASDGeometry.normalInclusion u) 0 v =
      fderiv ℝ f w (ASDGeometry.normalInclusion v) := by
  let τ : Model 2 → Model 4 := fun u => w + ASDGeometry.normalInclusion u
  have ht : HasFDerivAt τ ASDGeometry.normalInclusion 0 :=
    (hasFDerivAt_const_add_iff w).mpr ASDGeometry.normalInclusion.hasFDerivAt
  have h0 : τ 0 = w := by simp [τ]
  have hf : HasFDerivAt f (fderiv ℝ f w) (τ 0) := by
    rw [h0]
    exact hd.hasFDerivAt
  exact congrArg (fun A : Model 2 →L[ℝ] Model 2 => A v) (hf.comp 0 ht).fderiv

-- Compare an ordinary derivative of model coordinates with the manifold
-- derivative at the actual image point.  In particular the projection
-- on the right acts at y, even when y is given by a separate expression.
set_option maxHeartbeats 700000 in
private theorem chartDerivative
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (φ : Model 4 → P) (w : Model 4) (y : P) (g : P → Model 2)
    (hφ : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ w)
    (hy : φ w = y)
    (hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ g y)
    (v : Model 2) :
    fderiv ℝ ((g ∘ φ) ∘ fun u : Model 2 => w + ASDGeometry.normalInclusion u) 0 v =
      mvfderiv (𝓡 4) g y
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ w (ASDGeometry.normalInclusion v)) := by
  have hd := (hg.comp_of_eq hφ hy).contDiffAt.differentiableAt (by simp)
  rw [translatedDerivative (g ∘ φ) w hd v]
  let z := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm (ASDGeometry.normalInclusion v)
  calc
    _ = mvfderiv 𝓘(ℝ, Model 4) (g ∘ φ) w z := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = _ := mvfderiv_comp_apply_of_eq w (hg.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) hy z

-- The value at the centre follows from the germ and the zero section.
-- This gives the base point needed by the manifold chain rule without
-- imposing a second chart inverse hypothesis.
set_option maxHeartbeats 600000 in
private theorem centreFromZeroSection :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a p : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G) (w : Model 4),
    F ⟨p, 0⟩ = Completion.surfaceMap d p →
    (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
      F ⟨p, normalVector d a p v⟩) →
    C.chart w = Completion.surfaceMap d p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F a p C w hzero hline
  have hc : C.chart (w + ASDGeometry.normalInclusion 0) =
      F ⟨p, normalVector d a p 0⟩ := hline.self_of_nhds
  rw [map_zero, add_zero, map_zero] at hc
  exact hc.trans hzero

-- On the translated plane the actual chart has the same germ as F.
-- Applying the defining map converts its ambient derivative into a map
-- of model planes.  This identifies the quotient for every normal input.
set_option maxHeartbeats 900000 in
private theorem normalDerivativeQuotient :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let w := C.chart.symm (Completion.surfaceMap d p)
    let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
    w ∈ C.chart.source →
    F ⟨p, 0⟩ = Completion.surfaceMap d p →
    fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 = ContinuousLinearMap.id ℝ (Model 2) →
    (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
      F ⟨p, normalVector d a p v⟩) →
    ∀ v : Model 2, (completedTangentImage d p).mkQ
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w (ASDGeometry.normalInclusion v)) =
        normalVector d a p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F a C p hp hw hzero hvertical hline v
  let w := C.chart.symm (Completion.surfaceMap d p)
  let τ : Model 2 → Model 4 := fun u => w + ASDGeometry.normalInclusion u
  let δ : Model 2 → NormalTotal d := fun u => ⟨p, normalVector d a p u⟩
  let g := localDefiningMap d a
  have hcenter := centreFromZeroSection d F a p C w hzero hline
  have hchart : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ C.chart w :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hw)
  have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ g (Completion.surfaceMap d p) :=
    (localDefiningMap_smoothOn d a).contMDiffAt
      ((fixedRankTwoImmersionChart d a).codChart.open_source.mem_nhds
        ((fixedRankTwoImmersionChart d a).source_subset_preimage_source hp))
  have he : (g ∘ C.chart) ∘ τ =ᶠ[𝓝 0] g ∘ F ∘ δ := by
    filter_upwards [hline] with u hu
    exact congrArg g hu
  let n : TangentSpace (𝓡 4) (Completion.surfaceMap d p) :=
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w (ASDGeometry.normalInclusion v)
  apply (localFiberEquiv d a p hp).injective
  calc
    _ = localProjection d a p n := localFiberEquiv_mkQ d a p hp n
    _ = fderiv ℝ ((g ∘ C.chart) ∘ τ) 0 v :=
      (chartDerivative C.chart w (Completion.surfaceMap d p) g hchart hcenter hg v).symm
    _ = fderiv ℝ (g ∘ F ∘ δ) 0 v := by rw [he.fderiv_eq]
    _ = _ := verticalInFrame d F a p hp hvertical v

-- Evaluate the quotient identity on the two ordered model vectors.
set_option maxHeartbeats 900000 in
private theorem orderedFrameQuotient :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let w := C.chart.symm (Completion.surfaceMap d p)
    let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
    w ∈ C.chart.source →
    F ⟨p, 0⟩ = Completion.surfaceMap d p →
    fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 = ContinuousLinearMap.id ℝ (Model 2) →
    (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
      F ⟨p, normalVector d a p v⟩) →
    ∀ i : Fin 2, (completedTangentImage d p).mkQ
      (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F a C p hp hw hzero hvertical hline i
  have h := normalDerivativeQuotient d F a C p hp hw hzero hvertical hline
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [orderedInclusion i, normalVector_basis d a p i] at h
  exact h

-- The oriented frame lemma applies to any representatives of these
-- classes.  The representatives here are the actual chart derivatives.
set_option maxHeartbeats 900000 in
theorem vertical_normalization_determines_the_chart_normal_frame :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let w := C.chart.symm (Completion.surfaceMap d p)
    let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
    w ∈ C.chart.source →
    F ⟨p, 0⟩ = Completion.surfaceMap d p →
    fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 = ContinuousLinearMap.id ℝ (Model 2) →
    (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
      F ⟨p, normalVector d a p v⟩) →
    (∀ i : Fin 2, (completedTangentImage d p).mkQ
        (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p) ∧
    ∀ t : Fin 2 → TangentSpace (𝓡 2) p, 0 < G.surfaceOrientation.topForm p t →
      0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
          ASDNormalConventions.chartNormalFrame G C p 0,
          ASDNormalConventions.chartNormalFrame G C p 1] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts; let _ := G.ambientManifold
  let _ := G.surfaceCharts; let _ := G.surfaceManifold
  dsimp only
  intro F a C p hp hw hzero hvertical hline
  have hframe := orderedFrameQuotient d F a C p hp hw hzero hvertical hline
  refine ⟨hframe, ?_⟩
  intro t ht
  exact ((orientedNormalFrame_spec d a).2.2 p hp).2.2.2 t ht
    (ASDNormalConventions.chartNormalFrame G C p) hframe

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
    let w := C.chart.symm (Completion.surfaceMap d p)
    let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
    w ∈ C.chart.source →
    F ⟨p, 0⟩ = Completion.surfaceMap d p →
    fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 = ContinuousLinearMap.id ℝ (Model 2) →
    (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
      F ⟨p, normalVector d a p v⟩) →
    (∀ i : Fin 2, (completedTangentImage d p).mkQ
        (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p) ∧
    ∀ t : Fin 2 → TangentSpace (𝓡 2) p, 0 < G.surfaceOrientation.topForm p t →
      0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
          ASDNormalConventions.chartNormalFrame G C p 0,
          ASDNormalConventions.chartNormalFrame G C p 1] := vertical_normalization_determines_the_chart_normal_frame

end KnotHolonomy.ProofExecution20261113.OriginalVerticalNormalizationDeterminesTheChartNormalFrame

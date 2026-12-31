import KnotHolonomy.ProofExecution20261113.OriginalSurfaceMetricAndAngularFormAdmitSmoothPlaneExtensions
import KnotHolonomy.ProofExecution20261113.OriginalAngularFormAgreesAcrossFramesAndEnds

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
open OriginalSurfaceMetricAndAngularFormAdmitSmoothPlaneExtensions
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalPlaneConeTensorsReadTheSameBaseDerivative

section Chart

private def projection : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem projectedDerivative (f : Model 4 → Model 4) (x : Model 4)
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (baseCoordinates ∘ f) x ∧
    ∀ u : Model 4, fderiv ℝ (baseCoordinates ∘ f) x u =
      baseCoordinates (fderiv ℝ f x u) := by
  have h : HasFDerivAt (baseCoordinates ∘ f) (projection.comp (fderiv ℝ f x)) x :=
    projection.hasFDerivAt.comp x hf.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  intro u
  rw [h.fderiv]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 2) S]

-- Compare in the fixed model of the tangent fibers. This lets the
-- eventual equality identify the foot points separately from the velocities.
set_option maxHeartbeats 900000 in
private theorem chartVelocities
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (f : Model 4 → Model 4) (p : Model 4 → S) (x : Model 4)
    (hf : DifferentiableAt ℝ f x) (hy : baseCoordinates (f x) ∈ χ.source)
    (he : p =ᶠ[𝓝 x] χ ∘ baseCoordinates ∘ f) :
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x ∧
    ∀ u : Model 4,
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) : Model 2) =
      mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ (baseCoordinates (f x))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates (f x))).symm
          (baseCoordinates (fderiv ℝ f x u))) := by
  let q := baseCoordinates ∘ f
  obtain ⟨hq, hD⟩ := projectedDerivative f x hf
  have hqm : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) q x :=
    hq.mdifferentiableAt
  have hc : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2) χ (q x) :=
    (hχ.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨(hc.comp x hqm).congr_of_eventuallyEq he, ?_⟩
  intro u
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 2)
  rw [hd, mfderiv_comp x hc hqm, mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ (q x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q x)).symm
        (fderiv ℝ (baseCoordinates ∘ f) x u)) = _
  rw [hD u]
  rfl

-- Both slots of B and the angular form must use the same tangent map.
private theorem transportValues
    (α : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (p q : S) (he : p = q)
    (X : Model 4 → TangentSpace (𝓡 2) p)
    (Y : Model 4 → TangentSpace (𝓡 2) q)
    (h : ∀ u, (X u : Model 2) = Y u) :
    (∀ u, α q (Y u) = α p (X u)) ∧
    ∀ u v, B q (Y u) (Y v) = B p (X u) (X v) := by
  subst q
  have hXY : X = Y := funext h
  subst Y
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 900000 in
private theorem readChart
    (χ : OpenPartialHomeomorph (Model 2) S)
    (hχ : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source)
    (α : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (B : ∀ p : S, TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
    (W : Set (Model 2)) (b : SmoothMetric (n := 2) (Model 2))
    (A : Model 2 → Model 2 →L[ℝ] ℝ)
    (hW : W ⊆ χ.source) :
    let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    (∀ y ∈ W, ∀ u : Model 2, A y u = α (χ y) (J y u)) →
    (∀ y ∈ W, ∀ u v : Model 2,
      b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
        B (χ y) (J y u) (J y v)) →
    ∀ (x : Model 4) (f : Model 4 → Model 4) (p : Model 4 → S),
      DifferentiableAt ℝ f x → baseCoordinates (f x) ∈ W →
      p =ᶠ[𝓝 x] χ ∘ baseCoordinates ∘ f →
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x ∧
      let y := baseCoordinates (f x)
      let Z := fun u => baseCoordinates (fderiv ℝ f x u)
      let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      (∀ u, A y (Z u) = α (p x) (X u)) ∧
      ∀ u v, b.tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z v)) =
        B (p x) (X u) (X v) := by
  intro J hA hb x f p hf hy he
  obtain ⟨hp, hv⟩ := chartVelocities χ hχ f p x hf (hW hy) he
  let y := baseCoordinates (f x)
  let Z := fun u => baseCoordinates (fderiv ℝ f x u)
  let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  have ht := transportValues α B (p x) (χ y) he.eq_of_nhds X (fun u => J y (Z u)) hv
  exact ⟨hp, fun u => (hA y hy (Z u)).trans (ht.1 u),
    fun u v => (hb y hy (Z u) (Z v)).trans (ht.2 u v)⟩

end Chart

set_option maxHeartbeats 900000 in
theorem plane_cone_tensors_read_the_same_base_derivative :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) →
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) →
    ∃ (W : Completion.Surface d → Set (Model 2))
      (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
      ∀ a : Completion.Surface d,
        let χ := surfaceChart d a
        let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a) ∧
        (∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
        (∀ y ∈ W a, ∀ u v : Model 2,
          (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
            B (χ y) (J y u) (J y v)) ∧
        ∀ (x : Model 4) (f : Model 4 → Model 4) (p : Model 4 → Completion.Surface d),
          DifferentiableAt ℝ f x → baseCoordinates (f x) ∈ W a →
          p =ᶠ[𝓝 x] χ ∘ baseCoordinates ∘ f →
          MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x ∧
          let y := baseCoordinates (f x)
          let Z := fun u => baseCoordinates (fderiv ℝ f x u)
          let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          (∀ u, A a y (Z u) = α a (p x) (X u)) ∧
          ∀ u v, (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z u))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z v)) =
            B (p x) (X u) (X v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro B hs hp hd
  have h := surface_metric_and_angular_form_admit_smooth_plane_extensions d B hs hp hd
  dsimp only at h
  choose W b A hWA using h
  refine ⟨W, b, A, ?_⟩
  intro a
  obtain ⟨ho, ha, hW, hsm, hA, hb⟩ := hWA a
  refine ⟨ho, ha, hW, hsm, hA, hb, ?_⟩
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  exact readChart (surfaceChart d a) (surfaceChart_spec d a).2.2.1
    α B (W a) (b a) (A a) hW hA hb

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ B : ∀ p : Completion.Surface d,
      TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ,
    (∀ p (u v : TangentSpace (𝓡 2) p), B p u v = B p v u) →
    (∀ p, ∀ u : TangentSpace (𝓡 2) p, u ≠ 0 → 0 < B p u u) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 2) (Completion.Surface d) => B x.proj x.2 x.2) →
    ∃ (W : Completion.Surface d → Set (Model 2))
      (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
      (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ),
      ∀ a : Completion.Surface d,
        let χ := surfaceChart d a
        let J := fun y : Model 2 => (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
        IsOpen (W a) ∧ χ.symm a ∈ W a ∧ W a ⊆ χ.source ∧ ContDiff ℝ ∞ (A a) ∧
        (∀ y ∈ W a, ∀ u : Model 2, A a y u = α a (χ y) (J y u)) ∧
        (∀ y ∈ W a, ∀ u v : Model 2,
          (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
            B (χ y) (J y u) (J y v)) ∧
        ∀ (x : Model 4) (f : Model 4 → Model 4) (p : Model 4 → Completion.Surface d),
          DifferentiableAt ℝ f x → baseCoordinates (f x) ∈ W a →
          p =ᶠ[𝓝 x] χ ∘ baseCoordinates ∘ f →
          MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x ∧
          let y := baseCoordinates (f x)
          let Z := fun u => baseCoordinates (fderiv ℝ f x u)
          let X := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
          (∀ u, A a y (Z u) = α a (p x) (X u)) ∧
          ∀ u v, (b a).tensor y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z u))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Z v)) =
            B (p x) (X u) (X v) := plane_cone_tensors_read_the_same_base_derivative

end KnotHolonomy.ProofExecution20261113.OriginalPlaneConeTensorsReadTheSameBaseDerivative

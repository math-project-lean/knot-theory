import KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimsComputeActualCoreCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)
open OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open OriginalCorrectedRimsComputeActualCoreCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimFunctionsComputeCoreCurvature

universe u

private theorem inverse_reads_column {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F N : E2 →L[ℝ] E) (Q : E2 →L[ℝ] E2) (h : Bijective Q)
    (he : ∀ u, F (Q u) = N u) (b : E2) :
    N (Q.inverse b) = F b := by
  have hi : Q.IsInvertible :=
    ⟨(LinearEquiv.ofBijective Q.toLinearMap h).toContinuousLinearEquiv,rfl⟩
  rw [← he,hi.self_apply_inverse]

theorem the_two_actual_rim_functions_compute_core_curvature :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
      (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : E2 → ℝ),
      ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
      (∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      readsActualCurvature d Ω α ∧
      (∀ (side : Bool) (q : Completion.Surface d),
        q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω q = 0) ∧
      (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
      properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
      properSourceIntrinsicIntegral d α =
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
      ∀ (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) →
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) →
        ContDiff ℝ ∞ WOut → (∀ t, WOut t ≠ 0) →
        ContDiff ℝ ∞ WIn → (∀ t, WIn t ≠ 0) →
          let W := fun e : Bool => if e then WOut else WIn
          let D := fun e => angularRate (W e)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (W e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
          properSourceIntrinsicIntegral d α = flux ∧
          (∫ x in (PuncturedSource d), c x) = flux ∧
          ∀ (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
            (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
            properSourceIntrinsicIntegral d α' = flux := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro Fr g U L
  obtain ⟨A,Ω,α,c,hsm,hout,hin,hall,hread,hend,hratio,hder,hint,hval,hst,H⟩ :=
    the_corrected_rims_compute_actual_core_curvature d
  refine ⟨A,Ω,α,c,hsm,hout,hin,hall,hread,hend,hratio,hder,hint,hval,hst,?_⟩
  intro Q w z F₁ wOut WOut WIn hQ hi hso hno hsi hni W
  let v := fun (e : Bool) (s : Circle) => if e then (Q s).inverse (basis2 0) else z s
  let wv := fun (e : Bool) (t : ℝ) =>
    Complex.orthonormalBasisOneI.repr.symm (v e (Circle.exp t)) * U (properSourceBoundaryCurve d e t)
  have he : wv = W := by
    funext e
    cases e <;> rfl
  have hs : ∀ e, ContDiff ℝ ∞ (wv e) := by
    intro e
    cases e
    · exact hsi
    · exact hso
  have hn : ∀ e t, wv e t ≠ 0 := by
    intro e
    cases e
    · exact hni
    · exact hno
  have h := H v
  have hq : ∀ (e : Bool) (t : ℝ),
      let p : E2 := properSourceBoundaryCurve d e t
      let x := v e (Circle.exp t)
      (L p).mkQ (if e then normalDirectionsCLM K (Circle.exp t) x else
        fderiv ℝ (fun y : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • y))
          (ambientKnot unknotRepresentative (Circle.exp t))
          (normalDirectionsCLM unknotRepresentative (Circle.exp t) x)) =
        (L p).mkQ (Fr p (basis2 0)) := by
    intro e t
    cases e
    · exact ((hi (Circle.exp t)).2.2 (z (Circle.exp t))).mpr rfl
    · let s := Circle.exp t
      exact congrArg (L (circlePoint s)).mkQ (inverse_reads_column (Fr (circlePoint s))
        (normalDirectionsCLM K s) (Q s) (hQ s).1 (hQ s).2 (basis2 0))
  have hres := h hq hs hn
  rw [← he]
  exact hres

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let U := fun p : PuncturedSource d =>
      ∏ i : ActualDoublePoint d × Bool, sourceSheetComplexChart d i.1 i.2 p
    let L := fun p : E2 => LinearMap.range (fderiv ℝ d.map p).toLinearMap
    ∃ (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
      (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : E2 → ℝ),
      ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
        (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
          (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
      IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
      (∀ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (α : ProperSourceTwoForm d), readsActualCurvature d Ω α →
        properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
        properSourceIntrinsicIntegral d α =
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
          (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      readsActualCurvature d Ω α ∧
      (∀ (side : Bool) (q : Completion.Surface d),
        q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω q = 0) ∧
      (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
      properSourceIntrinsicExteriorDerivative d A = α ∧ ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
      properSourceIntrinsicIntegral d α =
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ) ∧
      ∀ (Q : Circle → E2 →L[ℝ] E2) (w : E2 → E2),
        let z := fun s : Circle => g.radius⁻¹ • w (g.radius • circlePoint s)
        let F₁ := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm (z (Circle.exp t))
        let wOut := fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse (basis2 0))
        let WOut := fun t => wOut t * U (properSourceBoundaryCurve d true t)
        let WIn := fun t => F₁ t * U (properSourceBoundaryCurve d false t)
        (∀ s : Circle, Bijective (Q s) ∧
          ∀ u : E2, Fr (circlePoint s) (Q s u) = normalDirectionsCLM K s u) →
        (∀ s : Circle,
          let u := g.radius • circlePoint s
          let p : E2 := (innerSourceCircle d s : E2)
          p = g.center + u ∧ u ∈ Metric.closedBall (0 : E2) g.radius ∧
          ∀ v : E2,
            (L p).mkQ (fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
              (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)) =
            (L p).mkQ (Fr p (basis2 0)) ↔ v = g.radius⁻¹ • w u) →
        ContDiff ℝ ∞ WOut → (∀ t, WOut t ≠ 0) →
        ContDiff ℝ ∞ WIn → (∀ t, WIn t ≠ 0) →
          let W := fun e : Bool => if e then WOut else WIn
          let D := fun e => angularRate (W e)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WOut t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate WIn t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (W e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
          properSourceIntrinsicIntegral d α = flux ∧
          (∫ x in (PuncturedSource d), c x) = flux ∧
          ∀ (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
            (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
            properSourceIntrinsicIntegral d α' = flux := the_two_actual_rim_functions_compute_core_curvature

end KnotHolonomy.ProofExecution20261113.OriginalTwoActualRimFunctionsComputeCoreCurvature

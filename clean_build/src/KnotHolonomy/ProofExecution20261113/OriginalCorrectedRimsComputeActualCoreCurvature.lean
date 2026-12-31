import KnotHolonomy.ProofExecution20261113.OriginalPositiveNormalSuppliesItsActualCorrectedOpenCover
import KnotHolonomy.ProofExecution20261113.OriginalNormalDirectionsReadTheTwoNativeRimPeriods
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimPotentialReadsItsNativeAngularRate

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
open OriginalPositiveNormalSuppliesItsActualCorrectedOpenCover OriginalNormalDirectionsReadTheTwoNativeRimPeriods OriginalCorrectedRimPotentialReadsItsNativeAngularRate

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimsComputeActualCoreCurvature

universe u

private theorem circle_lift {X : Type} (u : X → ℂ) (x y : Circle → X) (v : Bool → Circle → E2)
    (w : Bool → ℝ → ℂ)
    (hw : ∀ e t, w e t = Complex.orthonormalBasisOneI.repr.symm (v e (Circle.exp t)) *
      u (if e then x (Circle.exp t) else y (Circle.exp t)))
    (hn : ∀ e t, w e t ≠ 0) :
    ∃ z : Bool → Circle → ℂ, (∀ e, z e ∘ Circle.exp = w e) ∧ ∀ e s, z e s ≠ 0 := by
  let z := fun (e : Bool) (s : Circle) =>
    Complex.orthonormalBasisOneI.repr.symm (v e s) * u (if e then x s else y s)
  have h (e : Bool) : z e ∘ Circle.exp = w e :=
    funext fun t => (hw e t).symm
  refine ⟨z,h,?_⟩
  intro e s
  obtain ⟨t,rfl⟩ := Circle.exp_surjective s
  exact fun he => hn e t ((hw e t).trans he)

theorem the_corrected_rims_compute_actual_core_curvature :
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
      ∀ v : Bool → Circle → E2,
        let W := fun (e : Bool) (t : ℝ) (x : E2) =>
          if e then normalDirectionsCLM K (Circle.exp t) x else
          fderiv ℝ (fun z : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • z))
            (ambientKnot unknotRepresentative (Circle.exp t))
            (normalDirectionsCLM unknotRepresentative (Circle.exp t) x)
        let w := fun (e : Bool) (t : ℝ) =>
          Complex.orthonormalBasisOneI.repr.symm (v e (Circle.exp t)) *
            U (properSourceBoundaryCurve d e t)
        (∀ e t, let p : E2 := properSourceBoundaryCurve d e t
          (L p).mkQ (W e t (v e (Circle.exp t))) = (L p).mkQ (Fr p (basis2 0))) →
        (∀ e, ContDiff ℝ ∞ (w e)) → (∀ e t, w e t ≠ 0) →
          let D := fun e => angularRate (w e)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), D true t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), D false t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (w e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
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
  obtain ⟨P,a,F,V,f,ho,hcov,hsub,hs,hn,hmatch,hV,hrim,_,_,hf,hsel⟩ :=
    the_positive_normal_supplies_its_actual_corrected_open_cover d
  let J := Completion.Surface d ⊕ (ActualDoublePoint d × Bool)
  obtain ⟨A,_,_,_,hsm,_,_,hout,hin,hall,Ω,α,c,hread,hend,hratio,hder,hint,hval,hst,hflux⟩ :=
    the_same_normal_directions_read_the_two_native_rim_periods d J P a F ho hcov hsub hs hn hmatch
  refine ⟨A,Ω,α,c,hsm,hout,hin,hall,hread,hend,hratio,hder,hint,hval,hst,?_⟩
  intro v W w hq hw hne
  obtain ⟨z,hz,hnz⟩ := circle_lift U (outerSourceCircle d) (innerSourceCircle d) v w
    (by intro e t; cases e <;> rfl) hne
  have hzs (e : Bool) : ContDiff ℝ ∞ (z e ∘ Circle.exp) := by
    rw [hz]
    exact hw e
  have hlocal (e : Bool) (t : ℝ) : ∃ i, properSourceBoundaryCurve d e t ∈ P i ∧
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d (a i)) e t +
        angularRate (F i ∘ properSourceBoundaryCurve d e) t = angularRate (z e ∘ Circle.exp) t := by
    let p := properSourceBoundaryCurve d e t
    let b := Completion.surfaceCore d p
    have hmem : p ∈ range (outerSourceCircle d) ∪ range (innerSourceCircle d) := by
      unfold p properSourceBoundaryCurve
      split
      · exact Or.inl ⟨Circle.exp t,rfl⟩
      · exact Or.inr ⟨Circle.exp t,rfl⟩
    have hi : p ∈ P (Sum.inl b) := hsel p hmem
    refine ⟨Sum.inl b,hi,?_⟩
    obtain ⟨hP,ha,hF,_,hcoord⟩ := hf b
    have hsi := hs (Sum.inl b)
    have hni := hn (Sum.inl b)
    rw [hP,hF] at hsi hni
    rw [hP] at hcoord hi
    rw [ha,hF,hz e]
    exact the_corrected_rim_potential_reads_its_native_angular_rate d b e V (f b) U
      (v e ∘ Circle.exp) hV hrim (fun q h => (hcoord q h).2) hsi hni (hq e) t hi.2
  have he : (fun e => z e ∘ Circle.exp) = w := funext hz
  rw [← he]
  exact hflux z hzs hnz hlocal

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
      ∀ v : Bool → Circle → E2,
        let W := fun (e : Bool) (t : ℝ) (x : E2) =>
          if e then normalDirectionsCLM K (Circle.exp t) x else
          fderiv ℝ (fun z : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • z))
            (ambientKnot unknotRepresentative (Circle.exp t))
            (normalDirectionsCLM unknotRepresentative (Circle.exp t) x)
        let w := fun (e : Bool) (t : ℝ) =>
          Complex.orthonormalBasisOneI.repr.symm (v e (Circle.exp t)) *
            U (properSourceBoundaryCurve d e t)
        (∀ e t, let p : E2 := properSourceBoundaryCurve d e t
          (L p).mkQ (W e t (v e (Circle.exp t))) = (L p).mkQ (Fr p (basis2 0))) →
        (∀ e, ContDiff ℝ ∞ (w e)) → (∀ e t, w e t ≠ 0) →
          let D := fun e => angularRate (w e)
          let flux := (∫ t in (0 : ℝ)..(2 * Real.pi), D true t) -
            (∫ t in (0 : ℝ)..(2 * Real.pi), D false t)
          (∀ e, properSourceIntrinsicBoundaryCovectorDensity d A e = D e ∧
            Periodic (w e) (2 * Real.pi) ∧ Periodic (D e) (2 * Real.pi) ∧
            Continuous (D e) ∧ IntervalIntegrable (D e) volume 0 (2 * Real.pi) ∧
            (∫ t in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A e t) =
              (∫ t in (0 : ℝ)..(2 * Real.pi), D e t)) ∧
          properSourceIntrinsicIntegral d α = flux ∧
          (∫ x in (PuncturedSource d), c x) = flux ∧
          ∀ (Ω' : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
            (α' : ProperSourceTwoForm d), readsActualCurvature d Ω' α' →
            properSourceIntrinsicIntegral d α' = flux := the_corrected_rims_compute_actual_core_curvature

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedRimsComputeActualCoreCurvature

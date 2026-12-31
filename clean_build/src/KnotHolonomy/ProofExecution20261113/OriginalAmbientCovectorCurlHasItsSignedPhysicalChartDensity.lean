import KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalAmbientCovectorPullbackHasItsIntrinsicPhysicalCoreCurl
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
  (normalCurvatureRead the_same_native_normal_curvature_coefficient_reads_the_ordered_horizontal_pair)

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity

local notation "E" => Model 2

set_option maxHeartbeats 2000000 in
private theorem ordered_inclusion_det (D : E →L[ℝ] E) :
    (D (basis2 0)) 0 * (D (basis2 1)) 1 -
      (D (basis2 0)) 1 * (D (basis2 1)) 0 = D.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hd : b.det (D.toLinearMap ∘ b) = D.det := by
    rw [b.det_comp, b.det_self, mul_one]
  have he : b.det (D.toLinearMap ∘ b) =
      (D (basis2 0)) 0 * (D (basis2 1)) 1 -
        (D (basis2 1)) 0 * (D (basis2 0)) 1 := by
    simp only [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
      Function.comp_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, basis2]
    rfl
  rw [← hd, he, mul_comm ((D (basis2 0)) 1)]

set_option maxHeartbeats 3000000 in
private theorem ordered_row_curl (a : E → E →L[ℝ] ℝ) (x : E) (D : E →L[ℝ] E) :
    fderiv ℝ a x (D (basis2 0)) (D (basis2 1)) -
      fderiv ℝ a x (D (basis2 1)) (D (basis2 0)) =
        normalCurvatureRead a x * D.det := by
  have h := the_same_native_normal_curvature_coefficient_reads_the_ordered_horizontal_pair
    a x (D (basis2 0)) (D (basis2 1))
  rw [ordered_inclusion_det, mul_comm] at h
  exact h

set_option maxHeartbeats 3000000 in
private theorem inclusion_row_ratio
    {K : Representative} (d : ImmersedDisk K) (p : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ)
    (a : E → E →L[ℝ] ℝ) (x : E) (J : TangentSpace (𝓡∂ 2) p →L[ℝ] E)
    (h : ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      α v = fderiv ℝ a x (J (v 0)) (J (v 1)) -
        fderiv ℝ a x (J (v 1)) (J (v 0))) :
    properSourceFormRatio d p α =
      normalCurvatureRead a x *
        (J.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det := by
  let W := (properSourceInclusionEquiv d p).symm
  let D := J.comp W.toContinuousLinearMap
  let v : Fin 2 → TangentSpace (𝓡∂ 2) p :=
    fun i => W (![basis2 0, basis2 1] i)
  have hFrame : properSourceFormRatio d p α = α v :=
    properSourceFormRatio_inclusion_coefficient d p α
  calc
    properSourceFormRatio d p α = α v := hFrame
    _ = fderiv ℝ a x (J (v 0)) (J (v 1)) -
          fderiv ℝ a x (J (v 1)) (J (v 0)) := h v
    _ = normalCurvatureRead a x * D.det := ordered_row_curl a x D

section Flux

variable {K : Representative} (d : ImmersedDisk K)

set_option maxHeartbeats 3000000 in
private theorem restricted_row_flux
    (α : ProperSourceTwoForm d) (hα : ProperSourceFormIntegrable d α)
    (u : PuncturedSource d → ℝ) (C : Set (PuncturedSource d)) (hC : MeasurableSet C)
    (hRead : ∀ p ∈ C, properSourceFormRatio d p (α p) = u p) :
    IntegrableOn u C (properSourceAreaMeasure d) ∧
      (∫ p in C, u p ∂properSourceAreaMeasure d) =
        ∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d := by
  let f := fun p => properSourceFormRatio d p (α p)
  have he : EqOn f u C := hRead
  have hi : Integrable f (properSourceAreaMeasure d) := hα
  exact ⟨hi.integrableOn.congr_fun he hC, setIntegral_congr_fun hC he.symm⟩

set_option maxHeartbeats 3000000 in
private theorem finite_row_flux
    (α : ProperSourceTwoForm d) (hα : ProperSourceFormIntegrable d α)
    (n : ℕ) (C : Fin n → Set (PuncturedSource d))
    (u : Fin n → PuncturedSource d → ℝ)
    (hMeas : ∀ i, MeasurableSet (C i))
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : (⋃ i, C i) = Set.univ)
    (hRead : ∀ i, ∀ p ∈ C i, properSourceFormRatio d p (α p) = u i p) :
    (∑ i, ∫ p in C i, u i p ∂properSourceAreaMeasure d) =
      properSourceIntrinsicIntegral d α := by
  let μ := properSourceAreaMeasure d
  let f := fun p => properSourceFormRatio d p (α p)
  have hi : Integrable f μ := hα
  have hPieces (i : Fin n) :
      (∫ p in C i, u i p ∂μ) = ∫ p in C i, f p ∂μ :=
    (restricted_row_flux d α hα (u i) (C i) (hMeas i) (hRead i)).2
  calc
    (∑ i, ∫ p in C i, u i p ∂μ) =
        ∑ i, ∫ p in C i, f p ∂μ :=
      Finset.sum_congr rfl (fun i _ => hPieces i)
    _ = ∫ p in ⋃ i, C i, f p ∂μ :=
      (integral_iUnion_fintype hMeas hDisj (fun _ => hi.integrableOn)).symm
    _ = ∫ p, f p ∂μ := by rw [hCover, setIntegral_univ]
    _ = properSourceIntrinsicIntegral d α := rfl

set_option maxHeartbeats 3000000 in
private theorem corrected_row_flux
    (α : ProperSourceTwoForm d) (hα : ProperSourceFormIntegrable d α)
    (u : PuncturedSource d → ℝ) (C : Set (PuncturedSource d)) (hC : MeasurableSet C)
    (hRead : ∀ p ∈ C, properSourceFormRatio d p (α p) = u p)
    (β : ProperSourceTwoForm d) (hβ : ProperSourceFormIntegrable d β) (omegaReal : ℝ) :
    IntegrableOn (fun p => u p - omegaReal * properSourceFormRatio d p (β p)) C
      (properSourceAreaMeasure d) ∧
    (∫ p in C, (u p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
      (∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) -
        omegaReal * ∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d := by
  let μ := properSourceAreaMeasure d
  let f := fun p => properSourceFormRatio d p (β p)
  have hf : Integrable f μ := hβ
  have hw : IntegrableOn (fun p => omegaReal * f p) C μ := (hf.const_mul omegaReal).integrableOn
  obtain ⟨hu, he⟩ := restricted_row_flux d α hα u C hC hRead
  refine ⟨hu.sub hw, ?_⟩
  rw [integral_sub hu hw, integral_const_mul, he]

set_option maxHeartbeats 3000000 in
private theorem corrected_partition_flux
    (α : ProperSourceTwoForm d) (hα : ProperSourceFormIntegrable d α)
    (n : ℕ) (C : Fin n → Set (PuncturedSource d))
    (u : Fin n → PuncturedSource d → ℝ)
    (hMeas : ∀ i, MeasurableSet (C i))
    (hDisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCover : (⋃ i, C i) = Set.univ)
    (hRead : ∀ i, ∀ p ∈ C i, properSourceFormRatio d p (α p) = u i p)
    (β : ProperSourceTwoForm d) (hβ : ProperSourceFormIntegrable d β) (omegaReal : ℝ) :
    (∑ i, ∫ p in C i,
      (u i p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
      properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β := by
  let μ := properSourceAreaMeasure d
  let f := fun p => properSourceFormRatio d p (α p)
  let g := fun p => properSourceFormRatio d p (β p)
  have hF := finite_row_flux d α hα n C (fun _ => f) hMeas hDisj hCover
    (fun _ _ _ => rfl)
  have hG := finite_row_flux d β hβ n C (fun _ => g) hMeas hDisj hCover
    (fun _ _ _ => rfl)
  calc
    (∑ i, ∫ p in C i, (u i p - omegaReal * g p) ∂μ) =
        ∑ i, ((∫ p in C i, f p ∂μ) - omegaReal * ∫ p in C i, g p ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (corrected_row_flux d α hα (u i) (C i) (hMeas i) (hRead i) β hβ omegaReal).2
    _ = properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hF, hG]

set_option maxHeartbeats 3000000 in
private theorem affine_form_ratio
    (α β : ProperSourceTwoForm d) (omegaReal : ℝ) (p : PuncturedSource d) :
    properSourceFormRatio d p (α p - omegaReal • β p) =
      properSourceFormRatio d p (α p) - omegaReal * properSourceFormRatio d p (β p) := by
  rw [properSourceFormRatio_inclusion_coefficient,
    properSourceFormRatio_inclusion_coefficient d p (α p),
    properSourceFormRatio_inclusion_coefficient d p (β p)]; rfl

set_option maxHeartbeats 3000000 in
private theorem affine_form_integral
    (α : ProperSourceTwoForm d) (hα : ProperSourceFormIntegrable d α)
    (β : ProperSourceTwoForm d) (hβ : ProperSourceFormIntegrable d β) (omegaReal : ℝ) :
    let γ : ProperSourceTwoForm d := fun p => α p - omegaReal • β p
    ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β := by
  let f := fun p => properSourceFormRatio d p (α p)
  let g := fun p => properSourceFormRatio d p (β p)
  have hf : Integrable f (properSourceAreaMeasure d) := hα
  have hg : Integrable g (properSourceAreaMeasure d) := hβ
  have he : (fun p => properSourceFormRatio d p (α p - omegaReal • β p)) =
      fun p => f p - omegaReal * g p :=
    funext (affine_form_ratio d α β omegaReal)
  dsimp only [ProperSourceFormIntegrable, properSourceIntrinsicIntegral]
  rw [he]
  refine ⟨hf.sub (hg.const_mul omegaReal), ?_⟩
  rw [integral_sub hf (hg.const_mul omegaReal), integral_const_mul]

end Flux

set_option maxHeartbeats 8000000 in
theorem ambient_covector_curl_has_its_signed_physical_chart_density :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    let χ := CompletionOrientedNormalFrame.surfaceChart d
    let L := fun t => Completion.surfaceMap d ∘ χ t
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let a := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let A := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let α := properSourceIntrinsicExteriorDerivative d A
    let g := fun t => (χ t).symm ∘ Completion.surfaceCore d
    let D := fun t (p : PuncturedSource d) => (mvfderiv (𝓡∂ 2) (g t) p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let h := fun t p => normalCurvatureRead (a t) (g t p) * (D t p).det
    (∀ t, ∀ p ∈ goodCorePatch d t, properSourceFormRatio d p (α p) = h t p) ∧
    ProperSourceFormIntegrable d α ∧
    (∀ t, ∀ C ⊆ goodCorePatch d t, MeasurableSet C →
      IntegrableOn (h t) C (properSourceAreaMeasure d) ∧
      (∫ p in C, h t p ∂properSourceAreaMeasure d) =
        ∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) ∧
    (∀ t s, EqOn (h t) (h s) (goodCorePatch d t ∩ goodCorePatch d s)) ∧
    (∀ t, ∀ C ⊆ goodCorePatch d t, MeasurableSet C →
      ∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ,
      IntegrableOn (fun p => h t p - omegaReal * properSourceFormRatio d p (β p)) C
        (properSourceAreaMeasure d) ∧
      (∫ p in C, (h t p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
        (∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) -
          omegaReal * ∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d) ∧
    (∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ, let γ : ProperSourceTwoForm d := fun p => α p - omegaReal • β p
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β) ∧
    ∀ (n : ℕ) (t : Fin n → Completion.Surface d) (C : Fin n → Set (PuncturedSource d)),
      (∀ i, C i ⊆ goodCorePatch d (t i)) →
      (∀ i, MeasurableSet (C i)) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      (⋃ i, C i) = Set.univ →
      (∑ i, ∫ p in C i, h (t i) p ∂properSourceAreaMeasure d) =
        properSourceIntrinsicIntegral d α ∧
      ((∑ i, ∫ p in C i, h (t i) p ∂properSourceAreaMeasure d) =
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      ∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ,
        (∑ i, ∫ p in C i,
          (h (t i) p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
          properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β := by
  intro K d G b₀ hb χ L F a A α g D h
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  have hPull := ambient_covector_pullback_has_its_intrinsic_physical_core_curl d b₀ hb
  have hRatio (t : Completion.Surface d) (p : PuncturedSource d)
      (hp : p ∈ goodCorePatch d t) :
      properSourceFormRatio d p (α p) = h t p := by
    have hPair := ((hPull t).2.2 p hp).2.2
    exact inclusion_row_ratio d p (α p) (a t) (g t p) (mvfderiv (𝓡∂ 2) (g t) p) hPair
  let t₀ := Completion.surfaceCore d (outerSourceCircle d 1)
  have hStokes := native_proper_source_current_reference_intrinsic_covector_stokes d A
    (hPull t₀).1
  have hα : ProperSourceFormIntegrable d α := hStokes.1
  refine ⟨hRatio, hα, ?_, ?_, ?_, affine_form_integral d α hα, ?_⟩
  · intro t C hC hMeas
    exact restricted_row_flux d α hα (h t) C hMeas
      (fun p hp => hRatio t p (hC hp))
  · intro t s p hp
    exact (hRatio t p hp.1).symm.trans (hRatio s p hp.2)
  · intro t C hC hMeas
    exact corrected_row_flux d α hα (h t) C hMeas
      (fun p hp => hRatio t p (hC hp))
  · intro n t C hC hMeas hDisj hCover
    let u := fun i => h (t i)
    have hRead (i : Fin n) (p : PuncturedSource d) (hp : p ∈ C i) :
        properSourceFormRatio d p (α p) = u i p :=
      hRatio (t i) p (hC i hp)
    have hValue := finite_row_flux d α hα n C u hMeas hDisj hCover hRead
    exact ⟨hValue, hValue.trans hStokes.2.2.2,
      corrected_partition_flux d α hα n C u hMeas hDisj hCover hRead⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ b₀ : (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => b₀ z.proj z.2) →
    let χ := CompletionOrientedNormalFrame.surfaceChart d
    let L := fun t => Completion.surfaceMap d ∘ χ t
    let F := Completion.surfaceMap d ∘ Completion.surfaceCore d
    let a := fun t (x : Model 2) => (b₀ (L t x)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (L t) x).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
    let A := fun p : PuncturedSource d => (b₀ (F p)).comp (mfderiv (𝓡∂ 2) (𝓡 4) F p)
    let α := properSourceIntrinsicExteriorDerivative d A
    let g := fun t => (χ t).symm ∘ Completion.surfaceCore d
    let D := fun t (p : PuncturedSource d) => (mvfderiv (𝓡∂ 2) (g t) p).comp
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let h := fun t p => normalCurvatureRead (a t) (g t p) * (D t p).det
    (∀ t, ∀ p ∈ goodCorePatch d t, properSourceFormRatio d p (α p) = h t p) ∧
    ProperSourceFormIntegrable d α ∧
    (∀ t, ∀ C ⊆ goodCorePatch d t, MeasurableSet C →
      IntegrableOn (h t) C (properSourceAreaMeasure d) ∧
      (∫ p in C, h t p ∂properSourceAreaMeasure d) =
        ∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) ∧
    (∀ t s, EqOn (h t) (h s) (goodCorePatch d t ∩ goodCorePatch d s)) ∧
    (∀ t, ∀ C ⊆ goodCorePatch d t, MeasurableSet C →
      ∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ,
      IntegrableOn (fun p => h t p - omegaReal * properSourceFormRatio d p (β p)) C
        (properSourceAreaMeasure d) ∧
      (∫ p in C, (h t p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
        (∫ p in C, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) -
          omegaReal * ∫ p in C, properSourceFormRatio d p (β p) ∂properSourceAreaMeasure d) ∧
    (∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ, let γ : ProperSourceTwoForm d := fun p => α p - omegaReal • β p
      ProperSourceFormIntegrable d γ ∧
      properSourceIntrinsicIntegral d γ =
        properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β) ∧
    ∀ (n : ℕ) (t : Fin n → Completion.Surface d) (C : Fin n → Set (PuncturedSource d)),
      (∀ i, C i ⊆ goodCorePatch d (t i)) →
      (∀ i, MeasurableSet (C i)) →
      Pairwise (fun i j => Disjoint (C i) (C j)) →
      (⋃ i, C i) = Set.univ →
      (∑ i, ∫ p in C i, h (t i) p ∂properSourceAreaMeasure d) =
        properSourceIntrinsicIntegral d α ∧
      ((∑ i, ∫ p in C i, h (t i) p ∂properSourceAreaMeasure d) =
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
        (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)) ∧
      ∀ (β : ProperSourceTwoForm d), ProperSourceFormIntegrable d β →
      ∀ omegaReal : ℝ,
        (∑ i, ∫ p in C i,
          (h (t i) p - omegaReal * properSourceFormRatio d p (β p)) ∂properSourceAreaMeasure d) =
          properSourceIntrinsicIntegral d α - omegaReal * properSourceIntrinsicIntegral d β := ambient_covector_curl_has_its_signed_physical_chart_density

end KnotHolonomy.ProofExecution20261113.OriginalAmbientCovectorCurlHasItsSignedPhysicalChartDensity

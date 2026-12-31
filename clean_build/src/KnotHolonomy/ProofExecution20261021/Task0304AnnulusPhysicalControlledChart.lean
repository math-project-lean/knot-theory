import KnotHolonomy.ProofExecution20261021.Task0304AnnulusInteriorOrdinaryImmersion
import KnotHolonomy.ProofExecution20261021.Task0304AnnulusLiteralRealCoordinate
import KnotHolonomy.ProofExecution20261021.Task0304ControlledPhysicalChartSmoothTransport
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304AnnulusPhysicalControlledChart

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open Task0304AnnulusInteriorOrdinaryImmersion
open Task0304AnnulusLiteralRealCoordinate
open Task0304NativeSeamPlaneDifferential
open Task0304ControlledPhysicalChartSmoothTransport

local instance : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

private theorem actual_annulus_parameter_good
    [ChartedSpace Plane ↥ActualAnnulusInterior]
    [IsManifold (𝓡 2) ∞ ↥ActualAnnulusInterior]
    (f : ↥ActualAnnulusInterior → E4)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, E4) ∞ f)
    (himm : ∀ p : ↥ActualAnnulusInterior,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, E4) f p))
    (chi : OpenPartialHomeomorph ↥ActualAnnulusInterior Plane)
    (hforward : ContMDiffOn (𝓡 2) 𝓘(ℝ, Plane) ∞ chi chi.source)
    (hback : ContMDiffOn 𝓘(ℝ, Plane) (𝓡 2) ∞ chi.symm chi.target) :
    ∀ q ∈ chi.target,
      ContDiffAt ℝ ∞ (fun z : Plane => f (chi.symm z)) q ∧
      Injective (fderiv ℝ (fun z : Plane => f (chi.symm z)) q) := by
  intro q hq
  have hp : chi.symm q ∈ chi.source := chi.map_target hq
  have hInvAt : ContMDiffAt 𝓘(ℝ, Plane) (𝓡 2) ∞ chi.symm q :=
    (hback q hq).contMDiffAt (chi.open_target.mem_nhds hq)
  have hChiAt : ContMDiffAt (𝓡 2) 𝓘(ℝ, Plane) ∞ chi (chi.symm q) :=
    (hforward (chi.symm q) hp).contMDiffAt (chi.open_source.mem_nhds hp)
  have hInvMD := hInvAt.mdifferentiableAt (by simp)
  have hChiMD := hChiAt.mdifferentiableAt (by simp)
  have heq : (chi ∘ chi.symm) =ᶠ[𝓝 q] (id : Plane → Plane) := by
    filter_upwards [chi.open_target.mem_nhds hq] with z hz
    exact chi.right_inv hz
  have hCompInj : Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane)
      (chi ∘ chi.symm) q) := by
    rw [heq.mfderiv_eq, mfderiv_id]
    exact (tangentSpaceCast 𝓘(ℝ, Plane) q ((chi ∘ chi.symm) q)).injective.comp
      (fun _ _ h => h)
  have hInvInj : Injective (mfderiv 𝓘(ℝ, Plane) (𝓡 2) chi.symm q) := by
    intro v w hvw
    apply hCompInj
    rw [mfderiv_comp (x := q) hChiMD hInvMD]
    exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, Plane) chi (chi.symm q)) hvw
  have hFMD := (hf.contMDiffAt (x := chi.symm q)).mdifferentiableAt (by simp)
  have hGInj : Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, E4) (f ∘ chi.symm) q) := by
    rw [mfderiv_comp (x := q) hFMD hInvMD]
    exact (himm (chi.symm q)).comp hInvInj
  have hGAt : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, E4) ∞ (f ∘ chi.symm) q :=
    hf.contMDiffAt.comp q hInvAt
  refine ⟨hGAt.contDiffAt, ?_⟩
  intro v w hvw
  have hpre :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm w := by
    apply hGInj
    rw [mfderiv_eq_fderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((f ∘ chi.symm) q)).symm hvw
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm.injective hpre

/-- Choose the ordinary annulus structure ONCE from the existing actual immersion theorem,
then return that same cAI together with the literal-coordinate chart and its actual lift to
SAME Sigma. The native F hypotheses are fields already supplied by
`Task0304OriginalSliceActualOriginalFH1PhysicalCharts.original_slice_actual_original_f_h1_physical_charts`.
No hparam, orientation or signed-Jacobian premise is requested. -/
theorem actual_annulus_literal_chart_on_same_physical_sigma
    (K : Set E4)
    [ChartedSpace Plane (ULift.{u} ↥K)]
    [IsManifold (𝓡 2) ∞ (ULift.{u} ↥K)]
    (hAtlas : ∀ d ∈ atlas Plane (ULift.{u} ↥K), ∀ q ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (d.symm z).down.val) q ∧
        Injective (fderiv ℝ (fun z : Plane => (d.symm z).down.val) q))
    (F : ActualAnnulus → E4)
    (hF : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F)
    (hFImm : ∀ p : ActualAnnulus,
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p))
    (hmem : ∀ p : ↥ActualAnnulusInterior, F p.val ∈ K)
    (hopen : IsOpenEmbedding
      (fun p : ↥ActualAnnulusInterior => (⟨F p.val, hmem p⟩ : ↥K))) :
    ∃ hAIOpen : IsOpen ActualAnnulusInterior,
      letI : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
          ↥ActualAnnulusInterior :=
        (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
      ∃ cAI : ChartedSpace Plane ↥ActualAnnulusInterior,
        letI : ChartedSpace Plane ↥ActualAnnulusInterior := cAI
        IsManifold (𝓡 2) ∞ ↥ActualAnnulusInterior ∧
        ∀ z0 : Circle,
          let E := extChartAt (𝓡 1) z0
          ∃ chiAI : OpenPartialHomeomorph ↥ActualAnnulusInterior Plane,
            chiAI.source = {p | p.val.1 ∈ E.source} ∧
            chiAI.target = seam_plane_to_native_model ⁻¹'
              (E.target ×ˢ Ioo (-1 : ℝ) 1) ∧
            (∀ p : ↥ActualAnnulusInterior,
              chiAI p = seam_plane_to_native_model.symm (E p.val.1, p.val.2.val)) ∧
            (∀ q ∈ chiAI.target,
              ContDiffAt ℝ ∞ (fun z : Plane => F (chiAI.symm z).val) q ∧
                Injective (fderiv ℝ (fun z : Plane => F (chiAI.symm z).val) q)) ∧
            (∀ p : ↥ActualAnnulusInterior, p.val.1 = z0 →
              ∀ q : ↥ActualAnnulusInterior,
                (chartAt Plane p) q = chiAI q + EuclideanSpace.single 1 1) ∧
            ∃ chiSigma : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
              chiSigma.target = chiAI.target ∧
              (∀ z : Plane, (chiSigma.symm z).down.val = F (chiAI.symm z).val) ∧
              (∀ p : ↥ActualAnnulusInterior, p ∈ chiAI.source →
                (ULift.up (⟨F p.val, hmem p⟩ : ↥K) : ULift.{u} ↥K) ∈ chiSigma.source ∧
                chiSigma (ULift.up (⟨F p.val, hmem p⟩ : ↥K) : ULift.{u} ↥K) = chiAI p) ∧
              chiSigma ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  obtain ⟨hAIOpen, hrest⟩ := annulus_interior_ordinary_immersion F hF hFImm
  letI : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      ↥ActualAnnulusInterior :=
    (⟨ActualAnnulusInterior, hAIOpen⟩ : TopologicalSpace.Opens ActualAnnulus).instChartedSpace
  obtain ⟨cAI, hNativeM, hInterior, hM, hNativeToOrdinary, hOrdinaryToNative,
    hChart, hFOrdinary, hFOrdinaryImm⟩ := hrest
  letI : ChartedSpace Plane ↥ActualAnnulusInterior := cAI
  letI : IsManifold (𝓡 2) ∞ ↥ActualAnnulusInterior := hM
  refine ⟨hAIOpen, cAI, hM, ?_⟩
  intro z0
  obtain ⟨chiAI, hs, ht, hf, hi, hforward, hback, hshift, htranslation⟩ :=
    actual_annulus_chart_with_literal_real_coordinate_smooth hAIOpen cAI
      hOrdinaryToNative hNativeToOrdinary hChart z0
  have hparam := actual_annulus_parameter_good
    (fun p : ↥ActualAnnulusInterior => F p.val) hFOrdinary hFOrdinaryImm
    chiAI hforward hback
  let p0 : ↥ActualAnnulusInterior :=
    ⟨(z0, ⟨0, by constructor <;> norm_num⟩), by constructor <;> norm_num⟩
  obtain ⟨chiSigma, htarget, hinverse, hcoords, hmax⟩ :=
    given_parameter_chart_on_same_physical_sigma_maximal
      ↥ActualAnnulusInterior K hAtlas (fun p : ↥ActualAnnulusInterior => F p.val)
      hmem hopen chiAI hparam p0
  exact ⟨chiAI, hs, ht, hf, hparam, hshift,
    chiSigma, htarget, hinverse, hcoords, hmax⟩

end KnotHolonomy.ProofExecution20261021.Task0304AnnulusPhysicalControlledChart

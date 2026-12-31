import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionNativeImmersions
import KnotHolonomy.ProofExecution20261113.PositiveTopFormGluing
import KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients
import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedManifolds
import Mathlib.Geometry.Manifold.PartitionOfUnity

/- B108 unverified source-orientation draft. The actual signed cover, local
   forms, partition, B104 gluing and original boundary-frame positivity are
   drafted. No declaration here is a PASS. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxErrors 20
open Set Function Filter Bundle Manifold Module Topology IsManifold
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionSourceOrientation

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:BEGIN:NOT_PASS"; e.flush

/-- Actual source-plane inclusion; this does not construct an orientation. -/
private theorem source_inclusion_immersion {K : Representative} (d : ImmersedDisk K) :
    IsImmersionOfComplement Unit (𝓡∂ 2) 𝓘(ℝ, E2) ∞
      (Subtype.val : PuncturedSource d → E2) :=
  puncturedSource_inclusion_immersion d

private theorem source_inclusion_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (Subtype.val : PuncturedSource d → E2) :=
  puncturedSource_inclusion_smooth d

/-- The compact side retains the original signed seam time. -/
private theorem compact_seam_time_value {K : Representative} (d : ImmersedDisk K)
    (t : Completion.SeamTime d) (ht : (t : ℝ) ≤ 0) :
    ((Completion.compactSeamTime d t ht : CollarTime (globalCollarWidth d)) : ℝ) = -(t : ℝ) := rfl

/-- Every entry of a smooth two-dimensional transition Jacobian is smooth.
    Its determinant is assembled from these four entries below. -/
private theorem smooth_transition_entry (f : E2 → E2) (U : Set E2)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i j : Fin 2) :
    ContDiffOn ℝ ∞
      (fun x => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : E2 →L[ℝ] ℝ)
        ((fderiv ℝ f x) (EuclideanSpace.basisFun (Fin 2) ℝ j))) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (hd.clm_apply contDiffOn_const)

private theorem smooth_transition_jacobian (f : E2 → E2) (U : Set E2)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ)
          ((fderiv ℝ f x) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ)
          ((fderiv ℝ f x) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) -
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ)
          ((fderiv ℝ f x) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) *
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ)
          ((fderiv ℝ f x) (EuclideanSpace.basisFun (Fin 2) ℝ 0))) U := by
  exact ((smooth_transition_entry f U hU hf 0 0).mul
    (smooth_transition_entry f U hU hf 1 1)).sub
      ((smooth_transition_entry f U hU hf 0 1).mul
        (smooth_transition_entry f U hU hf 1 0))

private theorem smooth_transition_det (f : E2 → E2) (U : Set E2)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x =>
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i))) U := by
  simpa only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.proj_apply] using
      smooth_transition_jacobian f U hU hf

/-- The literal ordered E2 determinant, bundled with its continuity proof.
    This is a local algebraic ingredient, not the global surface form. -/
private def orderedE2Form : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine { b.det with cont := ?_ }
  change Continuous (fun v : Fin 2 → E2 => b.det v)
  rw [show (⇑b.det : (Fin 2 → E2) → ℝ) =
      (fun v => Matrix.det (b.toMatrix v)) by
    funext v
    exact b.det_apply v]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simpa only [Basis.toMatrix_apply, Basis.coord_apply, Function.comp_def] using
    ((b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))

private theorem orderedE2Form_apply (v : Fin 2 → E2) :
    orderedE2Form v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:ORDERED_E2:NOT_PASS"; e.flush

/-- The exact original ordered-plane form pulled back to each core tangent fibre.
    This is defined even at boundary points, using the original `mvfderiv`. -/
private def sourceCoreForm {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) :
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡∂ 2) p) ℝ (Fin 2) :=
  orderedE2Form.compContinuousLinearMap
    (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p)

private theorem sourceCoreForm_positive {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p)
    (hv : Completion.PositiveSourceFrame d p v) :
    0 < sourceCoreForm d p v := by
  simpa [sourceCoreForm, orderedE2Form_apply, Completion.PositiveSourceFrame,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using hv

/-- Same-dimensional original inclusion has injective vector-valued derivative,
    including at boundary points, by the actual immersion parent. -/
private theorem source_inclusion_mvfderiv_injective {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) :
    Function.Injective (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p) := by
  have h := (source_inclusion_immersion d).mfderiv_injective (by simp) p
  change Function.Injective ((NormedSpace.fromTangentSpace (p : E2)).toContinuousLinearMap ∘L
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (Subtype.val : PuncturedSource d → E2) p))
  exact (NormedSpace.fromTangentSpace (p : E2)).injective.comp h

private theorem source_inclusion_mvfderiv_surjective {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) :
    Function.Surjective (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p) := by
  apply LinearMap.injective_iff_surjective.mp
  exact source_inclusion_mvfderiv_injective d p

/-- An original positive frame exists at every source point, including the boundary. -/
private theorem source_positive_frame_exists {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) :
    ∃ v : Fin 2 → TangentSpace (𝓡∂ 2) p, Completion.PositiveSourceFrame d p v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f := mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p
  have hf := source_inclusion_mvfderiv_surjective d p
  choose v hv using fun i : Fin 2 => hf (b i)
  refine ⟨v, ?_⟩
  change 0 < b.det (fun i => f (v i))
  have heq : (fun i => f (v i)) = b := funext hv
  rw [heq, b.det_self]
  norm_num

private theorem sourceCoreForm_nonzero {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) : sourceCoreForm d p ≠ 0 := by
  obtain ⟨v, hv⟩ := source_positive_frame_exists d p
  have hp := sourceCoreForm_positive d p v hv
  intro hz
  have : sourceCoreForm d p v = 0 := by rw [hz]; rfl
  linarith

/-- B97 is the actual selected-atlas immersion at every original core
    point, including its boundary; no new orientation assumption is used. -/
private theorem surfaceCore_mfderiv_injective {K : Representative}
    (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ p : PuncturedSource d,
      Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro p
  exact (CompletionNativeImmersions.surfaceCore_immersion d).mfderiv_injective (by simp) p

private theorem surfaceCore_mfderiv_bijective {K : Representative}
    (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ p : PuncturedSource d,
      Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro p
  have hi := surfaceCore_mfderiv_injective d p
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- Actual B97 core tangent equivalence, with no boundary exclusion. -/
private def surfaceCoreTangentEquiv {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    TangentSpace (𝓡∂ 2) p ≃L[ℝ] TangentSpace (𝓡 2) (Completion.surfaceCore d p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let L := mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
  exact (LinearEquiv.ofBijective L.toLinearMap (surfaceCore_mfderiv_bijective d p)).toContinuousLinearEquiv

/-- Original source-plane form transported to the actual completed tangent
    fibre at each core point. This is not yet a global form on the quotient. -/
private def transportedCoreForm {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) (Completion.surfaceCore d p)) ℝ (Fin 2) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (sourceCoreForm d p).compContinuousLinearMap (surfaceCoreTangentEquiv d p).symm.toContinuousLinearMap

private theorem transportedCoreForm_positive {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      Completion.PositiveSourceFrame d p v →
      0 < transportedCoreForm d p
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro p v hv
  have heq : (fun i => (surfaceCoreTangentEquiv d p).symm
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i))) = v := by
    funext i
    exact (surfaceCoreTangentEquiv d p).symm_apply_apply (v i)
  change 0 < sourceCoreForm d p (fun i => (surfaceCoreTangentEquiv d p).symm
    (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)))
  rw [heq]
  exact sourceCoreForm_positive d p v hv

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:CORE_FORM:NOT_PASS"; e.flush

open KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting

section OriginalInteriorPlane
variable {K : Representative} (d : ImmersedDisk K)
private local instance interiorSourceCharts : ChartedSpace (Model 2) (InteriorCarrier 2 (PuncturedSource d)) :=
  (interiorAtlasData 2 (PuncturedSource d)).charts
private local instance interiorSourceManifold : IsManifold (𝓡 2) ∞ (InteriorCarrier 2 (PuncturedSource d)) :=
  (interiorAtlasData 2 (PuncturedSource d)).manifold

/-- The actual B78 source interior included in the original ordered plane. -/
private def interiorSourcePlane (p : InteriorCarrier 2 (PuncturedSource d)) : E2 :=
  (p : PuncturedSource d)

private theorem interiorSourcePlane_smooth :
    ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (interiorSourcePlane d) := by
  exact (source_inclusion_smooth d).comp (interiorAtlasData 2 (PuncturedSource d)).inclusion_smooth

private theorem interiorSourcePlane_mvfderiv_injective (p : InteriorCarrier 2 (PuncturedSource d)) :
    Function.Injective (mvfderiv (𝓡 2) (interiorSourcePlane d) p) := by
  have hsrc := source_inclusion_mvfderiv_injective d (p : PuncturedSource d)
  have hchain : mvfderiv (𝓡 2) (interiorSourcePlane d) p =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (p : PuncturedSource d)).comp
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun q : InteriorCarrier 2 (PuncturedSource d) => (q : PuncturedSource d)) p) := by
    simpa only [interiorSourcePlane, Function.comp_def] using!
      (mvfderiv_comp p ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((interiorAtlasData 2 (PuncturedSource d)).inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)))
  rw [hchain, (interiorAtlasData 2 (PuncturedSource d)).inclusion_mfderiv p]
  intro u v huv
  apply hsrc
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using! huv

/-- Ordered-plane Jacobian in one fixed actual B78 interior chart. -/
private def interiorPlaneCoefficient (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => fderiv ℝ (interiorSourcePlane d ∘ (extChartAt (𝓡 2) c).symm) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))

private theorem interiorPlaneCoefficient_smooth (c : InteriorCarrier 2 (PuncturedSource d)) :
    ContDiffOn ℝ ∞ (interiorPlaneCoefficient d c) (extChartAt (𝓡 2) c).target := by
  have hinv : ContMDiffOn 𝓘(ℝ, E2) (𝓡 2) ∞ (extChartAt (𝓡 2) c).symm
      (extChartAt (𝓡 2) c).target := contMDiffOn_extChartAt_symm c
  have hplane : ContDiffOn ℝ ∞ (interiorSourcePlane d ∘ (extChartAt (𝓡 2) c).symm)
      (extChartAt (𝓡 2) c).target :=
    ((interiorSourcePlane_smooth d).comp_contMDiffOn hinv).contDiffOn
  exact smooth_transition_det _ _ (isOpen_extChartAt_target c) hplane

private theorem interiorPlaneCoefficient_ne_zero (c : InteriorCarrier 2 (PuncturedSource d))
    (x : E2) (hx : x ∈ (extChartAt (𝓡 2) c).target) : interiorPlaneCoefficient d c x ≠ 0 := by
  let e := extChartAt (𝓡 2) c
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 2) hx).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, E2) (𝓡 2) e.symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, e] using hinv0
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) c).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp := interiorSourcePlane_mvfderiv_injective d (e.symm x)
  have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, E2) (interiorSourcePlane d ∘ e.symm) x) := by
    rw [mvfderiv_comp x ((interiorSourcePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)) hmd]
    exact hp.comp hinv
  have hf : Function.Injective (fderiv ℝ (interiorSourcePlane d ∘ e.symm) x) := by
    rw [mvfderiv_eq_fderiv] at hcomp
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
    apply hcomp
    simpa using huv
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change b.det ((fderiv ℝ (interiorSourcePlane d ∘ e.symm) x).toLinearMap ∘ b) ≠ 0
  rw [b.det_comp, b.det_self, mul_one]
  intro hz
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
  exact hz (LinearMap.ker_eq_bot.mpr hf)

end OriginalInteriorPlane

/-- The fibrewise scalar positivity step for an active locally finite partition.
    The geometric work is to supply the positive values of each active local form. -/
private theorem positive_weighted_finsum {ι : Type} (ρ a : ι → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hfin : HasFiniteSupport ρ)
    (ha : ∀ i, ρ i ≠ 0 → 0 < a i) (hex : ∃ i, 0 < ρ i) :
    0 < ∑ᶠ i, ρ i * a i := by
  have hf : HasFiniteSupport (fun i => ρ i * a i) := by
    apply hfin.subset
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hz
    exact hi (by simp [hz])
  apply finsum_pos
  · intro i
    by_cases h : ρ i = 0
    · simp [h]
    · exact mul_nonneg (hρ i) (le_of_lt (ha i h))
  · obtain ⟨i, hi⟩ := hex
    exact ⟨i, mul_pos hi (ha i (ne_of_gt hi))⟩
  · exact hf

open KnotHolonomy.ProofExecution20261113.InteriorManifoldCharting
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
open KnotHolonomy.ProofExecution20261113.CompletionSourceSmoothAtlas

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- A continuous nonzero scalar keeps its sign along each connected seam time
    interval. The actual scalar and continuity/nonzero facts remain to be supplied. -/
private theorem positive_on_seam_interval (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ t ∈ Icc a b, f t ≠ 0)
    (ha : 0 < f a) : ∀ t ∈ Icc a b, 0 < f t := by
  intro t ht
  by_contra h
  have htneg : f t < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn t ht)
  have hz : (0 : ℝ) ∈ Icc (f t) (f a) := ⟨le_of_lt htneg, le_of_lt ha⟩
  obtain ⟨x, hx, he⟩ := isPreconnected_Icc.intermediate_value ht ⟨le_rfl, hab⟩ hf hz
  exact hn x hx he

/-- One actual strictly negative seam time used uniformly along both collars. -/
private def referenceSeamTime {K : Representative} (d : ImmersedDisk K) :
    Completion.SeamTime d :=
  ⟨-(globalCollarWidth d) / 2, by
    change -(globalCollarWidth d) < -(globalCollarWidth d) / 2
    have hw := (globalCollarWidth_properties d).1
    linarith⟩

private theorem referenceSeamTime_negative {K : Representative} (d : ImmersedDisk K) :
    ((referenceSeamTime d : Completion.SeamTime d) : ℝ) < 0 := by
  change -(globalCollarWidth d) / 2 < 0
  have hw := (globalCollarWidth_properties d).1
  linarith

/-- Both reference-slice seam points are literally original core points. -/
private theorem outer_reference_seam_core {K : Representative} (d : ImmersedDisk K)
    (z : Circle) :
    Completion.outerSurfaceSeam d (z, referenceSeamTime d) =
      Completion.surfaceCore d
        (restrictedOuterSourceCollar d
          (z, Completion.compactSeamTime d (referenceSeamTime d)
            (le_of_lt (referenceSeamTime_negative d)))) := by
  simp [Completion.outerSurfaceSeam, le_of_lt (referenceSeamTime_negative d)]

private theorem inner_reference_seam_core {K : Representative} (d : ImmersedDisk K)
    (z : Circle) :
    Completion.innerSurfaceSeam d (z, referenceSeamTime d) =
      Completion.surfaceCore d
        (restrictedInnerSourceCollar d
          (z, Completion.compactSeamTime d (referenceSeamTime d)
            (le_of_lt (referenceSeamTime_negative d)))) := by
  simp [Completion.innerSurfaceSeam, le_of_lt (referenceSeamTime_negative d)]

/-- On the whole strictly negative half, the literal seam is the original
    source collar followed by core. This identifies the function that must
    be differentiated for the N2 transport. -/
private theorem outer_negative_seam_core {K : Representative} (d : ImmersedDisk K)
    (z : Circle) (t : Completion.SeamTime d) (ht : (t : ℝ) < 0) :
    Completion.outerSurfaceSeam d (z, t) =
      Completion.surfaceCore d
        (restrictedOuterSourceCollar d
          (z, Completion.compactSeamTime d t (le_of_lt ht))) := by
  simp [Completion.outerSurfaceSeam, le_of_lt ht]

private theorem inner_negative_seam_core {K : Representative} (d : ImmersedDisk K)
    (z : Circle) (t : Completion.SeamTime d) (ht : (t : ℝ) < 0) :
    Completion.innerSurfaceSeam d (z, t) =
      Completion.surfaceCore d
        (restrictedInnerSourceCollar d
          (z, Completion.compactSeamTime d t (le_of_lt ht))) := by
  simp [Completion.innerSurfaceSeam, le_of_lt ht]

private theorem native_seam_chart_apply {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) :
    chartAt (ModelProd (Model 1) ℝ) p q =
      (chartAt (Model 1) p.1 q.1, (q.2 : ℝ)) := by
  rw [prodChartedSpace_chartAt, TopologicalSpace.Opens.chartAt_eq]
  rfl

private theorem native_seam_chart_independent_of_centre_time {K : Representative}
    (d : ImmersedDisk K) (a : Circle) (s t : Completion.SeamTime d)
    (q : Circle × Completion.SeamTime d) :
    chartAt (ModelProd (Model 1) ℝ) (a, s) q =
      chartAt (ModelProd (Model 1) ℝ) (a, t) q := by
  rw [native_seam_chart_apply d, native_seam_chart_apply d]

/-- On the actual product-chart target the native transition is the angular
transition paired with identity in signed time. -/
private theorem native_seam_transition_formula {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) (x : Model 1 × ℝ)
    (hx : x ∈ (chartAt (ModelProd (Model 1) ℝ) p).target) :
    chartAt (ModelProd (Model 1) ℝ) q
        ((chartAt (ModelProd (Model 1) ℝ) p).symm x) =
      (chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm x.1), x.2) := by
  let z := (chartAt (ModelProd (Model 1) ℝ) p).symm x
  have hz : z ∈ (chartAt (ModelProd (Model 1) ℝ) p).source :=
    (chartAt (ModelProd (Model 1) ℝ) p).map_target hx
  have hsource : z.1 ∈ (chartAt (Model 1) p.1).source := by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source] at hz
    exact hz.1
  have heq : chartAt (ModelProd (Model 1) ℝ) p z = x :=
    (chartAt (ModelProd (Model 1) ℝ) p).right_inv hx
  rw [native_seam_chart_apply d] at heq
  have hangular : chartAt (Model 1) p.1 z.1 = x.1 := congrArg Prod.fst heq
  have htime : (z.2 : ℝ) = x.2 := congrArg Prod.snd heq
  have hinv : (chartAt (Model 1) p.1).symm x.1 = z.1 := by
    rw [← hangular]
    exact (chartAt (Model 1) p.1).left_inv hsource
  change chartAt (ModelProd (Model 1) ℝ) q z = _
  rw [native_seam_chart_apply d, hinv, htime]

/-- The actual B89 ordered product-to-Model-2 equivalence conjugates the
block angular/time derivative without changing its determinant. -/
private theorem b89_conjugated_angular_det (L : Model 1 →L[ℝ] Model 1) :
    LinearMap.det
      (CompletionSourceSmoothAtlas.productToModel2.toLinearEquiv.toLinearMap ∘ₗ
        (L.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
        CompletionSourceSmoothAtlas.productToModel2.toLinearEquiv.symm.toLinearMap) =
      LinearMap.det L.toLinearMap := by
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- Two top forms on the actual two-dimensional model which are positive
    on the same frame differ by a positive scalar. -/
private theorem topForms_positive_proportional
    (α β : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2)) (v : Fin 2 → E2)
    (hα : 0 < α v) (hβ : 0 < β v) :
    ∃ c : ℝ, 0 < c ∧ α = c • β := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hαw (w : Fin 2 → E2) : α w = α b * b.det w := by
    have h := congrArg (fun g : AlternatingMap ℝ E2 ℝ (Fin 2) => g w)
      (α.toAlternatingMap.eq_smul_basis_det b)
    simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.smul_apply, smul_eq_mul] using h
  have hβw (w : Fin 2 → E2) : β w = β b * b.det w := by
    have h := congrArg (fun g : AlternatingMap ℝ E2 ℝ (Fin 2) => g w)
      (β.toAlternatingMap.eq_smul_basis_det b)
    simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.smul_apply, smul_eq_mul] using h
  refine ⟨α v / β v, div_pos hα hβ, ?_⟩
  ext w
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hαw w, hβw w, hαw v, hβw v]
  have hb : β b * b.det v ≠ 0 := by simpa [hβw v] using ne_of_gt hβ
  have hb0 : β b ≠ 0 := (mul_ne_zero_iff.mp hb).1
  have hv0 : b.det v ≠ 0 := (mul_ne_zero_iff.mp hb).2
  field_simp [hb0, hv0] <;> ring

/-- The sign of a source-plane Jacobian converts the literal original
    ordered-plane frame positivity into signed chart-frame positivity. -/
private theorem signed_det_pullback_positive (L : E2 →ₗ[ℝ] E2)
    (v : Fin 2 → E2) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1)
    (hjac : 0 < sgn * LinearMap.det L)
    (hframe : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (L ∘ v)) :
    0 < sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := by
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp] at hframe
  rcases hs with h | h <;> rw [h] at hjac ⊢ <;> norm_num at hjac ⊢ <;> nlinarith

/-- The sign selected from the same original coefficient makes the
    transition between two signed charts positive. -/
private theorem selected_sign_transition_positive
    (c₁ c₂ δ s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h₁ : 0 < s₁ * c₁) (h₂ : 0 < s₂ * c₂) (htransition : c₁ = c₂ * δ) :
    0 < (s₁ / s₂) * δ := by
  subst c₁
  rcases hs₁ with h₁' | h₁' <;> rcases hs₂ with h₂' | h₂' <;>
    simp [h₁', h₂'] at h₁ h₂ ⊢ <;> nlinarith

/-- Chain rule for the actual ordered product-basis coefficient under a
    product-coordinate transition. -/
private theorem product_coordinate_det_comp
    (g : (Model 1 × ℝ) → E2) (h : (Model 1 × ℝ) → (Model 1 × ℝ))
    (x : Model 1 × ℝ) (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderiv ℝ (g ∘ h) x (productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderiv ℝ g (h x) (productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))) *
    LinearMap.det (productToModel2.toLinearEquiv.toLinearMap ∘ₗ
      (fderiv ℝ h x).toLinearMap ∘ₗ productToModel2.symm.toLinearEquiv.toLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : E2 →ₗ[ℝ] E2 := (fderiv ℝ g (h x)).toLinearMap ∘ₗ productToModel2.symm.toLinearEquiv.toLinearMap
  let H : E2 →ₗ[ℝ] E2 := productToModel2.toLinearEquiv.toLinearMap ∘ₗ
    (fderiv ℝ h x).toLinearMap ∘ₗ productToModel2.symm.toLinearEquiv.toLinearMap
  have hchain : (fderiv ℝ (g ∘ h) x).toLinearMap ∘ₗ productToModel2.symm.toLinearEquiv.toLinearMap = L ∘ₗ H := by
    rw [fderiv_comp x hg hh]
    ext v
    simp [L, H]
  change b.det (((fderiv ℝ (g ∘ h) x).toLinearMap ∘ₗ
    productToModel2.symm.toLinearEquiv.toLinearMap) ∘ b) = b.det (L ∘ b) * LinearMap.det H
  rw [hchain, b.det_comp, b.det_comp, b.det_self, mul_one, mul_one, LinearMap.det_comp]

/-- The determinant of the actual B89 productToModel2-conjugated angular
    transition is independent of the signed time coordinate. -/
private theorem conjugated_product_transition_det (f : Model 1 → Model 1) (u : Model 1) (t : ℝ)
    (hf : DifferentiableAt ℝ f u) :
    LinearMap.det (fderiv ℝ (fun x : E2 =>
      productToModel2 (f (productToModel2.symm x).1, (productToModel2.symm x).2))
        (productToModel2 (u, t))).toLinearMap = LinearMap.det (fderiv ℝ f u).toLinearMap := by
  have hprod := HasFDerivAt.prodMap (p := (u, t)) hf.hasFDerivAt (hasFDerivAt_id t)
  have hprod' : HasFDerivAt (Prod.map f id)
      ((fderiv ℝ f u).prodMap (ContinuousLinearMap.id ℝ ℝ))
      (productToModel2.symm (productToModel2 (u, t))) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hprod
  have hinner := hprod'.comp (productToModel2 (u, t)) productToModel2.symm.toContinuousLinearMap.hasFDerivAt
  have hfull := productToModel2.toContinuousLinearMap.hasFDerivAt.comp (productToModel2 (u, t)) hinner
  have hderiv : fderiv ℝ (fun x : E2 =>
      productToModel2 (f (productToModel2.symm x).1, (productToModel2.symm x).2))
        (productToModel2 (u, t)) =
      productToModel2.toContinuousLinearMap.comp
        (((fderiv ℝ f u).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
          productToModel2.symm.toContinuousLinearMap) := by
    simpa only [Function.comp_def, Prod.map, id_eq] using! hfull.fderiv
  rw [hderiv]
  change LinearMap.det (productToModel2.toLinearEquiv.toLinearMap ∘ₗ
    ((fderiv ℝ f u).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
      productToModel2.symm.toLinearEquiv.toLinearMap) = _
  exact b89_conjugated_angular_det (fderiv ℝ f u)

/-- A positive ratio of evaluations on any nonzero-evaluated frame fixes
    the positive ray of two two-dimensional top forms. -/
private theorem topForms_positive_ratio_on_frame
    (α β : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2)) (v : Fin 2 → E2)
    (r : ℝ) (hr : 0 < r) (hαne : α v ≠ 0) (heq : α v = r * β v) :
    ∃ c : ℝ, 0 < c ∧ α = c • β := by
  by_cases hα : 0 < α v
  · have hβ : 0 < β v := by nlinarith
    exact topForms_positive_proportional α β v hα hβ
  · have hαneg : α v < 0 := lt_of_le_of_ne (le_of_not_gt hα) hαne
    have hβneg : β v < 0 := by nlinarith
    let w := Function.update v 0 (-(v 0))
    have hαw : α w = -(α v) := by
      simpa only [w, Function.update_eq_self, ContinuousAlternatingMap.coe_toAlternatingMap] using
        (α.toAlternatingMap.map_update_neg (v' := v) 0 (v 0))
    have hβw : β w = -(β v) := by
      simpa only [w, Function.update_eq_self, ContinuousAlternatingMap.coe_toAlternatingMap] using
        (β.toAlternatingMap.map_update_neg (v' := v) 0 (v 0))
    exact topForms_positive_proportional α β w (by linarith) (by linarith)

/-- Positive product of two top-form evaluations on a single frame
    certifies equality of their positive rays, including when both are negative. -/
private theorem topForms_positive_product_on_frame
    (α β : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2)) (v : Fin 2 → E2)
    (h : 0 < α v * β v) : ∃ c : ℝ, 0 < c ∧ α = c • β := by
  have hαne : α v ≠ 0 := by intro hz; simp [hz] at h
  have hβne : β v ≠ 0 := by intro hz; simp [hz] at h
  have hr : 0 < α v / β v := by
    rcases (mul_pos_iff.mp h) with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · exact div_pos hα hβ
    · exact div_pos_of_neg_of_neg hα hβ
  apply topForms_positive_ratio_on_frame α β v (α v / β v) hr hαne
  exact (div_mul_cancel₀ (α v) hβne).symm

/-- A nonzero continuous reference-slice coefficient determines a locally
    constant sign. The reference coefficient itself is not yet supplied. -/
private theorem positive_sign_neighborhood {X : Type} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (x : X) (hx : f x ≠ 0) :
    ∃ (U : Set X) (sgn : ℝ), IsOpen U ∧ x ∈ U ∧
      (sgn = 1 ∨ sgn = -1) ∧ ∀ y ∈ U, 0 < sgn * f y := by
  by_cases hp : 0 < f x
  · refine ⟨f ⁻¹' Ioi 0, 1, isOpen_Ioi.preimage hf, hp, Or.inl rfl, ?_⟩
    intro y hy
    simpa using hy
  · have hn : f x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    refine ⟨f ⁻¹' Iio 0, -1, isOpen_Iio.preimage hf, hn, Or.inr rfl, ?_⟩
    intro y hy
    simp only [neg_one_mul]
    exact neg_pos.mpr hy

open KnotHolonomy.ProofExecution20261113.CompletionSourceCollarDiffeomorphisms

open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology

section NegativeSeamTransport
variable {K : Representative} (d : ImmersedDisk K)

/-- Exact quotient normal form, specialized to a core/end comparison. -/
private theorem core_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x : M) (p : A × Completion.EndTime) :
    Completion.core A x = Completion.endMap A p ↔
      x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · cases h
    · rcases h with ⟨a, ha, hp⟩
      have hx : x = a.val := Sum.inl.inj ha
      have hp' : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
      subst p
      exact ⟨hx, rfl⟩
    · rcases h with ⟨a, ha, _⟩; cases ha
  · rintro ⟨hx, ht⟩
    rcases p with ⟨a, t⟩
    dsimp at hx ht
    subst x; subst t
    exact Completion.core_eq_end_zero A a

private theorem outer_source_collar_boundary_iff_zero
    (p : Circle × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 2).IsBoundaryPoint (restrictedOuterSourceCollar d p) ↔ (p.2 : ℝ) = 0 := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_outer_collar d p
  have hb : restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalOuterCollar d (K p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedOuterSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedOuterSourceCollar d p) ∈ Completion.AmbientBoundary d ↔ _
    rw [hcollar]
  change restrictedOuterSourceCollar d p ∈ Completion.SourceBoundary d ↔ _
  rw [hb]
  change (𝓡∂ 4).IsBoundaryPoint (globalOuterCollar d (K p.1, p.2)) ↔ (p.2 : ℝ) = 0
  exact globalOuterCollar_boundary_iff_zero d (K p.1, p.2)

private theorem inner_source_collar_boundary_iff_zero
    (p : Circle × CollarTime (globalCollarWidth d)) :
    (𝓡∂ 2).IsBoundaryPoint (restrictedInnerSourceCollar d p) ↔ (p.2 : ℝ) = 0 := by
  have hpre := globalProperTransform_boundary_preimage d
  have hcollar := globalProperTransform_inner_collar d p
  have hb : restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔
      globalInnerCollar d (unknotRepresentative p.1, p.2) ∈ Completion.AmbientBoundary d := by
    change restrictedInnerSourceCollar d p ∈ (𝓡∂ 2).boundary (PuncturedSource d) ↔ _
    rw [← hpre]
    change globalProperTransform d (restrictedInnerSourceCollar d p) ∈ Completion.AmbientBoundary d ↔ _
    rw [hcollar]
  change restrictedInnerSourceCollar d p ∈ Completion.SourceBoundary d ↔ _
  rw [hb]
  change (𝓡∂ 4).IsBoundaryPoint (globalInnerCollar d (unknotRepresentative p.1, p.2)) ↔ (p.2 : ℝ) = 0
  exact globalInnerCollar_boundary_iff_zero d (unknotRepresentative p.1, p.2)


private theorem end_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x y : A × Completion.EndTime) :
    Completion.endMap A x = Completion.endMap A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inr.inj h
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
  · rintro rfl; rfl
/-- Both literal source collar images are disjoint by the original collar squares. -/
private theorem source_collar_ranges_disjoint :
    Disjoint (range (restrictedOuterSourceCollar d)) (range (restrictedInnerSourceCollar d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have he := congrArg (globalProperTransform d) hb
  rw [globalProperTransform_inner_collar, globalProperTransform_outer_collar] at he
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(K a.1, a.2), rfl⟩ ⟨(unknotRepresentative b.1, b.2), he⟩


/-- Opposite signed seam images are disjoint, including the two zero slices. -/
private theorem seam_ranges_disjoint :
    Disjoint (range (Completion.outerSurfaceSeam d)) (range (Completion.innerSurfaceSeam d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  by_cases ha : (a.2 : ℝ) ≤ 0
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      have he := ((completion_core_embeddings d).2.1.injective hab)
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, Completion.compactSeamTime d a.2 ha), rfl⟩
        ⟨(b.1, Completion.compactSeamTime d b.2 hb), he⟩
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
        (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.core (Completion.SourceBoundary d)
          (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ha)) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab.symm |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge hb)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      change Completion.core (Completion.SourceBoundary d)
          (restrictedInnerSourceCollar d (b.1, Completion.compactSeamTime d b.2 hb)) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge ha)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have he := (end_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab
      have hs := congrArg (fun p : Completion.SourceBoundary d × Completion.EndTime => p.1.val) he
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, globalCollarTimeZero d), restrictedOuterSourceCollar_zero d a.1⟩
        ⟨(b.1, globalCollarTimeZero d), by
          simpa [Completion.outerSourceBoundary, Completion.innerSourceBoundary,
            restrictedInnerSourceCollar_zero] using hs⟩

/-- The only core-interior / seam overlaps occur at strictly negative time. -/
private theorem outer_core_overlap_negative
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.outerSurfaceSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
        (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [surfaceInteriorMap, Completion.outerSurfaceSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).2.1.injective he
    have hn : ¬(𝓡∂ 2).IsBoundaryPoint u.val :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, outer_source_collar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.SourceBoundary d) u.val =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [surfaceInteriorMap, Completion.outerSurfaceSeam, dif_neg ht,
        Completion.surfaceCore, Completion.outerSurfaceEnd, Completion.surfaceEnd] using h
    have htzero := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

private theorem inner_core_overlap_negative
    (u : InteriorCarrier 2 (PuncturedSource d)) (a : Circle × Completion.SeamTime d)
    (h : surfaceInteriorMap d u = Completion.innerSurfaceSeam d a) : (a.2 : ℝ) < 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have he : Completion.surfaceCore d u.val = Completion.surfaceCore d
        (restrictedInnerSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [surfaceInteriorMap, Completion.innerSurfaceSeam, dif_pos ht] using h
    have hv := (completion_core_embeddings d).2.1.injective he
    have hn : ¬(𝓡∂ 2).IsBoundaryPoint u.val :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint u.val).mp u.property
    have hz : (a.2 : ℝ) ≠ 0 := by
      intro hzero
      apply hn
      rw [hv, inner_source_collar_boundary_iff_zero]
      simp [Completion.compactSeamTime, hzero]
    exact lt_of_le_of_ne ht hz
  · have he : Completion.core (Completion.SourceBoundary d) u.val =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [surfaceInteriorMap, Completion.innerSurfaceSeam, dif_neg ht,
        Completion.surfaceCore, Completion.innerSurfaceEnd, Completion.surfaceEnd] using h
    have htzero := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he |>.2
    have htzero' := congrArg Subtype.val htzero
    have : (a.2 : ℝ) = 0 := by simpa [Completion.endTimeZero] using htzero'
    exact False.elim (ht (le_of_eq this))

/-- Actual negative seam domain, with the original signed time unchanged. -/
private abbrev NegativeSeam := {a : Circle × Completion.SeamTime d // (a.2 : ℝ) < 0}

/-- The strict-negative locus is open in the actual whole signed seam. -/
private def negativeSeamOpen : TopologicalSpace.Opens (Circle × Completion.SeamTime d) :=
  ⟨{a | (a.2 : ℝ) < 0},
    (isOpen_Iio : IsOpen (Iio (0 : ℝ))).preimage
      (continuous_subtype_val.comp continuous_snd)⟩

private local instance negativeSeam_chartedSpace :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))

private local instance negativeSeam_manifold :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))
private def negativeCollarMap (a : NegativeSeam d) :
    Circle × CollarTime (globalCollarWidth d) :=
  (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property))

/-- Original width and signed time are retained in this smooth collar map. -/
private theorem negativeCollarMap_smooth :
    ContMDiff Completion.surfaceEndModel sourceCollarModel ∞ (negativeCollarMap d) := by
  have hsub : ContMDiff Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (fun a : NegativeSeam d => a.val) := by
    exact contMDiff_subtype_val (U := negativeSeamOpen d)
  have hs : ContMDiff Completion.surfaceEndModel (𝓡 1) ∞
      (fun a : NegativeSeam d => a.val.1) := hsub.fst
  have hv : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
      (fun a : NegativeSeam d => -(a.val.2 : ℝ)) := by
    have htime : ContMDiff Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun a : NegativeSeam d => (a.val.2 : ℝ)) :=
      (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp hsub.snd
    exact htime.neg
  have ht : ContMDiff Completion.surfaceEndModel (𝓡∂ 1) ∞
      (fun a : NegativeSeam d => Completion.compactSeamTime d a.val.2 (le_of_lt a.property)) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement
      (collarTime_value_isImmersionOfComplement (globalCollarWidth d))]
    constructor
    · apply continuous_induced_rng.mpr
      exact ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).neg)
    · exact hv
  exact hs.prodMk ht

private def outerNegativeCore (a : NegativeSeam d) : InteriorCarrier 2 (PuncturedSource d) :=
  ⟨restrictedOuterSourceCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [outer_source_collar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private def innerNegativeCore (a : NegativeSeam d) : InteriorCarrier 2 (PuncturedSource d) :=
  ⟨restrictedInnerSourceCollar d (a.val.1, Completion.compactSeamTime d a.val.2 (le_of_lt a.property)), by
    apply ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    rw [inner_source_collar_boundary_iff_zero]
    change -(a.val.2 : ℝ) ≠ 0
    exact neg_ne_zero.mpr (ne_of_lt a.property)⟩

private theorem outer_negative_core_val_smooth :
    ContMDiff Completion.surfaceEndModel (𝓡∂ 2) ∞
      (fun a : NegativeSeam d => (outerNegativeCore d a : PuncturedSource d)) := by
  exact (restrictedOuterSourceCollar_smooth d).comp (negativeCollarMap_smooth d)

private theorem inner_negative_core_val_smooth :
    ContMDiff Completion.surfaceEndModel (𝓡∂ 2) ∞
      (fun a : NegativeSeam d => (innerNegativeCore d a : PuncturedSource d)) := by
  exact (restrictedInnerSourceCollar_smooth d).comp (negativeCollarMap_smooth d)
private theorem outer_negative_identification (a : NegativeSeam d) :
    surfaceInteriorMap d (outerNegativeCore d a) = Completion.outerSurfaceSeam d a.val := by
  simp [surfaceInteriorMap, outerNegativeCore, Completion.outerSurfaceSeam, le_of_lt a.property]

private theorem inner_negative_identification (a : NegativeSeam d) :
    surfaceInteriorMap d (innerNegativeCore d a) = Completion.innerSurfaceSeam d a.val := by
  simp [surfaceInteriorMap, innerNegativeCore, Completion.innerSurfaceSeam, le_of_lt a.property]
/-- The original compact-side collar, including time zero, is exactly the
signed seam at the negated original collar time. -/
private def negativeTime (t : CollarTime (globalCollarWidth d)) : Completion.SeamTime d :=
  ⟨-(t : ℝ), by
    change -globalCollarWidth d < -(t : ℝ)
    linarith [t.property.2]⟩

/-- The negated original collar time is smooth even at its zero boundary. -/
private theorem negativeTime_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : CollarTime (globalCollarWidth d) =>
      (negativeTime d t : ℝ)) := by
  simpa [negativeTime] using (collarTime_value_smooth (globalCollarWidth d)).neg

private theorem negativeTime_subtype_smooth :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (negativeTime d) := by
  apply (ContMDiff.subtypeVal_comp_iff (Completion.seamTimeOpen d) _).mp
  simpa [Function.comp_def] using negativeTime_smooth d

private def collarToSeam (w : Circle × CollarTime (globalCollarWidth d)) :
    Circle × Completion.SeamTime d := (w.1, negativeTime d w.2)

private theorem collarToSeam_smooth :
    ContMDiff sourceCollarModel Completion.surfaceEndModel ∞ (collarToSeam d) := by
  have hs : ContMDiff sourceCollarModel (𝓡 1) ∞
      (fun w : Circle × CollarTime (globalCollarWidth d) => w.1) := contMDiff_fst
  have ht : ContMDiff sourceCollarModel 𝓘(ℝ, ℝ) ∞
      (fun w : Circle × CollarTime (globalCollarWidth d) => negativeTime d w.2) :=
    (negativeTime_subtype_smooth d).comp contMDiff_snd
  exact hs.prodMk ht

private def outerCollarSeamCoordinates (q : outerRestrictedSourceOpen d) :
    Circle × Completion.SeamTime d :=
  collarToSeam d ((outerRestrictedSourceHomeomorph d).symm q)

private def innerCollarSeamCoordinates (q : innerRestrictedSourceOpen d) :
    Circle × Completion.SeamTime d :=
  collarToSeam d ((innerRestrictedSourceHomeomorph d).symm q)

private theorem outerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 2) Completion.surfaceEndModel ∞ (outerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (outerRestrictedSource_inverse_smooth d)

private theorem innerCollarSeamCoordinates_smooth :
    ContMDiff (𝓡∂ 2) Completion.surfaceEndModel ∞ (innerCollarSeamCoordinates d) :=
  (collarToSeam_smooth d).comp (innerRestrictedSource_inverse_smooth d)

/-- The actual open negative-seam inclusion has injective tangent derivative.
    The local inverse is the open-subtype partial homeomorphism. -/
private theorem negativeSeam_subtype_mfderiv_injective (a : NegativeSeam d) :
    Function.Injective (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel
      (Subtype.val : NegativeSeam d → Circle × Completion.SeamTime d) a) := by
  let U := negativeSeamOpen d
  let e : OpenPartialHomeomorph (NegativeSeam d) (Circle × Completion.SeamTime d) :=
    U.openPartialHomeomorphSubtypeCoe ⟨a⟩
  have hsource : ∀ w : NegativeSeam d, w ∈ e.source := by
    intro w
    rw [show e.source = Set.univ by
      exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source _ _]
    exact Set.mem_univ w
  have hrestrict : (fun w : NegativeSeam d => e.symm (w : Circle × Completion.SeamTime d)) =
      (fun w : NegativeSeam d => w) := by
    funext w
    change e.symm (e w) = w
    exact e.left_inv (hsource w)
  have hinverse : ∀ w : NegativeSeam d,
      ContMDiffAt Completion.surfaceEndModel Completion.surfaceEndModel ∞
        e.symm (w : Circle × Completion.SeamTime d) := by
    intro w
    apply (contMDiffAt_subtype_iff (I := Completion.surfaceEndModel)
      (I' := Completion.surfaceEndModel) (n := ∞) (U := U) (f := e.symm) (x := w)).mp
    change ContMDiffAt Completion.surfaceEndModel Completion.surfaceEndModel ∞
      (fun w : NegativeSeam d => e.symm (w : Circle × Completion.SeamTime d)) w
    rw [hrestrict]
    exact contMDiffAt_id
  have he : e.MDifferentiable Completion.surfaceEndModel Completion.surfaceEndModel := by
    constructor
    · intro w hw
      change MDifferentiableWithinAt Completion.surfaceEndModel Completion.surfaceEndModel
        (Subtype.val : NegativeSeam d → Circle × Completion.SeamTime d) e.source w
      exact ((contMDiff_subtype_val (I := Completion.surfaceEndModel) (n := ∞)
        (U := U)).contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    · intro x hx
      have hxU : x ∈ (U : Set (Circle × Completion.SeamTime d)) := by
        simpa only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using! hx
      exact ((hinverse ⟨x, hxU⟩).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  change Function.Injective (mfderiv Completion.surfaceEndModel Completion.surfaceEndModel e a)
  exact he.mfderiv_injective (hsource a)

/-- The smooth reverse time map is an actual left inverse of the negative
    collar map after the open-subtype inclusion. -/
private theorem collarToSeam_negativeCollarMap (a : NegativeSeam d) :
    collarToSeam d (negativeCollarMap d a) = a.val := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [collarToSeam, negativeCollarMap, negativeTime, Completion.compactSeamTime]

/-- The literal negative-time collar map has injective manifold derivative,
    obtained from its smooth left inverse and open seam inclusion. -/
private theorem negativeCollarMap_mfderiv_injective (a : NegativeSeam d) :
    Function.Injective (mfderiv Completion.surfaceEndModel sourceCollarModel
      (negativeCollarMap d) a) := by
  have heq : (collarToSeam d ∘ negativeCollarMap d) =
      (Subtype.val : NegativeSeam d → Circle × Completion.SeamTime d) := by
    funext x
    exact collarToSeam_negativeCollarMap d x
  have hchain :
      mfderiv Completion.surfaceEndModel Completion.surfaceEndModel
          (Subtype.val : NegativeSeam d → Circle × Completion.SeamTime d) a =
        (mfderiv sourceCollarModel Completion.surfaceEndModel (collarToSeam d)
          (negativeCollarMap d a)).comp
          (mfderiv Completion.surfaceEndModel sourceCollarModel (negativeCollarMap d) a) := by
    rw [← heq]
    apply mfderiv_comp
    · exact (collarToSeam_smooth d).contMDiffAt.mdifferentiableAt (by simp)
    · exact (negativeCollarMap_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  intro u v huv
  apply negativeSeam_subtype_mfderiv_injective d a
  rw [hchain]
  exact congrArg (mfderiv sourceCollarModel Completion.surfaceEndModel (collarToSeam d)
    (negativeCollarMap d a)) huv

/-- The actual inclusion of an open subset of the given surface is smooth. -/
private theorem sourceOpen_subtype_val_mdifferentiableAt
    (U : TopologicalSpace.Opens (PuncturedSource d)) (v : U) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
      (Subtype.val : U → (PuncturedSource d)) v := by
  have h : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (Subtype.val : U → (PuncturedSource d)) v :=
    (contMDiff_subtype_val (I := (𝓡∂ 2)) (n := ∞) (U := U)).contMDiffAt
  exact h.mdifferentiableAt (by simp)

/-- The actual open-subset inclusion has injective manifold differential.
Its tangent spaces retain their actual subtype and surface basepoint tags. -/
private theorem sourceOpen_subtype_val_mfderiv_injective
    (U : TopologicalSpace.Opens (PuncturedSource d)) (v : U) :
    Function.Injective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (Subtype.val : U → (PuncturedSource d)) v) := by
  let e : OpenPartialHomeomorph U (PuncturedSource d) :=
    U.openPartialHomeomorphSubtypeCoe ⟨v⟩
  have hsource : ∀ w : U, w ∈ e.source := by
    intro w
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      Set.mem_univ]
  have hrestrict :
      (fun w : U => e.symm (w : (PuncturedSource d))) = (fun w : U => w) := by
    funext w
    change e.symm (e w) = w
    exact e.left_inv (hsource w)
  have hinverse : ∀ w : U,
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm (w : (PuncturedSource d)) := by
    intro w
    apply (contMDiffAt_subtype_iff (I := (𝓡∂ 2)) (I' := (𝓡∂ 2))
      (n := ∞) (U := U) (f := e.symm) (x := w)).mp
    change ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun w : U => e.symm (w : (PuncturedSource d))) w
    rw [hrestrict]
    exact contMDiffAt_id
  have he : e.MDifferentiable (𝓡∂ 2) (𝓡∂ 2) := by
    constructor
    · intro w hw
      change MDifferentiableWithinAt (𝓡∂ 2) (𝓡∂ 2)
        (Subtype.val : U → (PuncturedSource d)) e.source w
      exact (sourceOpen_subtype_val_mdifferentiableAt d U w).mdifferentiableWithinAt
    · intro x hx
      have hxU : x ∈ (U : Set (PuncturedSource d)) := by
        simpa only [e,
          TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using! hx
      exact ((hinverse ⟨x, hxU⟩).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  change Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e v)
  exact he.mfderiv_injective (hsource v)



/-- The actual original restricted collar differentials are injective,
    from the existing collar diffeomorphisms and open-source inclusions. -/
private theorem outerRestrictedCollar_mfderiv_injective
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Function.Injective (mfderiv sourceCollarModel (𝓡∂ 2)
      (restrictedOuterSourceCollar d) w) := by
  let D := outerRestrictedSourceCollarDiffeomorph d
  have hD : Function.Injective (mfderiv sourceCollarModel (𝓡∂ 2) D w) :=
    (D.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (by simp)
  have hV := sourceOpen_subtype_val_mfderiv_injective d (outerRestrictedSourceOpen d) (D w)
  have hVmd := sourceOpen_subtype_val_mdifferentiableAt d (outerRestrictedSourceOpen d) (D w)
  have hDmd : MDifferentiableAt sourceCollarModel (𝓡∂ 2) D w :=
    D.contMDiffAt.mdifferentiableAt (by simp)
  have hchain : mfderiv sourceCollarModel (𝓡∂ 2) (restrictedOuterSourceCollar d) w =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (Subtype.val : outerRestrictedSourceOpen d → PuncturedSource d) (D w)).comp
        (mfderiv sourceCollarModel (𝓡∂ 2) D w) := by
    simpa only [D, outerRestrictedSource_forward, Function.comp_def] using!
      (mfderiv_comp w hVmd hDmd)
  rw [hchain]
  exact hV.comp hD

private theorem innerRestrictedCollar_mfderiv_injective
    (w : Circle × CollarTime (globalCollarWidth d)) :
    Function.Injective (mfderiv sourceCollarModel (𝓡∂ 2)
      (restrictedInnerSourceCollar d) w) := by
  let D := innerRestrictedSourceCollarDiffeomorph d
  have hD : Function.Injective (mfderiv sourceCollarModel (𝓡∂ 2) D w) :=
    (D.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (by simp)
  have hV := sourceOpen_subtype_val_mfderiv_injective d (innerRestrictedSourceOpen d) (D w)
  have hVmd := sourceOpen_subtype_val_mdifferentiableAt d (innerRestrictedSourceOpen d) (D w)
  have hDmd : MDifferentiableAt sourceCollarModel (𝓡∂ 2) D w :=
    D.contMDiffAt.mdifferentiableAt (by simp)
  have hchain : mfderiv sourceCollarModel (𝓡∂ 2) (restrictedInnerSourceCollar d) w =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (Subtype.val : innerRestrictedSourceOpen d → PuncturedSource d) (D w)).comp
        (mfderiv sourceCollarModel (𝓡∂ 2) D w) := by
    simpa only [D, innerRestrictedSource_forward, Function.comp_def] using!
      (mfderiv_comp w hVmd hDmd)
  rw [hchain]
  exact hV.comp hD

/-- The literal ordered source-plane maps on the negative seam. -/
private def outerNegativePlane (a : NegativeSeam d) : E2 :=
  (outerNegativeCore d a : PuncturedSource d)

private def innerNegativePlane (a : NegativeSeam d) : E2 :=
  (innerNegativeCore d a : PuncturedSource d)

private theorem outerNegativePlane_smooth :
    ContMDiff Completion.surfaceEndModel 𝓘(ℝ, E2) ∞ (outerNegativePlane d) := by
  exact (source_inclusion_smooth d).comp (outer_negative_core_val_smooth d)

private theorem innerNegativePlane_smooth :
    ContMDiff Completion.surfaceEndModel 𝓘(ℝ, E2) ∞ (innerNegativePlane d) := by
  exact (source_inclusion_smooth d).comp (inner_negative_core_val_smooth d)

/-- Pointwise ordered E2 determinant on the product model basis. This alone
    has no asserted continuity as its intrinsic chartAt varies with the point.
    A fixed angular-chart frame is required for signed-ray transport. -/
private def outerNegativeCoefficient (a : NegativeSeam d) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv Completion.surfaceEndModel (outerNegativePlane d) a
      (CompletionSourceSmoothAtlas.productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)))

private def innerNegativeCoefficient (a : NegativeSeam d) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv Completion.surfaceEndModel (innerNegativePlane d) a
      (CompletionSourceSmoothAtlas.productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)))

/-- Smoothness of a two-dimensional determinant in fixed product coordinates. -/
private theorem product_coordinate_det_smooth (f : (Model 1 × ℝ) → E2)
    (U : Set (Model 1 × ℝ)) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x =>
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => fderiv ℝ f x
          (CompletionSourceSmoothAtlas.productToModel2.symm
            (EuclideanSpace.basisFun (Fin 2) ℝ i)))) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have he (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x =>
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : E2 →L[ℝ] ℝ)
        (fderiv ℝ f x (CompletionSourceSmoothAtlas.productToModel2.symm
          (EuclideanSpace.basisFun (Fin 2) ℝ j)))) U :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : E2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  have hh := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  simpa only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.proj_apply] using hh

/-- Actual negative-plane derivatives are injective: the original source
    inclusion, the original restricted collar, and negative time are all
    differentiated with their actual models and basepoints. -/
private theorem outerNegativePlane_mvfderiv_injective (a : NegativeSeam d) :
    Function.Injective (mvfderiv Completion.surfaceEndModel (outerNegativePlane d) a) := by
  have hneg := negativeCollarMap_mfderiv_injective d a
  have hcollar := outerRestrictedCollar_mfderiv_injective d (negativeCollarMap d a)
  have hsrc := source_inclusion_mvfderiv_injective d (outerNegativeCore d a)
  have hcore : Function.Injective (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
      (fun x : NegativeSeam d => (outerNegativeCore d x : PuncturedSource d)) a) := by
    have hchain : mfderiv Completion.surfaceEndModel (𝓡∂ 2)
        (fun x : NegativeSeam d => (outerNegativeCore d x : PuncturedSource d)) a =
        (mfderiv sourceCollarModel (𝓡∂ 2) (restrictedOuterSourceCollar d)
          (negativeCollarMap d a)).comp
          (mfderiv Completion.surfaceEndModel sourceCollarModel (negativeCollarMap d) a) := by
      simpa only [outerNegativeCore, negativeCollarMap, Function.comp_def] using!
        (mfderiv_comp a ((restrictedOuterSourceCollar_smooth d).contMDiffAt.mdifferentiableAt (by simp))
          ((negativeCollarMap_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
    rw [hchain]
    exact hcollar.comp hneg
  have hchain : mvfderiv Completion.surfaceEndModel (outerNegativePlane d) a =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (outerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun x : NegativeSeam d => (outerNegativeCore d x : PuncturedSource d)) a) := by
    simpa only [outerNegativePlane, Function.comp_def] using!
      (mvfderiv_comp a ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
  rw [hchain]
  exact hsrc.comp hcore

private theorem innerNegativePlane_mvfderiv_injective (a : NegativeSeam d) :
    Function.Injective (mvfderiv Completion.surfaceEndModel (innerNegativePlane d) a) := by
  have hneg := negativeCollarMap_mfderiv_injective d a
  have hcollar := innerRestrictedCollar_mfderiv_injective d (negativeCollarMap d a)
  have hsrc := source_inclusion_mvfderiv_injective d (innerNegativeCore d a)
  have hcore : Function.Injective (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
      (fun x : NegativeSeam d => (innerNegativeCore d x : PuncturedSource d)) a) := by
    have hchain : mfderiv Completion.surfaceEndModel (𝓡∂ 2)
        (fun x : NegativeSeam d => (innerNegativeCore d x : PuncturedSource d)) a =
        (mfderiv sourceCollarModel (𝓡∂ 2) (restrictedInnerSourceCollar d)
          (negativeCollarMap d a)).comp
          (mfderiv Completion.surfaceEndModel sourceCollarModel (negativeCollarMap d) a) := by
      simpa only [innerNegativeCore, negativeCollarMap, Function.comp_def] using!
        (mfderiv_comp a ((restrictedInnerSourceCollar_smooth d).contMDiffAt.mdifferentiableAt (by simp))
          ((negativeCollarMap_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
    rw [hchain]
    exact hcollar.comp hneg
  have hchain : mvfderiv Completion.surfaceEndModel (innerNegativePlane d) a =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (innerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun x : NegativeSeam d => (innerNegativeCore d x : PuncturedSource d)) a) := by
    simpa only [innerNegativePlane, Function.comp_def] using!
      (mvfderiv_comp a ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
  rw [hchain]
  exact hsrc.comp hcore

/-- Fixed negative-seam chart coefficients. Unlike the pointwise intrinsic
    values above, these use one fixed chart on its whole target. Their smooth
    and nonzero properties still require proof from the actual collar maps. -/
private def outerNegativeChartCoefficient (c : NegativeSeam d)
    (x : Model 1 × ℝ) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => fderiv ℝ
      (outerNegativePlane d ∘ (extChartAt Completion.surfaceEndModel c).symm) x
      (CompletionSourceSmoothAtlas.productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)))

private def innerNegativeChartCoefficient (c : NegativeSeam d)
    (x : Model 1 × ℝ) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => fderiv ℝ
      (innerNegativePlane d ∘ (extChartAt Completion.surfaceEndModel c).symm) x
      (CompletionSourceSmoothAtlas.productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)))

/-- In one fixed negative-seam extended chart, the actual plane maps and
    their ordered product-basis determinant coefficients are smooth. -/
private theorem outerNegativeChartCoefficient_smooth (c : NegativeSeam d) :
    ContDiffOn ℝ ∞ (outerNegativeChartCoefficient d c)
      (extChartAt Completion.surfaceEndModel c).target := by
  have hinv : ContMDiffOn 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel ∞
      (extChartAt Completion.surfaceEndModel c).symm
      (extChartAt Completion.surfaceEndModel c).target :=
    contMDiffOn_extChartAt_symm c
  have hplane : ContDiffOn ℝ ∞
      (outerNegativePlane d ∘ (extChartAt Completion.surfaceEndModel c).symm)
      (extChartAt Completion.surfaceEndModel c).target :=
    ((outerNegativePlane_smooth d).comp_contMDiffOn hinv).contDiffOn
  exact product_coordinate_det_smooth _ _ (isOpen_extChartAt_target c) hplane

private theorem innerNegativeChartCoefficient_smooth (c : NegativeSeam d) :
    ContDiffOn ℝ ∞ (innerNegativeChartCoefficient d c)
      (extChartAt Completion.surfaceEndModel c).target := by
  have hinv : ContMDiffOn 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel ∞
      (extChartAt Completion.surfaceEndModel c).symm
      (extChartAt Completion.surfaceEndModel c).target :=
    contMDiffOn_extChartAt_symm c
  have hplane : ContDiffOn ℝ ∞
      (innerNegativePlane d ∘ (extChartAt Completion.surfaceEndModel c).symm)
      (extChartAt Completion.surfaceEndModel c).target :=
    ((innerNegativePlane_smooth d).comp_contMDiffOn hinv).contDiffOn
  exact product_coordinate_det_smooth _ _ (isOpen_extChartAt_target c) hplane

/-- Linear algebra for the literal product-basis coefficient. The actual
    collar derivative injectivity is the remaining geometric premise. -/
private theorem product_basis_det_ne_zero
    (L : (Model 1 × ℝ) →L[ℝ] E2) (hL : Function.Injective L) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => L (CompletionSourceSmoothAtlas.productToModel2.symm
        (EuclideanSpace.basisFun (Fin 2) ℝ i))) ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let F : E2 →ₗ[ℝ] E2 := L.toLinearMap ∘ₗ
    CompletionSourceSmoothAtlas.productToModel2.symm.toLinearMap
  have hF : Function.Injective F := hL.comp CompletionSourceSmoothAtlas.productToModel2.symm.injective
  change b.det (F ∘ b) ≠ 0
  rw [b.det_comp, b.det_self, mul_one]
  intro hz
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
  exact hz (LinearMap.ker_eq_bot.mpr hF)

private theorem outerNegativeCoefficient_ne_zero_of_injective (a : NegativeSeam d)
    (h : Function.Injective (mvfderiv Completion.surfaceEndModel (outerNegativePlane d) a)) :
    outerNegativeCoefficient d a ≠ 0 :=
  product_basis_det_ne_zero _ h

private theorem innerNegativeCoefficient_ne_zero_of_injective (a : NegativeSeam d)
    (h : Function.Injective (mvfderiv Completion.surfaceEndModel (innerNegativePlane d) a)) :
    innerNegativeCoefficient d a ≠ 0 :=
  product_basis_det_ne_zero _ h

/-- The fixed-chart source-plane coefficients are nonzero on their whole
    actual extended-chart target. The inverse chart differential is invertible
    because this product model is boundaryless. -/
private theorem outerNegativeChartCoefficient_ne_zero (c : NegativeSeam d)
    (x : Model 1 × ℝ) (hx : x ∈ (extChartAt Completion.surfaceEndModel c).target) :
    outerNegativeChartCoefficient d c x ≠ 0 := by
  let e := extChartAt Completion.surfaceEndModel c
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := Completion.surfaceEndModel) hx).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, e] using hinv0
  have hmd : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp := outerNegativePlane_mvfderiv_injective d (e.symm x)
  have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, Model 1 × ℝ) (outerNegativePlane d ∘ e.symm) x) := by
    rw [mvfderiv_comp x ((outerNegativePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)) hmd]
    exact hp.comp hinv
  have hf : Function.Injective (fderiv ℝ (outerNegativePlane d ∘ e.symm) x) := by
    rw [mvfderiv_eq_fderiv] at hcomp
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
    apply hcomp
    simpa using huv
  exact product_basis_det_ne_zero _ hf

private theorem innerNegativeChartCoefficient_ne_zero (c : NegativeSeam d)
    (x : Model 1 × ℝ) (hx : x ∈ (extChartAt Completion.surfaceEndModel c).target) :
    innerNegativeChartCoefficient d c x ≠ 0 := by
  let e := extChartAt Completion.surfaceEndModel c
  have hinv0 := (isInvertible_mfderivWithin_extChartAt_symm (I := Completion.surfaceEndModel) hx).injective
  have hinv : Function.Injective (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x) := by
    simpa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ, e] using hinv0
  have hmd : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp := innerNegativePlane_mvfderiv_injective d (e.symm x)
  have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, Model 1 × ℝ) (innerNegativePlane d ∘ e.symm) x) := by
    rw [mvfderiv_comp x ((innerNegativePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)) hmd]
    exact hp.comp hinv
  have hf : Function.Injective (fderiv ℝ (innerNegativePlane d ∘ e.symm) x) := by
    rw [mvfderiv_eq_fderiv] at hcomp
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
    apply hcomp
    simpa using huv
  exact product_basis_det_ne_zero _ hf

/-- The actual pointwise negative seam coefficients are nonzero. This does
    not assert continuity in a variable intrinsic chart. -/
private theorem outerNegativeCoefficient_ne_zero (a : NegativeSeam d) :
    outerNegativeCoefficient d a ≠ 0 :=
  outerNegativeCoefficient_ne_zero_of_injective d a (outerNegativePlane_mvfderiv_injective d a)

private theorem innerNegativeCoefficient_ne_zero (a : NegativeSeam d) :
    innerNegativeCoefficient d a ≠ 0 :=
  innerNegativeCoefficient_ne_zero_of_injective d a (innerNegativePlane_mvfderiv_injective d a)

/-- On the strictly negative seam, the quotient seam derivative is the
    original core derivative composed with the actual smooth collar map. -/
private theorem outer_negative_mfderiv_core_chain :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ a : NegativeSeam d,
      mfderiv Completion.surfaceEndModel (𝓡 2)
        (fun x : NegativeSeam d => Completion.outerSurfaceSeam d x.val) a =
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (outerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun x : NegativeSeam d => (outerNegativeCore d x : PuncturedSource d)) a) := by
  dsimp only
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  intro a
  have heq : (fun x : NegativeSeam d => Completion.outerSurfaceSeam d x.val) =
      (Completion.surfaceCore d ∘ fun x : NegativeSeam d => (outerNegativeCore d x : PuncturedSource d)) := by
    funext x
    exact (outer_negative_identification d x).symm
  rw [heq]
  apply mfderiv_comp
  · exact ((CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).core_smooth.contMDiffAt).mdifferentiableAt (by simp)
  · exact (outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)

private theorem inner_negative_mfderiv_core_chain :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ a : NegativeSeam d,
      mfderiv Completion.surfaceEndModel (𝓡 2)
        (fun x : NegativeSeam d => Completion.innerSurfaceSeam d x.val) a =
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (innerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun x : NegativeSeam d => (innerNegativeCore d x : PuncturedSource d)) a) := by
  dsimp only
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  intro a
  have heq : (fun x : NegativeSeam d => Completion.innerSurfaceSeam d x.val) =
      (Completion.surfaceCore d ∘ fun x : NegativeSeam d => (innerNegativeCore d x : PuncturedSource d)) := by
    funext x
    exact (inner_negative_identification d x).symm
  rw [heq]
  apply mfderiv_comp
  · exact ((CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).core_smooth.contMDiffAt).mdifferentiableAt (by simp)
  · exact (inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)

/-- Any actual boundary core point that is represented on the outer seam
    occurs at exactly the zero seam time. -/
private theorem boundary_outer_seam_time_zero (p : PuncturedSource d)
    (a : Circle × Completion.SeamTime d) (hp : (𝓡∂ 2).IsBoundaryPoint p)
    (he : Completion.surfaceCore d p = Completion.outerSurfaceSeam d a) : (a.2 : ℝ) = 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have hc : Completion.surfaceCore d p = Completion.surfaceCore d
        (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [Completion.outerSurfaceSeam, dif_pos ht] using he
    have hpoint := (completion_core_embeddings d).2.1.injective hc
    have hz := (outer_source_collar_boundary_iff_zero d
      (a.1, Completion.compactSeamTime d a.2 ht)).mp (hpoint ▸ hp)
    change -(a.2 : ℝ) = 0 at hz
    linarith
  · have he' : Completion.core (Completion.SourceBoundary d) p =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [Completion.outerSurfaceSeam, dif_neg ht, Completion.surfaceCore,
        Completion.outerSurfaceEnd, Completion.surfaceEnd] using he
    have hz := congrArg Subtype.val ((core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he').2
    simpa [Completion.endTimeZero] using hz

private theorem boundary_inner_seam_time_zero (p : PuncturedSource d)
    (a : Circle × Completion.SeamTime d) (hp : (𝓡∂ 2).IsBoundaryPoint p)
    (he : Completion.surfaceCore d p = Completion.innerSurfaceSeam d a) : (a.2 : ℝ) = 0 := by
  by_cases ht : (a.2 : ℝ) ≤ 0
  · have hc : Completion.surfaceCore d p = Completion.surfaceCore d
        (restrictedInnerSourceCollar d (a.1, Completion.compactSeamTime d a.2 ht)) := by
      simpa [Completion.innerSurfaceSeam, dif_pos ht] using he
    have hpoint := (completion_core_embeddings d).2.1.injective hc
    have hz := (inner_source_collar_boundary_iff_zero d
      (a.1, Completion.compactSeamTime d a.2 ht)).mp (hpoint ▸ hp)
    change -(a.2 : ℝ) = 0 at hz
    linarith
  · have he' : Completion.core (Completion.SourceBoundary d) p =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ht)⟩) := by
      simpa [Completion.innerSurfaceSeam, dif_neg ht, Completion.surfaceCore,
        Completion.innerSurfaceEnd, Completion.surfaceEnd] using he
    have hz := congrArg Subtype.val ((core_eq_end_iff (Completion.SourceBoundary d) _ _).mp he').2
    simpa [Completion.endTimeZero] using hz

private theorem boundary_core_seam_cover (p : PuncturedSource d) (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    (∃ a : Circle × Completion.SeamTime d, (a.2 : ℝ) = 0 ∧
      Completion.surfaceCore d p = Completion.outerSurfaceSeam d a) ∨
    (∃ a : Circle × Completion.SeamTime d, (a.2 : ℝ) = 0 ∧
      Completion.surfaceCore d p = Completion.innerSurfaceSeam d a) := by
  rcases (completion_chart_cover d).2 (Completion.surfaceCore d p) with hi | ho | hi
  · obtain ⟨p', hp', he⟩ := hi
    have hpp' := (completion_core_embeddings d).2.1.injective he
    have : p ∉ Completion.SourceBoundary d := by simpa [hpp'] using hp'
    exact False.elim (this hp)
  · obtain ⟨a, ha⟩ := ho
    have he := ha.symm
    exact Or.inl ⟨a, boundary_outer_seam_time_zero d p a hp he, he⟩
  · obtain ⟨a, ha⟩ := hi
    have he := ha.symm
    exact Or.inr ⟨a, boundary_inner_seam_time_zero d p a hp he, he⟩

end NegativeSeamTransport

/-- Entire-time tubes over open angular neighborhoods are open in the
    literal quotient. They include both the reference slice and all positive
    end times, with no truncation or change of the seam parameter. -/
private def outerSeamTube {K : Representative} (d : ImmersedDisk K) (V : Set Circle) :
    Set (Completion.Surface d) :=
  Completion.outerSurfaceSeam d '' (V ×ˢ (univ : Set (Completion.SeamTime d)))

private def innerSeamTube {K : Representative} (d : ImmersedDisk K) (V : Set Circle) :
    Set (Completion.Surface d) :=
  Completion.innerSurfaceSeam d '' (V ×ˢ (univ : Set (Completion.SeamTime d)))

private theorem outerSeamTube_isOpen {K : Representative} (d : ImmersedDisk K)
    (V : Set Circle) (hV : IsOpen V) : IsOpen (outerSeamTube d V) := by
  exact (completion_seam_open_embeddings d).2.2.1.isOpenMap _ (hV.prod isOpen_univ)

private theorem innerSeamTube_isOpen {K : Representative} (d : ImmersedDisk K)
    (V : Set Circle) (hV : IsOpen V) : IsOpen (innerSeamTube d V) := by
  exact (completion_seam_open_embeddings d).2.2.2.isOpenMap _ (hV.prod isOpen_univ)

private theorem outerSeamTube_contains_all_time {K : Representative} (d : ImmersedDisk K)
    (V : Set Circle) (z : Circle) (hz : z ∈ V) (t : Completion.SeamTime d) :
    Completion.outerSurfaceSeam d (z, t) ∈ outerSeamTube d V :=
  ⟨(z, t), ⟨hz, mem_univ t⟩, rfl⟩

private theorem innerSeamTube_contains_all_time {K : Representative} (d : ImmersedDisk K)
    (V : Set Circle) (z : Circle) (hz : z ∈ V) (t : Completion.SeamTime d) :
    Completion.innerSurfaceSeam d (z, t) ∈ innerSeamTube d V :=
  ⟨(z, t), ⟨hz, mem_univ t⟩, rfl⟩

/-- A tube over an angular subchart stays inside that same actual B89 seam
    chart for every signed time, not only near the chart centre's time. -/
private theorem outerSeamTube_subset_chart {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) (V : Set Circle)
    (hV : V ⊆ (chartAt (Model 1) p.1).source) :
    outerSeamTube d V ⊆ (outerSourceSeamChart d p).source := by
  intro q hq
  obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hq
  rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨(z, t), ?_, rfl⟩
  simpa [OpenPartialHomeomorph.trans_source, prodChartedSpace_chartAt,
    TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using hV hz

private theorem innerSeamTube_subset_chart {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) (V : Set Circle)
    (hV : V ⊆ (chartAt (Model 1) p.1).source) :
    innerSeamTube d V ⊆ (innerSourceSeamChart d p).source := by
  intro q hq
  obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hq
  rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨(z, t), ?_, rfl⟩
  simpa [OpenPartialHomeomorph.trans_source, prodChartedSpace_chartAt,
    TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using hV hz

/-- Same-side actual quotient transitions are exactly the product chart
    transitions conjugated by the original B89 productToModel2. -/
private theorem outerSeamChart_transition_exact {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) :
    (outerSourceSeamChart d p).symm ≫ₕ outerSourceSeamChart d q =
      (((chartAt (ModelProd (Model 1) ℝ) p).trans
          productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        ((chartAt (ModelProd (Model 1) ℝ) q).trans
          productToModel2.toHomeomorph.toOpenPartialHomeomorph)) := by
  simp [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans]

private theorem innerSeamChart_transition_exact {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) :
    (innerSourceSeamChart d p).symm ≫ₕ innerSourceSeamChart d q =
      (((chartAt (ModelProd (Model 1) ℝ) p).trans
          productToModel2.toHomeomorph.toOpenPartialHomeomorph).symm ≫ₕ
        ((chartAt (ModelProd (Model 1) ℝ) q).trans
          productToModel2.toHomeomorph.toOpenPartialHomeomorph)) := by
  simp [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_trans]

/-- Local sign selection for a continuous coefficient on an open chart target. -/
private theorem positive_sign_neighborhood_on {X : Type} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) (f : X → ℝ) (hf : ContinuousOn f U)
    (x : X) (hx : x ∈ U) (hn : f x ≠ 0) :
    ∃ (V : Set X) (sgn : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (sgn = 1 ∨ sgn = -1) ∧ ∀ y ∈ V, 0 < sgn * f y := by
  by_cases hp : 0 < f x
  · refine ⟨U ∩ f ⁻¹' Ioi 0, 1, hf.isOpen_inter_preimage hU isOpen_Ioi,
      ⟨hx, hp⟩, inter_subset_left, Or.inl rfl, ?_⟩
    intro y hy
    simpa using hy.2
  · have hn' : f x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    refine ⟨U ∩ f ⁻¹' Iio 0, -1, hf.isOpen_inter_preimage hU isOpen_Iio,
      ⟨hx, hn'⟩, inter_subset_left, Or.inr rfl, ?_⟩
    intro y hy
    simp only [neg_one_mul]
    exact neg_pos.mpr hy.2

section FixedReferenceSign
variable {K : Representative} (d : ImmersedDisk K)
private local instance negativeSeam_chartedSpace_sign :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))
private local instance negativeSeam_manifold_sign :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))

/-- The negative open-subtype extended chart retains the same native angular
    coordinate and original signed time as the full product seam chart. -/
private theorem negativeSeam_extChart_apply (c a : NegativeSeam d) :
    extChartAt Completion.surfaceEndModel c a =
      (chartAt (Model 1) c.val.1 a.val.1, (a.val.2 : ℝ)) := by
  have hchart :
      chartAt (ModelProd (Model 1) ℝ) c =
        (chartAt (ModelProd (Model 1) ℝ) c.val).subtypeRestr
          (s := negativeSeamOpen d) ⟨c⟩ := by
    rfl
  have he : extChartAt Completion.surfaceEndModel c a =
      chartAt (ModelProd (Model 1) ℝ) c.val a.val := by
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
      Completion.surfaceEndModel, modelWithCorners_prod_coe, modelWithCornersSelf_coe]
    rw [hchart]
    rfl
  rw [he, native_seam_chart_apply d]

/-- Each literal negative-seam centre has a fixed-chart neighborhood on
    which the original ordered plane coefficient has a single chosen sign. -/
private theorem outerNegative_fixedChart_positive_sign (c : NegativeSeam d) :
    ∃ (V : Set (Model 1 × ℝ)) (sgn : ℝ), IsOpen V ∧
      (extChartAt Completion.surfaceEndModel c) c ∈ V ∧
      V ⊆ (extChartAt Completion.surfaceEndModel c).target ∧
      (sgn = 1 ∨ sgn = -1) ∧
      ∀ x ∈ V, 0 < sgn * outerNegativeChartCoefficient d c x := by
  apply positive_sign_neighborhood_on
    ((extChartAt Completion.surfaceEndModel c).target)
    (isOpen_extChartAt_target c) (outerNegativeChartCoefficient d c)
    (outerNegativeChartCoefficient_smooth d c).continuousOn
  · exact mem_extChartAt_target c
  · exact outerNegativeChartCoefficient_ne_zero d c _ (mem_extChartAt_target c)

private theorem innerNegative_fixedChart_positive_sign (c : NegativeSeam d) :
    ∃ (V : Set (Model 1 × ℝ)) (sgn : ℝ), IsOpen V ∧
      (extChartAt Completion.surfaceEndModel c) c ∈ V ∧
      V ⊆ (extChartAt Completion.surfaceEndModel c).target ∧
      (sgn = 1 ∨ sgn = -1) ∧
      ∀ x ∈ V, 0 < sgn * innerNegativeChartCoefficient d c x := by
  apply positive_sign_neighborhood_on
    ((extChartAt Completion.surfaceEndModel c).target)
    (isOpen_extChartAt_target c) (innerNegativeChartCoefficient d c)
    (innerNegativeChartCoefficient_smooth d c).continuousOn
  · exact mem_extChartAt_target c
  · exact innerNegativeChartCoefficient_ne_zero d c _ (mem_extChartAt_target c)

/-- Fixed angular chart domains contain the whole strictly negative seam
    time interval, and the corresponding coordinate lies in the target. -/
private theorem negativeSeam_extChart_source_of_angular
    (c a : NegativeSeam d) (ha : a.val.1 ∈ (chartAt (Model 1) c.val.1).source) :
    a ∈ (extChartAt Completion.surfaceEndModel c).source := by
  rw [extChartAt_source]
  change a ∈ ((chartAt (ModelProd (Model 1) ℝ) c.val).subtypeRestr
    (s := negativeSeamOpen d) (⟨c⟩ : Nonempty (negativeSeamOpen d))).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change a.val ∈ (chartAt (ModelProd (Model 1) ℝ) c.val).source
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source]
  exact ⟨ha, by simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]⟩

private theorem negativeSeam_fixedChart_target (c a : NegativeSeam d)
    (ha : a.val.1 ∈ (chartAt (Model 1) c.val.1).source) :
    (chartAt (Model 1) c.val.1 a.val.1, (a.val.2 : ℝ)) ∈
      (extChartAt Completion.surfaceEndModel c).target := by
  have h := (extChartAt Completion.surfaceEndModel c).map_source
    (negativeSeam_extChart_source_of_angular d c a ha)
  rw [negativeSeam_extChart_apply] at h
  exact h

/-- Restrict the fixed-chart sign neighborhood to the literal common
    reference-time slice and obtain an open angular neighborhood. -/
private theorem outer_reference_angular_sign (z₀ : Circle) :
    ∃ (A : Set Circle) (sgn : ℝ), IsOpen A ∧ z₀ ∈ A ∧
      A ⊆ (chartAt (Model 1) z₀).source ∧ (sgn = 1 ∨ sgn = -1) ∧
      ∀ z ∈ A,
        0 < sgn * outerNegativeChartCoefficient d
          (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
          (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ)) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  obtain ⟨V, sgn, hV, hc, hVtarget, hsgn, hpos⟩ := outerNegative_fixedChart_positive_sign d c
  let g : Circle → Model 1 × ℝ := fun z => (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))
  have hg : ContinuousOn g (chartAt (Model 1) z₀).source := by
    exact (chartAt (Model 1) z₀).continuousOn.prodMk continuousOn_const
  refine ⟨(chartAt (Model 1) z₀).source ∩ g ⁻¹' V, sgn,
    hg.isOpen_inter_preimage (chartAt (Model 1) z₀).open_source hV, ?_,
    inter_subset_left, hsgn, ?_⟩
  · refine ⟨mem_chart_source (Model 1) z₀, ?_⟩
    change g z₀ ∈ V
    rw [negativeSeam_extChart_apply] at hc
    simpa [g, c] using hc
  · intro z hz
    exact hpos (g z) hz.2

private theorem inner_reference_angular_sign (z₀ : Circle) :
    ∃ (A : Set Circle) (sgn : ℝ), IsOpen A ∧ z₀ ∈ A ∧
      A ⊆ (chartAt (Model 1) z₀).source ∧ (sgn = 1 ∨ sgn = -1) ∧
      ∀ z ∈ A,
        0 < sgn * innerNegativeChartCoefficient d
          (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
          (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ)) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  obtain ⟨V, sgn, hV, hc, hVtarget, hsgn, hpos⟩ := innerNegative_fixedChart_positive_sign d c
  let g : Circle → Model 1 × ℝ := fun z => (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))
  have hg : ContinuousOn g (chartAt (Model 1) z₀).source := by
    exact (chartAt (Model 1) z₀).continuousOn.prodMk continuousOn_const
  refine ⟨(chartAt (Model 1) z₀).source ∩ g ⁻¹' V, sgn,
    hg.isOpen_inter_preimage (chartAt (Model 1) z₀).open_source hV, ?_,
    inter_subset_left, hsgn, ?_⟩
  · refine ⟨mem_chart_source (Model 1) z₀, ?_⟩
    change g z₀ ∈ V
    rw [negativeSeam_extChart_apply] at hc
    simpa [g, c] using hc
  · intro z hz
    exact hpos (g z) hz.2

end FixedReferenceSign

/-- Transfer the chosen sign from the negative reference time across the
    entire actual negative interval, using one fixed angular coordinate. -/
private theorem negative_time_sign_transport
    (C : Model 1 × ℝ → ℝ) (T : Set (Model 1 × ℝ))
    (hC : ContinuousOn C T) (hCne : ∀ x ∈ T, C x ≠ 0)
    (u : Model 1) (L r t sgn : ℝ) (hrL : L < r) (hr0 : r < 0)
    (htL : L < t) (ht0 : t < 0) (hsgn : sgn ≠ 0)
    (hT : ∀ τ, L < τ → τ < 0 → (u, τ) ∈ T)
    (hpos : 0 < sgn * C (u, r)) : 0 < sgn * C (u, t) := by
  let J : Set ℝ := Icc (min t r) (max t r)
  have hJ : ∀ τ ∈ J, L < τ ∧ τ < 0 := by
    intro τ hτ
    exact ⟨lt_of_lt_of_le (lt_min htL hrL) hτ.1,
      lt_of_le_of_lt hτ.2 (max_lt ht0 hr0)⟩
  have hmap : MapsTo (fun τ : ℝ => (u, τ)) J T := by
    intro τ hτ
    exact hT τ (hJ τ hτ).1 (hJ τ hτ).2
  have hc : ContinuousOn (fun τ : ℝ => sgn * C (u, τ)) J := by
    exact continuousOn_const.mul (hC.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
  have hn : ∀ τ ∈ J, sgn * C (u, τ) ≠ 0 := by
    intro τ hτ
    exact mul_ne_zero hsgn (hCne _ (hmap hτ))
  have hr : r ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have ht : t ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  by_contra h
  have htneg : sgn * C (u, t) < 0 := lt_of_le_of_ne (le_of_not_gt h) (hn t ht)
  have hz : (0 : ℝ) ∈ Icc (sgn * C (u, t)) (sgn * C (u, r)) :=
    ⟨le_of_lt htneg, le_of_lt hpos⟩
  obtain ⟨τ, hτ, heq⟩ := isPreconnected_Icc.intermediate_value ht hr hc hz
  exact hn τ hτ heq

section NegativeSignTransport
variable {K : Representative} (d : ImmersedDisk K)
private local instance negativeSeam_chartedSpace_transport :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))
private local instance negativeSeam_manifold_transport :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))

private theorem outer_reference_sign_all_negative (z₀ z : Circle)
    (hz : z ∈ (chartAt (Model 1) z₀).source) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hpos : 0 < sgn * outerNegativeChartCoefficient d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
      (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))) :
    ∀ (t : Completion.SeamTime d), (t : ℝ) < 0 →
      0 < sgn * outerNegativeChartCoefficient d
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
        (chartAt (Model 1) z₀ z, (t : ℝ)) := by
  intro t ht
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  have hs : sgn ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hT : ∀ τ : ℝ, -(globalCollarWidth d) < τ → τ < 0 →
      (chartAt (Model 1) z₀ z, τ) ∈ (extChartAt Completion.surfaceEndModel c).target := by
    intro τ hτlo hτhi
    let a : NegativeSeam d := ⟨(z, ⟨τ, hτlo⟩), hτhi⟩
    simpa only [c, a] using! negativeSeam_fixedChart_target d c a hz
  exact negative_time_sign_transport (outerNegativeChartCoefficient d c)
    (extChartAt Completion.surfaceEndModel c).target
    (outerNegativeChartCoefficient_smooth d c).continuousOn
    (outerNegativeChartCoefficient_ne_zero d c)
    (chartAt (Model 1) z₀ z) (-(globalCollarWidth d))
    (referenceSeamTime d : ℝ) (t : ℝ) sgn (referenceSeamTime d).property
    (referenceSeamTime_negative d) t.property ht hs hT hpos

private theorem inner_reference_sign_all_negative (z₀ z : Circle)
    (hz : z ∈ (chartAt (Model 1) z₀).source) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hpos : 0 < sgn * innerNegativeChartCoefficient d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
      (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))) :
    ∀ (t : Completion.SeamTime d), (t : ℝ) < 0 →
      0 < sgn * innerNegativeChartCoefficient d
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
        (chartAt (Model 1) z₀ z, (t : ℝ)) := by
  intro t ht
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  have hs : sgn ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hT : ∀ τ : ℝ, -(globalCollarWidth d) < τ → τ < 0 →
      (chartAt (Model 1) z₀ z, τ) ∈ (extChartAt Completion.surfaceEndModel c).target := by
    intro τ hτlo hτhi
    let a : NegativeSeam d := ⟨(z, ⟨τ, hτlo⟩), hτhi⟩
    simpa only [c, a] using! negativeSeam_fixedChart_target d c a hz
  exact negative_time_sign_transport (innerNegativeChartCoefficient d c)
    (extChartAt Completion.surfaceEndModel c).target
    (innerNegativeChartCoefficient_smooth d c).continuousOn
    (innerNegativeChartCoefficient_ne_zero d c)
    (chartAt (Model 1) z₀ z) (-(globalCollarWidth d))
    (referenceSeamTime d : ℝ) (t : ℝ) sgn (referenceSeamTime d).property
    (referenceSeamTime_negative d) t.property ht hs hT hpos
end NegativeSignTransport

section SignedAngularFamilies
variable {K : Representative} (d : ImmersedDisk K)
private local instance negativeSeam_chartedSpace_family :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))
private local instance negativeSeam_manifold_family :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))

private structure OuterAngularSign (z₀ : Circle) where
  region : Set Circle
  sign : ℝ
  region_open : IsOpen region
  center_mem : z₀ ∈ region
  chart_subset : region ⊆ (chartAt (Model 1) z₀).source
  sign_value : sign = 1 ∨ sign = -1
  reference_positive : ∀ z ∈ region,
    0 < sign * outerNegativeChartCoefficient d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
      (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))

private structure InnerAngularSign (z₀ : Circle) where
  region : Set Circle
  sign : ℝ
  region_open : IsOpen region
  center_mem : z₀ ∈ region
  chart_subset : region ⊆ (chartAt (Model 1) z₀).source
  sign_value : sign = 1 ∨ sign = -1
  reference_positive : ∀ z ∈ region,
    0 < sign * innerNegativeChartCoefficient d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
      (chartAt (Model 1) z₀ z, (referenceSeamTime d : ℝ))

private theorem outerAngularSign_exists (z₀ : Circle) : Nonempty (OuterAngularSign d z₀) := by
  obtain ⟨A, sgn, hA, hz, hsub, hs, hp⟩ := outer_reference_angular_sign d z₀
  exact ⟨⟨A, sgn, hA, hz, hsub, hs, hp⟩⟩
private theorem innerAngularSign_exists (z₀ : Circle) : Nonempty (InnerAngularSign d z₀) := by
  obtain ⟨A, sgn, hA, hz, hsub, hs, hp⟩ := inner_reference_angular_sign d z₀
  exact ⟨⟨A, sgn, hA, hz, hsub, hs, hp⟩⟩
private def outerAngularSign (z₀ : Circle) : OuterAngularSign d z₀ :=
  Classical.choice (outerAngularSign_exists d z₀)
private def innerAngularSign (z₀ : Circle) : InnerAngularSign d z₀ :=
  Classical.choice (innerAngularSign_exists d z₀)

private theorem outerAngularSign_all_negative (z₀ z : Circle)
    (hz : z ∈ (outerAngularSign d z₀).region) :
    ∀ t : Completion.SeamTime d, (t : ℝ) < 0 →
      0 < (outerAngularSign d z₀).sign * outerNegativeChartCoefficient d
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
        (chartAt (Model 1) z₀ z, (t : ℝ)) :=
  outer_reference_sign_all_negative d z₀ z ((outerAngularSign d z₀).chart_subset hz)
    (outerAngularSign d z₀).sign (outerAngularSign d z₀).sign_value
    ((outerAngularSign d z₀).reference_positive z hz)

private theorem innerAngularSign_all_negative (z₀ z : Circle)
    (hz : z ∈ (innerAngularSign d z₀).region) :
    ∀ t : Completion.SeamTime d, (t : ℝ) < 0 →
      0 < (innerAngularSign d z₀).sign * innerNegativeChartCoefficient d
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d)
        (chartAt (Model 1) z₀ z, (t : ℝ)) :=
  inner_reference_sign_all_negative d z₀ z ((innerAngularSign d z₀).chart_subset hz)
    (innerAngularSign d z₀).sign (innerAngularSign d z₀).sign_value
    ((innerAngularSign d z₀).reference_positive z hz)
end SignedAngularFamilies

section SignedInteriorFamilies
variable {K : Representative} (d : ImmersedDisk K)
private local instance interiorChartsSign : ChartedSpace (Model 2) (InteriorCarrier 2 (PuncturedSource d)) :=
  (interiorAtlasData 2 (PuncturedSource d)).charts
private local instance interiorManifoldSign : IsManifold (𝓡 2) ∞ (InteriorCarrier 2 (PuncturedSource d)) :=
  (interiorAtlasData 2 (PuncturedSource d)).manifold

private structure InteriorSign (c : InteriorCarrier 2 (PuncturedSource d)) where
  region : Set E2
  sign : ℝ
  region_open : IsOpen region
  center_mem : (extChartAt (𝓡 2) c) c ∈ region
  chart_subset : region ⊆ (extChartAt (𝓡 2) c).target
  sign_value : sign = 1 ∨ sign = -1
  positive : ∀ x ∈ region, 0 < sign * interiorPlaneCoefficient d c x

private theorem interiorSign_exists (c : InteriorCarrier 2 (PuncturedSource d)) :
    Nonempty (InteriorSign d c) := by
  obtain ⟨V, sgn, hV, hc, hsub, hs, hp⟩ := positive_sign_neighborhood_on
    ((extChartAt (𝓡 2) c).target) (isOpen_extChartAt_target c)
    (interiorPlaneCoefficient d c) (interiorPlaneCoefficient_smooth d c).continuousOn
    ((extChartAt (𝓡 2) c) c) (mem_extChartAt_target c)
    (interiorPlaneCoefficient_ne_zero d c _ (mem_extChartAt_target c))
  exact ⟨⟨V, sgn, hV, hc, hsub, hs, hp⟩⟩

private def interiorSign (c : InteriorCarrier 2 (PuncturedSource d)) : InteriorSign d c :=
  Classical.choice (interiorSign_exists d c)
private def signedE2Basis (sgn : ℝ) (i : Fin 2) : E2 :=
  if i = 0 then sgn • EuclideanSpace.basisFun (Fin 2) ℝ i
  else EuclideanSpace.basisFun (Fin 2) ℝ i

private theorem signedE2Basis_det (sgn : ℝ) (L : E2 →L[ℝ] E2) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (fun i => L (signedE2Basis sgn i)) =
      sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let v : Fin 2 → E2 := fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hv : (fun i => L (signedE2Basis sgn i)) = Function.update v 0 (sgn • v 0) := by
    funext i
    fin_cases i <;> simp [signedE2Basis, v]
  rw [hv, AlternatingMap.map_update_smul, Function.update_eq_self]
  rfl

/-- Actual original-source frame obtained from a fixed interior chart. -/
private def interiorSignedFrame (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) :
    Fin 2 → TangentSpace (𝓡∂ 2) ((extChartAt (𝓡 2) c).symm x : PuncturedSource d) :=
  fun i => mfderiv (𝓡 2) (𝓡∂ 2)
    (fun q : InteriorCarrier 2 (PuncturedSource d) => (q : PuncturedSource d))
    ((extChartAt (𝓡 2) c).symm x)
    (mfderiv 𝓘(ℝ, E2) (𝓡 2) (extChartAt (𝓡 2) c).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (signedE2Basis (interiorSign d c).sign i)))

/-- The actual interior signed frame is positive in the original ordered
    source-plane definition on the selected coordinate neighborhood. -/
private theorem interiorSignedFrame_positive (c : InteriorCarrier 2 (PuncturedSource d))
    (x : E2) (hx : x ∈ (interiorSign d c).region) :
    Completion.PositiveSourceFrame d ((extChartAt (𝓡 2) c).symm x : PuncturedSource d)
      (interiorSignedFrame d c x) := by
  let e := extChartAt (𝓡 2) c
  let p := e.symm x
  have htarget : x ∈ e.target := (interiorSign d c).chart_subset hx
  have hinv : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) c x htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) c).mem_nhds htarget)).mdifferentiableAt (by simp)
  have hplane : mvfderiv (𝓡 2) (interiorSourcePlane d) p =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (p : PuncturedSource d)).comp
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun q : InteriorCarrier 2 (PuncturedSource d) => (q : PuncturedSource d)) p) := by
    simpa only [interiorSourcePlane, Function.comp_def] using!
      (mvfderiv_comp p ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((interiorAtlasData 2 (PuncturedSource d)).inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)))
  have hv : (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
        (p : PuncturedSource d) (interiorSignedFrame d c x i)) =
      (fun i => fderiv ℝ (interiorSourcePlane d ∘ e.symm) x (signedE2Basis (interiorSign d c).sign i)) := by
    funext i
    have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (signedE2Basis (interiorSign d c).sign i)))
      (mvfderiv_comp x ((interiorSourcePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)) hinv)
    change mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (p : PuncturedSource d)
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun q : InteriorCarrier 2 (PuncturedSource d) => (q : PuncturedSource d)) p
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) e.symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (signedE2Basis (interiorSign d c).sign i)))) = _
    rw [← ContinuousLinearMap.comp_apply, ← hplane]
    simpa [mvfderiv_eq_fderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hc.symm
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _
  rw [hv, signedE2Basis_det]
  exact (interiorSign d c).positive x hx

end SignedInteriorFamilies

section ExplicitNegativeFrames
variable {K : Representative} (d : ImmersedDisk K)
private local instance negativeSeam_chartedSpace_frames :
    ChartedSpace (ModelProd (Model 1) ℝ) (NegativeSeam d) :=
  inferInstanceAs (ChartedSpace (ModelProd (Model 1) ℝ) (negativeSeamOpen d))
private local instance negativeSeam_manifold_frames :
    IsManifold Completion.surfaceEndModel ∞ (NegativeSeam d) :=
  inferInstanceAs (IsManifold Completion.surfaceEndModel ∞ (negativeSeamOpen d))

/-- Flip exactly the first product-basis vector; scaling both vectors would
    not change orientation in dimension two. -/
private def signedProductBasis (sgn : ℝ) (i : Fin 2) : Model 1 × ℝ :=
  if i = 0 then sgn • productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)
  else productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)

private theorem signedProductBasis_det (sgn : ℝ) (L : (Model 1 × ℝ) →L[ℝ] E2) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => L (signedProductBasis sgn i)) =
      sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => L (productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  let v : Fin 2 → E2 := fun i => L (productToModel2.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
  have hv : (fun i => L (signedProductBasis sgn i)) = Function.update v 0 (sgn • v 0) := by
    funext i
    fin_cases i <;> simp [signedProductBasis, v]
  rw [hv, AlternatingMap.map_update_smul, Function.update_eq_self]
  rfl

/-- Explicit original-source frames on each actual negative seam; they use
    the chosen fixed reference chart and the original collar derivative. -/
private def outerNegativeSignedFrame (z₀ : Circle) (a : NegativeSeam d) :
    Fin 2 → TangentSpace (𝓡∂ 2) (outerNegativeCore d a : PuncturedSource d) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let x := (extChartAt Completion.surfaceEndModel c) a
  exact fun i =>
    mfderiv Completion.surfaceEndModel (𝓡∂ 2)
      (fun q : NegativeSeam d => (outerNegativeCore d q : PuncturedSource d)) a
      (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel
        (extChartAt Completion.surfaceEndModel c).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (signedProductBasis (outerAngularSign d z₀).sign i)))

private def innerNegativeSignedFrame (z₀ : Circle) (a : NegativeSeam d) :
    Fin 2 → TangentSpace (𝓡∂ 2) (innerNegativeCore d a : PuncturedSource d) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let x := (extChartAt Completion.surfaceEndModel c) a
  exact fun i =>
    mfderiv Completion.surfaceEndModel (𝓡∂ 2)
      (fun q : NegativeSeam d => (innerNegativeCore d q : PuncturedSource d)) a
      (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel
        (extChartAt Completion.surfaceEndModel c).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (signedProductBasis (innerAngularSign d z₀).sign i)))
/-- The explicit outer negative-seam frame is positive in the literal
    original source definition, at every point of the chosen angular region. -/
private theorem outerNegativeSignedFrame_positive (z₀ : Circle) (a : NegativeSeam d)
    (ha : a.val.1 ∈ (outerAngularSign d z₀).region) :
    Completion.PositiveSourceFrame d (outerNegativeCore d a) (outerNegativeSignedFrame d z₀ a) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let e := extChartAt Completion.surfaceEndModel c
  let x := e a
  have hsource : a ∈ e.source :=
    negativeSeam_extChart_source_of_angular d c a ((outerAngularSign d z₀).chart_subset ha)
  have hx : x ∈ e.target := e.map_source hsource
  have hleft : e.symm x = a := e.left_inv hsource
  have hi : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, E2) (outerNegativePlane d) a :=
    (outerNegativePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hp' : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, E2) (outerNegativePlane d) (e.symm x) := by
    simpa [hleft] using hp
  have hplane : mvfderiv Completion.surfaceEndModel (outerNegativePlane d) a =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (outerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun q : NegativeSeam d => (outerNegativeCore d q : PuncturedSource d)) a) := by
    simpa only [outerNegativePlane, Function.comp_def] using!
      (mvfderiv_comp a ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
  have hv : (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
        (outerNegativeCore d a) (outerNegativeSignedFrame d z₀ a i)) =
      (fun i => fderiv ℝ (outerNegativePlane d ∘ e.symm) x
        (signedProductBasis (outerAngularSign d z₀).sign i)) := by
    funext i
    have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (signedProductBasis (outerAngularSign d z₀).sign i)))
      (mvfderiv_comp x hp' hi)
    change mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (outerNegativeCore d a)
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun q : NegativeSeam d => (outerNegativeCore d q : PuncturedSource d)) a
          (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
              (signedProductBasis (outerAngularSign d z₀).sign i)))) = _
    rw [hleft, hplane] at hc
    simpa [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! hc.symm
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _
  rw [hv, signedProductBasis_det]
  have hxcoord : x = (chartAt (Model 1) z₀ a.val.1, (a.val.2 : ℝ)) := by
    simpa only [x, e, c] using! (negativeSeam_extChart_apply d c a)
  have hs := outerAngularSign_all_negative d z₀ a.val.1 ha a.val.2 a.property
  rw [← hxcoord] at hs
  change 0 < (outerAngularSign d z₀).sign * outerNegativeChartCoefficient d c x at hs
  change 0 < (outerAngularSign d z₀).sign * outerNegativeChartCoefficient d c x
  exact hs

/-- The explicit inner negative-seam frame is positive in the literal
    original source definition, at every point of the chosen angular region. -/
private theorem innerNegativeSignedFrame_positive (z₀ : Circle) (a : NegativeSeam d)
    (ha : a.val.1 ∈ (innerAngularSign d z₀).region) :
    Completion.PositiveSourceFrame d (innerNegativeCore d a) (innerNegativeSignedFrame d z₀ a) := by
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let e := extChartAt Completion.surfaceEndModel c
  let x := e a
  have hsource : a ∈ e.source :=
    negativeSeam_extChart_source_of_angular d c a ((innerAngularSign d z₀).chart_subset ha)
  have hx : x ∈ e.target := e.map_source hsource
  have hleft : e.symm x = a := e.left_inv hsource
  have hi : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, E2) (innerNegativePlane d) a :=
    (innerNegativePlane_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hp' : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, E2) (innerNegativePlane d) (e.symm x) := by
    simpa [hleft] using hp
  have hplane : mvfderiv Completion.surfaceEndModel (innerNegativePlane d) a =
      (mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (innerNegativeCore d a)).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun q : NegativeSeam d => (innerNegativeCore d q : PuncturedSource d)) a) := by
    simpa only [innerNegativePlane, Function.comp_def] using!
      (mvfderiv_comp a ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp))
        ((inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)))
  have hv : (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
        (innerNegativeCore d a) (innerNegativeSignedFrame d z₀ a i)) =
      (fun i => fderiv ℝ (innerNegativePlane d ∘ e.symm) x
        (signedProductBasis (innerAngularSign d z₀).sign i)) := by
    funext i
    have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (signedProductBasis (innerAngularSign d z₀).sign i)))
      (mvfderiv_comp x hp' hi)
    change mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) (innerNegativeCore d a)
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2)
          (fun q : NegativeSeam d => (innerNegativeCore d q : PuncturedSource d)) a
          (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
              (signedProductBasis (innerAngularSign d z₀).sign i)))) = _
    rw [hleft, hplane] at hc
    simpa [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! hc.symm
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _
  rw [hv, signedProductBasis_det]
  have hxcoord : x = (chartAt (Model 1) z₀ a.val.1, (a.val.2 : ℝ)) := by
    simpa only [x, e, c] using! (negativeSeam_extChart_apply d c a)
  have hs := innerAngularSign_all_negative d z₀ a.val.1 ha a.val.2 a.property
  rw [← hxcoord] at hs
  change 0 < (innerAngularSign d z₀).sign * innerNegativeChartCoefficient d c x at hs
  change 0 < (innerAngularSign d z₀).sign * innerNegativeChartCoefficient d c x
  exact hs

/-- On the actual negative strip, the completed quotient seam chart and
    the original negative-seam chart are the same product coordinates. -/
private theorem outerSeamChart_negative_coordinates (z₀ : Circle) (a : NegativeSeam d) :
    outerSourceSeamChart d (z₀, referenceSeamTime d)
        (Completion.surfaceCore d (outerNegativeCore d a)) =
      productToModel2 (extChartAt Completion.surfaceEndModel
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a) := by
  have heq : Completion.surfaceCore d (outerNegativeCore d a) =
      Completion.outerSurfaceSeam d a.val := by
    simpa [surfaceInteriorMap] using outer_negative_identification d a
  have hcoord : extChartAt Completion.surfaceEndModel
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a =
      (chartAt (Model 1) z₀ a.val.1, (a.val.2 : ℝ)) := by
    simpa only using! (negativeSeam_extChart_apply d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a)
  rw [heq, hcoord]
  simp only [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
  change productToModel2 (chartAt (ModelProd (Model 1) ℝ)
    (z₀, referenceSeamTime d) a.val) = _
  rw [native_seam_chart_apply d]

private theorem innerSeamChart_negative_coordinates (z₀ : Circle) (a : NegativeSeam d) :
    innerSourceSeamChart d (z₀, referenceSeamTime d)
        (Completion.surfaceCore d (innerNegativeCore d a)) =
      productToModel2 (extChartAt Completion.surfaceEndModel
        (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a) := by
  have heq : Completion.surfaceCore d (innerNegativeCore d a) =
      Completion.innerSurfaceSeam d a.val := by
    simpa [surfaceInteriorMap] using inner_negative_identification d a
  have hcoord : extChartAt Completion.surfaceEndModel
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a =
      (chartAt (Model 1) z₀ a.val.1, (a.val.2 : ℝ)) := by
    simpa only using! (negativeSeam_extChart_apply d
      (⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩ : NegativeSeam d) a)
  rw [heq, hcoord]
  simp only [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
  change productToModel2 (chartAt (ModelProd (Model 1) ℝ)
    (z₀, referenceSeamTime d) a.val) = _
  rw [native_seam_chart_apply d]

/-- The actual quotient chart maps the B97 push of the explicit original
    negative-seam frame to the chosen signed ordered coordinate frame. -/
private theorem outerSignedFrame_quotient_coordinates (z₀ : Circle)
    (a : NegativeSeam d) (ha : a.val.1 ∈ (outerAngularSign d z₀).region) (i : Fin 2) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    let p := (outerNegativeCore d a : PuncturedSource d)
    let chart := outerSourceSeamChart d (z₀, referenceSeamTime d)
    mvfderiv (𝓡 2) (chart.extend (𝓡 2)) (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        (outerNegativeSignedFrame d z₀ a i)) =
      productToModel2 (signedProductBasis (outerAngularSign d z₀).sign i) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let e := extChartAt Completion.surfaceEndModel c
  let x := e a
  let p : PuncturedSource d := outerNegativeCore d a
  let chart := outerSourceSeamChart d c.val
  have hsource0 : a ∈ e.source :=
    negativeSeam_extChart_source_of_angular d c a ((outerAngularSign d z₀).chart_subset ha)
  have hx : x ∈ e.target := e.map_source hsource0
  have hleft : e.symm x = a := e.left_inv hsource0
  have hnative : a.val ∈ (chartAt (ModelProd (Model 1) ℝ) c.val).source := by
    have ha' : a ∈ (chartAt (ModelProd (Model 1) ℝ) c).source := by
      simpa only [e, extChartAt_source] using hsource0
    change a ∈ ((chartAt (ModelProd (Model 1) ℝ) c.val).subtypeRestr
      (s := negativeSeamOpen d) (⟨c⟩ : Nonempty (negativeSeamOpen d))).source at ha'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at ha'
    exact ha'
  have hsource : Completion.surfaceCore d p ∈ chart.source := by
    have hseam : Completion.outerSurfaceSeam d a.val ∈ chart.source := by
      rw [show chart = outerSourceSeamChart d c.val by rfl, outerSourceSeamChart,
        OpenPartialHomeomorph.lift_openEmbedding_source]
      refine ⟨a.val, ?_, rfl⟩
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hnative, ?_⟩
      exact Set.mem_univ _
    have heq : Completion.surfaceCore d p = Completion.outerSurfaceSeam d a.val := by
      simpa [p, surfaceInteriorMap] using outer_negative_identification d a
    rw [heq]
    exact hseam
  have hm : chart ∈ IsManifold.maximalAtlas (𝓡 2) 1 (Completion.Surface d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 2) (by simp)) (S.outer_charts c.val)
  have hchartMD := chart.mdifferentiableAt_extend hm hsource
  have hcoreMD : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p :=
    S.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hnegMD : MDifferentiableAt Completion.surfaceEndModel (𝓡∂ 2)
      (fun q : NegativeSeam d => (outerNegativeCore d q : PuncturedSource d)) a :=
    (outer_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hinvMD : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  let F : NegativeSeam d → Model 2 := fun w =>
    (chart.extend (𝓡 2)) (Completion.surfaceCore d (outerNegativeCore d w : PuncturedSource d))
  have hFMD : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2) F a :=
    hchartMD.comp a (hcoreMD.comp a hnegMD)
  have heq : (F ∘ e.symm) =ᶠ[𝓝 x] (fun y => productToModel2 y) := by
    filter_upwards [(isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx] with y hy
    simp only [Function.comp_apply, F, chart, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
    rw [outerSeamChart_negative_coordinates d z₀ (e.symm y), e.right_inv hy]
  have hfderiv : fderiv ℝ (F ∘ e.symm) x = productToModel2.toContinuousLinearMap := by
    rw [heq.fderiv_eq]
    exact productToModel2.toContinuousLinearMap.hasFDerivAt.fderiv
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
    (signedProductBasis (outerAngularSign d z₀).sign i)
  have hFMD' : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2) F (e.symm x) := by
    rw [hleft]
    exact hFMD
  have hpoint := mvfderiv_comp_apply x hFMD' hinvMD u
  rw [mvfderiv_eq_fderiv, hfderiv] at hpoint
  let g : NegativeSeam d → PuncturedSource d := fun q => outerNegativeCore d q
  have hinner : mfderiv Completion.surfaceEndModel (𝓡 2)
      (Completion.surfaceCore d ∘ g) a =
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2) g a) := by
    simpa only [g, p] using! (mfderiv_comp a hcoreMD hnegMD)
  have hchain := mvfderiv_comp_apply a hchartMD (hcoreMD.comp a hnegMD)
    (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u)
  change mvfderiv Completion.surfaceEndModel F a
      (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u) =
    mvfderiv (𝓡 2) (chart.extend (𝓡 2)) (Completion.surfaceCore d p)
      (mfderiv Completion.surfaceEndModel (𝓡 2) (Completion.surfaceCore d ∘ g) a
        (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u)) at hchain
  rw [hinner] at hchain
  rw [hleft] at hpoint
  simpa [F, g, u, outerNegativeSignedFrame, Function.comp_def, c, e, x, p, chart,
    ContinuousLinearMap.comp_apply] using! hchain.symm.trans hpoint.symm

/-- The actual quotient chart maps the B97 push of the explicit original
    negative-seam frame to the chosen signed ordered coordinate frame. -/
private theorem innerSignedFrame_quotient_coordinates (z₀ : Circle)
    (a : NegativeSeam d) (ha : a.val.1 ∈ (innerAngularSign d z₀).region) (i : Fin 2) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    let p := (innerNegativeCore d a : PuncturedSource d)
    let chart := innerSourceSeamChart d (z₀, referenceSeamTime d)
    mvfderiv (𝓡 2) (chart.extend (𝓡 2)) (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        (innerNegativeSignedFrame d z₀ a i)) =
      productToModel2 (signedProductBasis (innerAngularSign d z₀).sign i) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let c : NegativeSeam d := ⟨(z₀, referenceSeamTime d), referenceSeamTime_negative d⟩
  let e := extChartAt Completion.surfaceEndModel c
  let x := e a
  let p : PuncturedSource d := innerNegativeCore d a
  let chart := innerSourceSeamChart d c.val
  have hsource0 : a ∈ e.source :=
    negativeSeam_extChart_source_of_angular d c a ((innerAngularSign d z₀).chart_subset ha)
  have hx : x ∈ e.target := e.map_source hsource0
  have hleft : e.symm x = a := e.left_inv hsource0
  have hnative : a.val ∈ (chartAt (ModelProd (Model 1) ℝ) c.val).source := by
    have ha' : a ∈ (chartAt (ModelProd (Model 1) ℝ) c).source := by
      simpa only [e, extChartAt_source] using hsource0
    change a ∈ ((chartAt (ModelProd (Model 1) ℝ) c.val).subtypeRestr
      (s := negativeSeamOpen d) (⟨c⟩ : Nonempty (negativeSeamOpen d))).source at ha'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at ha'
    exact ha'
  have hsource : Completion.surfaceCore d p ∈ chart.source := by
    have hseam : Completion.innerSurfaceSeam d a.val ∈ chart.source := by
      rw [show chart = innerSourceSeamChart d c.val by rfl, innerSourceSeamChart,
        OpenPartialHomeomorph.lift_openEmbedding_source]
      refine ⟨a.val, ?_, rfl⟩
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hnative, ?_⟩
      exact Set.mem_univ _
    have heq : Completion.surfaceCore d p = Completion.innerSurfaceSeam d a.val := by
      simpa [p, surfaceInteriorMap] using inner_negative_identification d a
    rw [heq]
    exact hseam
  have hm : chart ∈ IsManifold.maximalAtlas (𝓡 2) 1 (Completion.Surface d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 2) (by simp)) (S.inner_charts c.val)
  have hchartMD := chart.mdifferentiableAt_extend hm hsource
  have hcoreMD : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p :=
    S.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hnegMD : MDifferentiableAt Completion.surfaceEndModel (𝓡∂ 2)
      (fun q : NegativeSeam d => (innerNegativeCore d q : PuncturedSource d)) a :=
    (inner_negative_core_val_smooth d).contMDiffAt.mdifferentiableAt (by simp)
  have hinvMD : MDifferentiableAt 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := Completion.surfaceEndModel) (n := ∞) c x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx)).mdifferentiableAt (by simp)
  let F : NegativeSeam d → Model 2 := fun w =>
    (chart.extend (𝓡 2)) (Completion.surfaceCore d (innerNegativeCore d w : PuncturedSource d))
  have hFMD : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2) F a :=
    hchartMD.comp a (hcoreMD.comp a hnegMD)
  have heq : (F ∘ e.symm) =ᶠ[𝓝 x] (fun y => productToModel2 y) := by
    filter_upwards [(isOpen_extChartAt_target (I := Completion.surfaceEndModel) c).mem_nhds hx] with y hy
    simp only [Function.comp_apply, F, chart, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
    rw [innerSeamChart_negative_coordinates d z₀ (e.symm y), e.right_inv hy]
  have hfderiv : fderiv ℝ (F ∘ e.symm) x = productToModel2.toContinuousLinearMap := by
    rw [heq.fderiv_eq]
    exact productToModel2.toContinuousLinearMap.hasFDerivAt.fderiv
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
    (signedProductBasis (innerAngularSign d z₀).sign i)
  have hFMD' : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2) F (e.symm x) := by
    rw [hleft]
    exact hFMD
  have hpoint := mvfderiv_comp_apply x hFMD' hinvMD u
  rw [mvfderiv_eq_fderiv, hfderiv] at hpoint
  let g : NegativeSeam d → PuncturedSource d := fun q => innerNegativeCore d q
  have hinner : mfderiv Completion.surfaceEndModel (𝓡 2)
      (Completion.surfaceCore d ∘ g) a =
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p).comp
        (mfderiv Completion.surfaceEndModel (𝓡∂ 2) g a) := by
    simpa only [g, p] using! (mfderiv_comp a hcoreMD hnegMD)
  have hchain := mvfderiv_comp_apply a hchartMD (hcoreMD.comp a hnegMD)
    (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u)
  change mvfderiv Completion.surfaceEndModel F a
      (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u) =
    mvfderiv (𝓡 2) (chart.extend (𝓡 2)) (Completion.surfaceCore d p)
      (mfderiv Completion.surfaceEndModel (𝓡 2) (Completion.surfaceCore d ∘ g) a
        (mfderiv 𝓘(ℝ, Model 1 × ℝ) Completion.surfaceEndModel e.symm x u)) at hchain
  rw [hinner] at hchain
  rw [hleft] at hpoint
  simpa [F, g, u, innerNegativeSignedFrame, Function.comp_def, c, e, x, p, chart,
    ContinuousLinearMap.comp_apply] using! hchain.symm.trans hpoint.symm

end ExplicitNegativeFrames

/-- Near any point in the first actual outer chart target, the quotient
    transition is the original angular transition times identity in time. -/
private theorem outerSeamTransition_eventually {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) (x : E2)
    (hx : x ∈ (outerSourceSeamChart d p).target) :
    (fun y => outerSourceSeamChart d q ((outerSourceSeamChart d p).symm y)) =ᶠ[𝓝 x]
      (fun y => productToModel2
        (chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm (productToModel2.symm y).1),
          (productToModel2.symm y).2)) := by
  filter_upwards [((outerSourceSeamChart d p).open_target.mem_nhds hx)] with y hy
  have hynative : productToModel2.symm y ∈ (chartAt (ModelProd (Model 1) ℝ) p).target := by
    simpa [outerSourceSeamChart, OpenPartialHomeomorph.trans_target] using hy
  have hf := native_seam_transition_formula d p q (productToModel2.symm y) hynative
  have htrans := congrArg (fun e : OpenPartialHomeomorph E2 E2 => e y)
    (outerSeamChart_transition_exact d p q)
  change outerSourceSeamChart d q ((outerSourceSeamChart d p).symm y) =
    productToModel2 (chartAt (ModelProd (Model 1) ℝ) q
      ((chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm y))) at htrans
  rw [hf] at htrans
  exact htrans

private theorem innerSeamTransition_eventually {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) (x : E2)
    (hx : x ∈ (innerSourceSeamChart d p).target) :
    (fun y => innerSourceSeamChart d q ((innerSourceSeamChart d p).symm y)) =ᶠ[𝓝 x]
      (fun y => productToModel2
        (chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm (productToModel2.symm y).1),
          (productToModel2.symm y).2)) := by
  filter_upwards [((innerSourceSeamChart d p).open_target.mem_nhds hx)] with y hy
  have hynative : productToModel2.symm y ∈ (chartAt (ModelProd (Model 1) ℝ) p).target := by
    simpa [innerSourceSeamChart, OpenPartialHomeomorph.trans_target] using hy
  have hf := native_seam_transition_formula d p q (productToModel2.symm y) hynative
  have htrans := congrArg (fun e : OpenPartialHomeomorph E2 E2 => e y)
    (innerSeamChart_transition_exact d p q)
  change innerSourceSeamChart d q ((innerSourceSeamChart d p).symm y) =
    productToModel2 (chartAt (ModelProd (Model 1) ℝ) q
      ((chartAt (ModelProd (Model 1) ℝ) p).symm (productToModel2.symm y))) at htrans
  rw [hf] at htrans
  exact htrans

private theorem outerSeamTransition_det_time_independent {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) (u : Model 1) (t : ℝ)
    (hx : productToModel2 (u, t) ∈ (outerSourceSeamChart d p).target)
    (hf : DifferentiableAt ℝ (fun v : Model 1 => chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)) u) :
    LinearMap.det (fderiv ℝ (fun y => outerSourceSeamChart d q ((outerSourceSeamChart d p).symm y))
      (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ (fun v : Model 1 => chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)) u).toLinearMap := by
  let f : Model 1 → Model 1 := fun v =>
    chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)
  let F : E2 → E2 := fun y =>
    outerSourceSeamChart d q ((outerSourceSeamChart d p).symm y)
  let G : E2 → E2 := fun y =>
    productToModel2 (f (productToModel2.symm y).1, (productToModel2.symm y).2)
  have heq : F =ᶠ[𝓝 (productToModel2 (u, t))] G := by
    exact outerSeamTransition_eventually d p q (productToModel2 (u, t)) hx
  have hd : fderiv ℝ F (productToModel2 (u, t)) =
      fderiv ℝ G (productToModel2 (u, t)) := heq.fderiv_eq
  have hdet : LinearMap.det (fderiv ℝ F (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ G (productToModel2 (u, t))).toLinearMap :=
    congrArg (fun L : E2 →L[ℝ] E2 => LinearMap.det L.toLinearMap) hd
  have hf' : DifferentiableAt ℝ f u := hf
  have hprod : LinearMap.det (fderiv ℝ G (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ f u).toLinearMap :=
    conjugated_product_transition_det f u t hf'
  exact hdet.trans hprod

private theorem innerSeamTransition_det_time_independent {K : Representative} (d : ImmersedDisk K)
    (p q : Circle × Completion.SeamTime d) (u : Model 1) (t : ℝ)
    (hx : productToModel2 (u, t) ∈ (innerSourceSeamChart d p).target)
    (hf : DifferentiableAt ℝ (fun v : Model 1 => chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)) u) :
    LinearMap.det (fderiv ℝ (fun y => innerSourceSeamChart d q ((innerSourceSeamChart d p).symm y))
      (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ (fun v : Model 1 => chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)) u).toLinearMap := by
  let f : Model 1 → Model 1 := fun v =>
    chartAt (Model 1) q.1 ((chartAt (Model 1) p.1).symm v)
  let F : E2 → E2 := fun y =>
    innerSourceSeamChart d q ((innerSourceSeamChart d p).symm y)
  let G : E2 → E2 := fun y =>
    productToModel2 (f (productToModel2.symm y).1, (productToModel2.symm y).2)
  have heq : F =ᶠ[𝓝 (productToModel2 (u, t))] G := by
    exact innerSeamTransition_eventually d p q (productToModel2 (u, t)) hx
  have hd : fderiv ℝ F (productToModel2 (u, t)) =
      fderiv ℝ G (productToModel2 (u, t)) := heq.fderiv_eq
  have hdet : LinearMap.det (fderiv ℝ F (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ G (productToModel2 (u, t))).toLinearMap :=
    congrArg (fun L : E2 →L[ℝ] E2 => LinearMap.det L.toLinearMap) hd
  have hf' : DifferentiableAt ℝ f u := hf
  have hprod : LinearMap.det (fderiv ℝ G (productToModel2 (u, t))).toLinearMap =
      LinearMap.det (fderiv ℝ f u).toLinearMap :=
    conjugated_product_transition_det f u t hf'
  exact hdet.trans hprod

/-- The actual Circle angular coordinate change is differentiable at each
    common angular-chart point. -/
private theorem angularTransition_differentiable (z₁ z₂ z : Circle)
    (h₁ : z ∈ (chartAt (Model 1) z₁).source) (h₂ : z ∈ (chartAt (Model 1) z₂).source) :
    DifferentiableAt ℝ (fun v : Model 1 => chartAt (Model 1) z₂ ((chartAt (Model 1) z₁).symm v))
      (chartAt (Model 1) z₁ z) := by
  let e := (chartAt (Model 1) z₁).symm ≫ₕ chartAt (Model 1) z₂
  have hx : chartAt (Model 1) z₁ z ∈ e.source := by
    refine ⟨(chartAt (Model 1) z₁).map_source h₁, ?_⟩
    simpa [(chartAt (Model 1) z₁).left_inv h₁] using h₂
  have hsmooth : ContDiffOn ℝ ∞
      (fun v : Model 1 => chartAt (Model 1) z₂ ((chartAt (Model 1) z₁).symm v)) e.source := by
    simpa [e, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def] using
      (contDiffOn_ext_coord_change (I := 𝓡 1) (n := ∞) z₂ z₁)
  exact (hsmooth.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)

private theorem outerSeamChart_on_seam {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) (z : Circle) (t : Completion.SeamTime d) :
    outerSourceSeamChart d p (Completion.outerSurfaceSeam d (z, t)) =
      productToModel2 (chartAt (Model 1) p.1 z, (t : ℝ)) := by
  simp only [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
  change productToModel2 (chartAt (ModelProd (Model 1) ℝ) p (z, t)) = _
  rw [native_seam_chart_apply d]

private theorem innerSeamChart_on_seam {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) (z : Circle) (t : Completion.SeamTime d) :
    innerSourceSeamChart d p (Completion.innerSurfaceSeam d (z, t)) =
      productToModel2 (chartAt (Model 1) p.1 z, (t : ℝ)) := by
  simp only [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.trans_apply]
  change productToModel2 (chartAt (ModelProd (Model 1) ℝ) p (z, t)) = _
  rw [native_seam_chart_apply d]

private abbrev SurfaceChartIndex {K : Representative} (d : ImmersedDisk K) :=
  InteriorCarrier 2 (PuncturedSource d) ⊕
    ((Circle × Completion.SeamTime d) ⊕ (Circle × Completion.SeamTime d))

private def surfaceIndexedChart {K : Representative} (d : ImmersedDisk K) :
    SurfaceChartIndex d → OpenPartialHomeomorph (Completion.Surface d) (Model 2)
  | .inl p => coreInteriorChart d p
  | .inr (.inl p) => outerSourceSeamChart d p
  | .inr (.inr p) => innerSourceSeamChart d p

private theorem surface_core_mem_chart {K : Representative} (d : ImmersedDisk K)
    (p : InteriorCarrier 2 (PuncturedSource d)) :
    surfaceInteriorMap d p ∈ (coreInteriorChart d p).source := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  rw [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨p, mem_chart_source (Model 2) p, rfl⟩

private theorem surface_outer_mem_chart {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) :
    Completion.outerSurfaceSeam d p ∈ (outerSourceSeamChart d p).source := by
  rw [outerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

private theorem surface_inner_mem_chart {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) :
    Completion.innerSurfaceSeam d p ∈ (innerSourceSeamChart d p).source := by
  rw [innerSourceSeamChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨p, ?_, rfl⟩
  simp [OpenPartialHomeomorph.trans_source, mem_chart_source]

/-- The literal core and both seam chart families cover every actual point.
    This alone does not furnish coherent signs on their overlaps. -/
private theorem surface_chart_cover {K : Representative} (d : ImmersedDisk K)
    (q : Completion.Surface d) :
    ∃ i : SurfaceChartIndex d, q ∈ (surfaceIndexedChart d i).source := by
  rcases (completion_chart_cover d).2 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let p' : InteriorCarrier 2 (PuncturedSource d) :=
      ⟨p, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact ⟨.inl p', surface_core_mem_chart d p'⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inl p), surface_outer_mem_chart d p⟩
  · obtain ⟨p, rfl⟩ := h
    exact ⟨.inr (.inr p), surface_inner_mem_chart d p⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:CHART_COVER:NOT_PASS"; e.flush

/-- Every chart in the actual covering belongs to the selected atlas's maximal
    smooth atlas; this connects the cover to B89 rather than a fresh atlas. -/
private theorem surface_indexed_chart_maximal {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ i : SurfaceChartIndex d,
      surfaceIndexedChart d i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro i
  cases i with
  | inl p => exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).core_charts p
  | inr p =>
    cases p with
    | inl q => exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).outer_charts q
    | inr q => exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).inner_charts q

/-- Each actual indexed chart has a surjective tangent derivative on its
    source, using the selected B89 maximal atlas. -/
private theorem surface_indexed_chart_mfderiv_surjective {K : Representative}
    (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (i : SurfaceChartIndex d) (p : Completion.Surface d),
      p ∈ (surfaceIndexedChart d i).source →
      Function.Surjective (mfderiv (𝓡 2) 𝓘(ℝ, E2) (surfaceIndexedChart d i) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro i p hp
  have he := surface_indexed_chart_maximal d i
  have hd : (surfaceIndexedChart d i).MDifferentiable (𝓡 2) 𝓘(ℝ, E2) := by
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)
  exact hd.mfderiv_surjective hp

/-- Subordinate partition on the literal quotient and chosen B89 atlas.
    The signed-chart open cover used here still has to be constructed. -/
private theorem surface_partition_exists {K : Representative} (d : ImmersedDisk K)
    (ι : Type) (U : ι → Set (Completion.Surface d))
    (ho : ∀ i, IsOpen (U i)) (hU : univ ⊆ ⋃ i, U i) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∃ f : SmoothPartitionOfUnity ι (𝓡 2) (Completion.Surface d) univ,
      f.IsSubordinate U := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let htop := CompletionAttachTopology.completed_original_spaces d
  letI : T2Space (Completion.Surface d) := htop.2.2.1
  letI : SecondCountableTopology (Completion.Surface d) := htop.2.2.2
  letI : LocallyCompactSpace (Completion.Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) (Completion.Surface d)
  letI : SigmaCompactSpace (Completion.Surface d) := inferInstance
  exact SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ U ho hU

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:PARTITION:NOT_PASS"; e.flush

/-- An actual partition subordinate to the literal B89 chart family.
    It is not yet subordinate to a positive signed refinement. -/
private theorem surface_chart_partition_exists {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∃ f : SmoothPartitionOfUnity (SurfaceChartIndex d) (𝓡 2) (Completion.Surface d) univ,
      f.IsSubordinate (fun i => (surfaceIndexedChart d i).source) := by
  apply surface_partition_exists d (SurfaceChartIndex d)
    (fun i => (surfaceIndexedChart d i).source)
  · intro i
    exact (surfaceIndexedChart d i).open_source
  · intro p hp
    obtain ⟨i, hi⟩ := surface_chart_cover d p
    exact mem_iUnion.mpr ⟨i, hi⟩

/-- Actual selected-atlas chart transition domain and its smooth coordinate
    map; this is the input for the chartFrame/Jacobian identity. -/
private def surfaceChartOverlap {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    Completion.Surface d → Set (Model 2) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  exact fun a => (extChartAt (𝓡 2) a).target ∩
    (extChartAt (𝓡 2) a).symm ⁻¹' e.source

private theorem surfaceChartOverlap_open {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ a, IsOpen (surfaceChartOverlap d e a) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  dsimp only
  intro a
  simpa only [surfaceChartOverlap] using
    (continuousOn_extChartAt_symm (I := 𝓡 2) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) e.open_source

private theorem surfaceChart_transition_smooth {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ a, ContDiffOn ℝ ∞ (e ∘ (extChartAt (𝓡 2) a).symm)
      (surfaceChartOverlap d e a) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he a
  have ha : ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ e e.source := by
    simpa using (contMDiffOn_of_mem_maximalAtlas he)
  have hb : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ (extChartAt (𝓡 2) a).symm
      (surfaceChartOverlap d e a) :=
    (contMDiffOn_extChartAt_symm a).mono (by
      intro x hx
      change x ∈ (extChartAt (𝓡 2) a).target ∩
        (extChartAt (𝓡 2) a).symm ⁻¹' e.source at hx
      exact hx.1)
  apply ContMDiffOn.contDiffOn
  exact ha.comp hb (by
    intro x hx
    change x ∈ (extChartAt (𝓡 2) a).target ∩
      (extChartAt (𝓡 2) a).symm ⁻¹' e.source at hx
    exact hx.2)

/-- Literal signed coordinate form, zero outside the given actual chart source.
    A coherent choice of signs and a signed refinement are not constructed here. -/
private def surfaceChartForm {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    (p : Completion.Surface d) →
      ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) := by
  classical
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  dsimp only
  intro p
  exact if p ∈ e.source then
    sgn • orderedE2Form.compContinuousLinearMap (mfderiv (𝓡 2) 𝓘(ℝ, E2) e p)
  else 0

private theorem surfaceChartForm_apply_of_mem {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : Completion.Surface d) (hp : p ∈ e.source)
      (v : Fin 2 → TangentSpace (𝓡 2) p),
      surfaceChartForm d e sgn p v =
        sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
          (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  dsimp only
  intro p hp v
  have hcomp : (orderedE2Form.compContinuousLinearMap
      (mfderiv (𝓡 2) 𝓘(ℝ, E2) e p)) v =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e p (v i)) := by
    change orderedE2Form
      (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e p (v i)) = _
    exact orderedE2Form_apply _
  simp only [surfaceChartForm, id_eq, hp, ↓reduceIte,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hcomp]

/-- On the genuine overlap, actual chartFrame evaluation of the signed
    local form is the signed determinant of the chart transition derivative. -/
private theorem surfaceChartForm_frame_eq_jacobian {K : Representative}
    (d : ImmersedDisk K) (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2))
    (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ (a : Completion.Surface d) (x : Model 2), x ∈ surfaceChartOverlap d e a →
      surfaceChartForm d e sgn ((extChartAt (𝓡 2) a).symm x) (chartFrame a x) =
        sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
          (fun i => fderiv ℝ (e ∘ (extChartAt (𝓡 2) a).symm) x
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he a x hx
  have hp : (extChartAt (𝓡 2) a).symm x ∈ e.source := hx.2
  have h_e : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) e ((extChartAt (𝓡 2) a).symm x) :=
    (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have h_inv : MDifferentiableAt 𝓘(ℝ, Model 2) (𝓡 2)
      (extChartAt (𝓡 2) a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) a x hx.1).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) a).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hv : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e
      ((extChartAt (𝓡 2) a).symm x) (chartFrame a x i)) =
      (fun i => fderiv ℝ (e ∘ (extChartAt (𝓡 2) a).symm) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    funext i
    let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have hu : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u =
        EuclideanSpace.basisFun (Fin 2) ℝ i := by
      dsimp only [u]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
    have hc := mvfderiv_comp_apply x h_e h_inv u
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (e ∘ (extChartAt (𝓡 2) a).symm) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u) =
      mvfderiv (𝓡 2) e ((extChartAt (𝓡 2) a).symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x u) at hc
    rw [hu] at hc
    change fderiv ℝ (e ∘ (extChartAt (𝓡 2) a).symm) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv (𝓡 2) 𝓘(ℝ, E2) e ((extChartAt (𝓡 2) a).symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x u) at hc
    change (mfderiv (𝓡 2) 𝓘(ℝ, E2) e ((extChartAt (𝓡 2) a).symm x)
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) (extChartAt (𝓡 2) a).symm x u) : E2) =
      fderiv ℝ (e ∘ (extChartAt (𝓡 2) a).symm) x (EuclideanSpace.basisFun (Fin 2) ℝ i)
    exact hc.symm
  rw [surfaceChartForm_apply_of_mem d e sgn _ hp, hv]

/-- The exact B104 chartFrame local coefficient smoothness for an actual
    selected maximal chart; any open signed refinement is obtained by restriction. -/
private theorem surfaceChartForm_coefficients_smooth {K : Representative}
    (d : ImmersedDisk K) (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2))
    (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ a : Completion.Surface d,
      ContDiffOn ℝ ∞
        (fun x : Model 2 => surfaceChartForm d e sgn
          ((extChartAt (𝓡 2) a).symm x) (chartFrame a x))
        (surfaceChartOverlap d e a) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he a
  have htransition := surfaceChart_transition_smooth d e he a
  have hopen := surfaceChartOverlap_open d e a
  have hdet := smooth_transition_det (e ∘ (extChartAt (𝓡 2) a).symm)
    (surfaceChartOverlap d e a) hopen htransition
  apply (contDiffOn_const.mul hdet).congr
  intro x hx
  exact surfaceChartForm_frame_eq_jacobian d e sgn he a x hx

/-- Coordinate basis from an arbitrary actual selected maximal chart. -/
private def surfaceFixedChartFrame {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (x : E2) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    Fin 2 → TangentSpace (𝓡 2) (e.symm x) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  exact fun i => mfderiv 𝓘(ℝ, E2) (𝓡 2) e.symm x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))

/-- Evaluation of a second signed chart form in a first fixed chart frame
    is the determinant of the literal chart transition. -/
private theorem surfaceChartForm_eval_fixedChart {K : Representative} (d : ImmersedDisk K)
    (e₁ e₂ : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    e₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ (x : E2), x ∈ e₁.target → e₁.symm x ∈ e₂.source →
      surfaceChartForm d e₂ sgn (e₁.symm x) (surfaceFixedChartFrame d e₁ x) =
        sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
          (fun i => fderiv ℝ (e₂ ∘ e₁.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he₁ he₂ x hx hq
  have h₂ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) e₂ (e₁.symm x) :=
    (contMDiffAt_of_mem_maximalAtlas he₂ hq).mdifferentiableAt (by simp)
  have h₁ : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) e₁.symm x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he₁ x hx).contMDiffAt
      (e₁.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hv : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e₂ (e₁.symm x)
      (surfaceFixedChartFrame d e₁ x i)) =
      (fun i => fderiv ℝ (e₂ ∘ e₁.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    funext i
    let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have hu : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u =
        EuclideanSpace.basisFun (Fin 2) ℝ i := by
      dsimp only [u]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
    have hc := mvfderiv_comp_apply x h₂ h₁ u
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (e₂ ∘ e₁.symm) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u) =
      mvfderiv (𝓡 2) e₂ (e₁.symm x)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) e₁.symm x u) at hc
    rw [hu] at hc
    change fderiv ℝ (e₂ ∘ e₁.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv (𝓡 2) 𝓘(ℝ, E2) e₂ (e₁.symm x)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) e₁.symm x u) at hc
    change (mfderiv (𝓡 2) 𝓘(ℝ, E2) e₂ (e₁.symm x)
        (mfderiv 𝓘(ℝ, E2) (𝓡 2) e₁.symm x u) : E2) =
      fderiv ℝ (e₂ ∘ e₁.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ i)
    exact hc.symm
  rw [surfaceChartForm_apply_of_mem d e₂ sgn _ hq, hv]

private theorem surfaceChartForm_eval_fixedChart_det {K : Representative} (d : ImmersedDisk K)
    (e₁ e₂ : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    e₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ (x : E2), x ∈ e₁.target → e₁.symm x ∈ e₂.source →
      surfaceChartForm d e₂ sgn (e₁.symm x) (surfaceFixedChartFrame d e₁ x) =
        sgn * LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x).toLinearMap := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he₁ he₂ x hx hq
  rw [surfaceChartForm_eval_fixedChart d e₁ e₂ sgn he₁ he₂ x hx hq]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change sgn * b.det ((fderiv ℝ (e₂ ∘ e₁.symm) x).toLinearMap ∘ b) = _
  rw [b.det_comp, b.det_self, mul_one]

private theorem surfaceChartForm_eval_ownFixedChart {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    ∀ x : E2, x ∈ e.target →
      surfaceChartForm d e sgn (e.symm x) (surfaceFixedChartFrame d e x) = sgn := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he x hx
  have heq : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hderiv : fderiv ℝ (e ∘ e.symm) x = ContinuousLinearMap.id ℝ E2 := by
    rw [heq.fderiv_eq]
    exact (hasFDerivAt_id x).fderiv
  rw [surfaceChartForm_eval_fixedChart_det d e e sgn he he x hx (e.map_target hx), hderiv]
  simp

private theorem surfaceChartForm_of_not_mem {K : Representative} (d : ImmersedDisk K)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : Completion.Surface d), p ∉ e.source → surfaceChartForm d e sgn p = 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  dsimp only
  intro p hp
  simp [surfaceChartForm, hp]

/-- A signed actual indexed chart form is nonzero at every point in its source. -/
private theorem surfaceIndexedChartForm_nonzero {K : Representative}
    (d : ImmersedDisk K) (i : SurfaceChartIndex d) (sgn : ℝ) (hs : sgn ≠ 0) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ p : Completion.Surface d, p ∈ (surfaceIndexedChart d i).source →
      surfaceChartForm d (surfaceIndexedChart d i) sgn p ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro p hp
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let f := mfderiv (𝓡 2) 𝓘(ℝ, E2) (surfaceIndexedChart d i) p
  have hf := surface_indexed_chart_mfderiv_surjective d i p hp
  choose v hv using fun j : Fin 2 => hf (b j)
  have heq : (fun j => f (v j)) = b := funext hv
  have hvform : surfaceChartForm d (surfaceIndexedChart d i) sgn p v = sgn := by
    rw [surfaceChartForm_apply_of_mem d (surfaceIndexedChart d i) sgn p hp v]
    change sgn * b.det (fun j => f (v j)) = sgn
    rw [heq, b.det_self, mul_one]
  intro hz
  have : surfaceChartForm d (surfaceIndexedChart d i) sgn p v = 0 := by rw [hz]; rfl
  exact hs (hvform.symm.trans this)

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:LOCAL_FORM:NOT_PASS"; e.flush

/-- Actual signed seam domains and local forms, built from the proved-choice
    angular neighborhoods and the original B89 seam charts. -/
private def outerSignedDomain {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Set (Completion.Surface d) := outerSeamTube d (outerAngularSign d z).region
private def innerSignedDomain {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Set (Completion.Surface d) := innerSeamTube d (innerAngularSign d z).region

private theorem outerSignedDomain_open {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    IsOpen (outerSignedDomain d z) :=
  outerSeamTube_isOpen d _ (outerAngularSign d z).region_open
private theorem innerSignedDomain_open {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    IsOpen (innerSignedDomain d z) :=
  innerSeamTube_isOpen d _ (innerAngularSign d z).region_open

private theorem outerSignedDomain_subset_chart {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    outerSignedDomain d z ⊆ (outerSourceSeamChart d (z, referenceSeamTime d)).source :=
  outerSeamTube_subset_chart d (z, referenceSeamTime d) _ (outerAngularSign d z).chart_subset
private theorem innerSignedDomain_subset_chart {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    innerSignedDomain d z ⊆ (innerSourceSeamChart d (z, referenceSeamTime d)).source :=
  innerSeamTube_subset_chart d (z, referenceSeamTime d) _ (innerAngularSign d z).chart_subset

private theorem outerSignedDomain_covers_seam {K : Representative} (d : ImmersedDisk K)
    (z : Circle) (t : Completion.SeamTime d) :
    Completion.outerSurfaceSeam d (z, t) ∈ outerSignedDomain d z :=
  outerSeamTube_contains_all_time d _ z (outerAngularSign d z).center_mem t
private theorem innerSignedDomain_covers_seam {K : Representative} (d : ImmersedDisk K)
    (z : Circle) (t : Completion.SeamTime d) :
    Completion.innerSurfaceSeam d (z, t) ∈ innerSignedDomain d z :=
  innerSeamTube_contains_all_time d _ z (innerAngularSign d z).center_mem t

private def outerSignedForm {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    (p : Completion.Surface d) →
      ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) :=
  surfaceChartForm d (outerSourceSeamChart d (z, referenceSeamTime d))
    (outerAngularSign d z).sign

private def innerSignedForm {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    (p : Completion.Surface d) →
      ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) :=
  surfaceChartForm d (innerSourceSeamChart d (z, referenceSeamTime d))
    (innerAngularSign d z).sign

private theorem outerSignedForm_nonzero {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z : Circle) (p : Completion.Surface d), p ∈ outerSignedDomain d z →
      outerSignedForm d z p ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z p hp
  have hs : (outerAngularSign d z).sign ≠ 0 := by
    rcases (outerAngularSign d z).sign_value with h | h <;> rw [h] <;> norm_num
  simpa [outerSignedForm, surfaceIndexedChart] using
    surfaceIndexedChartForm_nonzero d (.inr (.inl (z, referenceSeamTime d)))
      (outerAngularSign d z).sign hs p (outerSignedDomain_subset_chart d z hp)

private theorem innerSignedForm_nonzero {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z : Circle) (p : Completion.Surface d), p ∈ innerSignedDomain d z →
      innerSignedForm d z p ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z p hp
  have hs : (innerAngularSign d z).sign ≠ 0 := by
    rcases (innerAngularSign d z).sign_value with h | h <;> rw [h] <;> norm_num
  simpa [innerSignedForm, surfaceIndexedChart] using
    surfaceIndexedChartForm_nonzero d (.inr (.inr (z, referenceSeamTime d)))
      (innerAngularSign d z).sign hs p (innerSignedDomain_subset_chart d z hp)

private theorem outerSignedForm_coefficients_smooth {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z : Circle) (a : Completion.Surface d), ContDiffOn ℝ ∞
      (fun x : Model 2 => outerSignedForm d z ((extChartAt (𝓡 2) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 2) a).target ∩ (extChartAt (𝓡 2) a).symm ⁻¹' outerSignedDomain d z) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z a
  have h := surfaceChartForm_coefficients_smooth d (outerSourceSeamChart d (z, referenceSeamTime d))
    (outerAngularSign d z).sign (S.outer_charts _) a
  apply h.mono
  intro x hx
  exact ⟨hx.1, outerSignedDomain_subset_chart d z hx.2⟩

private theorem innerSignedForm_coefficients_smooth {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z : Circle) (a : Completion.Surface d), ContDiffOn ℝ ∞
      (fun x : Model 2 => innerSignedForm d z ((extChartAt (𝓡 2) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 2) a).target ∩ (extChartAt (𝓡 2) a).symm ⁻¹' innerSignedDomain d z) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z a
  have h := surfaceChartForm_coefficients_smooth d (innerSourceSeamChart d (z, referenceSeamTime d))
    (innerAngularSign d z).sign (S.inner_charts _) a
  apply h.mono
  intro x hx
  exact ⟨hx.1, innerSignedDomain_subset_chart d z hx.2⟩

/-- Signed core-interior regions use the actual B89 lift of the B78 chart. -/
private def interiorSignedDomain {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) : Set (Completion.Surface d) :=
  (coreInteriorChart d c).symm '' (interiorSign d c).region

private theorem interiorSignedRegion_subset_target {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) :
    (interiorSign d c).region ⊆ (coreInteriorChart d c).target := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  simpa [coreInteriorChart, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using (interiorSign d c).chart_subset

/-- The lifted B89 core chart uses exactly the B78 interior coordinates. -/
private theorem interiorCoreChart_coordinates {K : Representative} (d : ImmersedDisk K)
    (c p : InteriorCarrier 2 (PuncturedSource d)) :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    coreInteriorChart d c (surfaceInteriorMap d p) = extChartAt (𝓡 2) c p := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  simp [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    extChartAt_coe, modelWithCornersSelf_coe]

private theorem interiorCoreChart_inverse {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) :
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    (coreInteriorChart d c).symm x = surfaceInteriorMap d ((extChartAt (𝓡 2) c).symm x) := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  simp [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_symm,
    extChartAt_coe_symm, modelWithCornersSelf_coe_symm]

private theorem interiorSignedDomain_open {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) : IsOpen (interiorSignedDomain d c) :=
  (coreInteriorChart d c).isOpen_image_symm_of_subset_target
    (interiorSign d c).region_open (interiorSignedRegion_subset_target d c)

private theorem interiorSignedDomain_subset_chart {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) :
    interiorSignedDomain d c ⊆ (coreInteriorChart d c).source := by
  rintro q ⟨x, hx, rfl⟩
  exact (coreInteriorChart d c).map_target (interiorSignedRegion_subset_target d c hx)

private theorem interiorSignedDomain_center {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) : surfaceInteriorMap d c ∈ interiorSignedDomain d c := by
  letI := (interiorAtlasData 2 (PuncturedSource d)).charts
  have hc := surface_core_mem_chart d c
  refine ⟨coreInteriorChart d c (surfaceInteriorMap d c), ?_, (coreInteriorChart d c).left_inv hc⟩
  simpa [coreInteriorChart, OpenPartialHomeomorph.lift_openEmbedding_apply,
    extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe] using (interiorSign d c).center_mem

private def interiorSignedForm {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    (p : Completion.Surface d) →
      ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) :=
  surfaceChartForm d (coreInteriorChart d c) (interiorSign d c).sign

private theorem interiorSignedForm_nonzero {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (c : InteriorCarrier 2 (PuncturedSource d)) (p : Completion.Surface d),
      p ∈ interiorSignedDomain d c → interiorSignedForm d c p ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro c p hp
  have hs : (interiorSign d c).sign ≠ 0 := by
    rcases (interiorSign d c).sign_value with h | h <;> rw [h] <;> norm_num
  simpa [interiorSignedForm, surfaceIndexedChart] using
    surfaceIndexedChartForm_nonzero d (.inl c) (interiorSign d c).sign hs p
      (interiorSignedDomain_subset_chart d c hp)

private theorem interiorSignedForm_coefficients_smooth {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (c : InteriorCarrier 2 (PuncturedSource d)) (a : Completion.Surface d), ContDiffOn ℝ ∞
      (fun x : Model 2 => interiorSignedForm d c ((extChartAt (𝓡 2) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 2) a).target ∩ (extChartAt (𝓡 2) a).symm ⁻¹' interiorSignedDomain d c) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro c a
  have h := surfaceChartForm_coefficients_smooth d (coreInteriorChart d c)
    (interiorSign d c).sign (S.core_charts c) a
  apply h.mono
  intro x hx
  exact ⟨hx.1, interiorSignedDomain_subset_chart d c hx.2⟩

/-- One actual signed cover containing every B78 core-interior point and
    every point of both full B89 seam cylinders. -/
private abbrev SurfaceSignedIndex {K : Representative} (d : ImmersedDisk K) :=
  InteriorCarrier 2 (PuncturedSource d) ⊕ (Circle ⊕ Circle)
private def surfaceSignedDomain {K : Representative} (d : ImmersedDisk K) :
    SurfaceSignedIndex d → Set (Completion.Surface d)
  | .inl c => interiorSignedDomain d c
  | .inr (.inl z) => outerSignedDomain d z
  | .inr (.inr z) => innerSignedDomain d z

private theorem surfaceSignedDomain_open {K : Representative} (d : ImmersedDisk K) :
    ∀ i, IsOpen (surfaceSignedDomain d i) := by
  intro i
  cases i with
  | inl c => exact interiorSignedDomain_open d c
  | inr i =>
    cases i with
    | inl z => exact outerSignedDomain_open d z
    | inr z => exact innerSignedDomain_open d z

private theorem surfaceSignedDomain_cover {K : Representative} (d : ImmersedDisk K) :
    univ ⊆ ⋃ i, surfaceSignedDomain d i := by
  intro q hq
  rcases (completion_chart_cover d).2 q with h | h | h
  · obtain ⟨p, hp, rfl⟩ := h
    let c : InteriorCarrier 2 (PuncturedSource d) :=
      ⟨p, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp⟩
    exact mem_iUnion.mpr ⟨.inl c, interiorSignedDomain_center d c⟩
  · obtain ⟨⟨z, t⟩, rfl⟩ := h
    exact mem_iUnion.mpr ⟨.inr (.inl z), outerSignedDomain_covers_seam d z t⟩
  · obtain ⟨⟨z, t⟩, rfl⟩ := h
    exact mem_iUnion.mpr ⟨.inr (.inr z), innerSignedDomain_covers_seam d z t⟩

private def surfaceSignedForm {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    SurfaceSignedIndex d → (p : Completion.Surface d) →
      ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  dsimp only
  intro i
  cases i with
  | inl c => exact interiorSignedForm d c
  | inr i =>
    cases i with
    | inl z => exact outerSignedForm d z
    | inr z => exact innerSignedForm d z

private theorem surfaceSignedForm_nonzero {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (i : SurfaceSignedIndex d) (p : Completion.Surface d),
      p ∈ surfaceSignedDomain d i → surfaceSignedForm d i p ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro i p hp
  cases i with
  | inl c => exact interiorSignedForm_nonzero d c p hp
  | inr i =>
    cases i with
    | inl z => exact outerSignedForm_nonzero d z p hp
    | inr z => exact innerSignedForm_nonzero d z p hp

private theorem surfaceSignedForm_coefficients_smooth {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (i : SurfaceSignedIndex d) (a : Completion.Surface d), ContDiffOn ℝ ∞
      (fun x : Model 2 => surfaceSignedForm d i ((extChartAt (𝓡 2) a).symm x) (chartFrame a x))
      ((extChartAt (𝓡 2) a).target ∩ (extChartAt (𝓡 2) a).symm ⁻¹' surfaceSignedDomain d i) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro i a
  cases i with
  | inl c => exact interiorSignedForm_coefficients_smooth d c a
  | inr i =>
    cases i with
    | inl z => exact outerSignedForm_coefficients_smooth d z a
    | inr z => exact innerSignedForm_coefficients_smooth d z a

/-- Actual subordinate partition for this signed cover. Its existence uses
    B73 topology and the selected B89 charts/manifold, with no oracle. -/
private theorem surfaceSignedPartition_exists {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∃ ρ : SmoothPartitionOfUnity (SurfaceSignedIndex d) (𝓡 2) (Completion.Surface d) univ,
      ρ.IsSubordinate (surfaceSignedDomain d) :=
  surface_partition_exists d (SurfaceSignedIndex d) (surfaceSignedDomain d)
    (surfaceSignedDomain_open d) (surfaceSignedDomain_cover d)

private def surfaceSignedPartition {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    SmoothPartitionOfUnity (SurfaceSignedIndex d) (𝓡 2) (Completion.Surface d) univ := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  exact Classical.choose (surfaceSignedPartition_exists d)

private theorem surfaceSignedPartition_subordinate {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    (surfaceSignedPartition d).IsSubordinate (surfaceSignedDomain d) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  exact Classical.choose_spec (surfaceSignedPartition_exists d)

/-- On the negative strip, the actual signed outer local form and the
    original source orientation share an explicit positive frame. -/
private theorem outerSignedForm_negative_frame_positive {K : Representative} (d : ImmersedDisk K)
    (z₀ : Circle) (a : NegativeSeam d) (ha : a.val.1 ∈ (outerAngularSign d z₀).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    0 < outerSignedForm d z₀ (Completion.surfaceCore d (outerNegativeCore d a))
      (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (outerNegativeCore d a)
        (outerNegativeSignedFrame d z₀ a i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  have hmem : Completion.surfaceCore d (outerNegativeCore d a) ∈ outerSignedDomain d z₀ := by
    have heq : Completion.surfaceCore d (outerNegativeCore d a) =
        Completion.outerSurfaceSeam d a.val := by
      simpa only [surfaceInteriorMap] using (outer_negative_identification d a)
    rw [heq]
    exact outerSeamTube_contains_all_time d _ a.val.1 ha a.val.2
  have hp := outerSignedDomain_subset_chart d z₀ hmem
  have hv : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2)
      (outerSourceSeamChart d (z₀, referenceSeamTime d))
      (Completion.surfaceCore d (outerNegativeCore d a))
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (outerNegativeCore d a)
        (outerNegativeSignedFrame d z₀ a i))) =
      (fun i => productToModel2 (signedProductBasis (outerAngularSign d z₀).sign i)) := by
    funext i
    have h := outerSignedFrame_quotient_coordinates d z₀ a ha i
    simpa only [mvfderiv, ContinuousLinearMap.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! h
  change 0 < surfaceChartForm d (outerSourceSeamChart d (z₀, referenceSeamTime d))
    (outerAngularSign d z₀).sign _ _
  rw [surfaceChartForm_apply_of_mem d _ _ _ hp, hv]
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => productToModel2 (signedProductBasis (outerAngularSign d z₀).sign i)) =
      (outerAngularSign d z₀).sign := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hd := signedProductBasis_det (outerAngularSign d z₀).sign productToModel2.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hd
    change b.det (fun i => productToModel2 (signedProductBasis (outerAngularSign d z₀).sign i)) =
      (outerAngularSign d z₀).sign * b.det b at hd
    rw [b.det_self, mul_one] at hd
    exact hd
  rw [hdet]
  rcases (outerAngularSign d z₀).sign_value with h | h <;> rw [h] <;> norm_num

/-- On the negative strip, the actual signed inner local form and the
    original source orientation share an explicit positive frame. -/
private theorem innerSignedForm_negative_frame_positive {K : Representative} (d : ImmersedDisk K)
    (z₀ : Circle) (a : NegativeSeam d) (ha : a.val.1 ∈ (innerAngularSign d z₀).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    0 < innerSignedForm d z₀ (Completion.surfaceCore d (innerNegativeCore d a))
      (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (innerNegativeCore d a)
        (innerNegativeSignedFrame d z₀ a i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  have hmem : Completion.surfaceCore d (innerNegativeCore d a) ∈ innerSignedDomain d z₀ := by
    have heq : Completion.surfaceCore d (innerNegativeCore d a) =
        Completion.innerSurfaceSeam d a.val := by
      simpa only [surfaceInteriorMap] using (inner_negative_identification d a)
    rw [heq]
    exact innerSeamTube_contains_all_time d _ a.val.1 ha a.val.2
  have hp := innerSignedDomain_subset_chart d z₀ hmem
  have hv : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2)
      (innerSourceSeamChart d (z₀, referenceSeamTime d))
      (Completion.surfaceCore d (innerNegativeCore d a))
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (innerNegativeCore d a)
        (innerNegativeSignedFrame d z₀ a i))) =
      (fun i => productToModel2 (signedProductBasis (innerAngularSign d z₀).sign i)) := by
    funext i
    have h := innerSignedFrame_quotient_coordinates d z₀ a ha i
    simpa only [mvfderiv, ContinuousLinearMap.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! h
  change 0 < surfaceChartForm d (innerSourceSeamChart d (z₀, referenceSeamTime d))
    (innerAngularSign d z₀).sign _ _
  rw [surfaceChartForm_apply_of_mem d _ _ _ hp, hv]
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => productToModel2 (signedProductBasis (innerAngularSign d z₀).sign i)) =
      (innerAngularSign d z₀).sign := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hd := signedProductBasis_det (innerAngularSign d z₀).sign productToModel2.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hd
    change b.det (fun i => productToModel2 (signedProductBasis (innerAngularSign d z₀).sign i)) =
      (innerAngularSign d z₀).sign * b.det b at hd
    rw [b.det_self, mul_one] at hd
    exact hd
  rw [hdet]
  rcases (innerAngularSign d z₀).sign_value with h | h <;> rw [h] <;> norm_num

/-- Every original positive source frame has positive value under the actual
    outer signed local form at strictly negative seam points. -/
private theorem outerSignedForm_negative_core_positive {K : Representative} (d : ImmersedDisk K)
    (z₀ : Circle) (a : NegativeSeam d) (ha : a.val.1 ∈ (outerAngularSign d z₀).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (v : Fin 2 → TangentSpace (𝓡∂ 2) (outerNegativeCore d a : PuncturedSource d)),
      Completion.PositiveSourceFrame d (outerNegativeCore d a) v →
      0 < outerSignedForm d z₀ (Completion.surfaceCore d (outerNegativeCore d a))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (outerNegativeCore d a) (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let p : PuncturedSource d := outerNegativeCore d a
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d p) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (outerNegativeSignedFrame d z₀ a i)
  have hα : 0 < outerSignedForm d z₀ (Completion.surfaceCore d p) w :=
    outerSignedForm_negative_frame_positive d z₀ a ha
  have hβ : 0 < transportedCoreForm d p w :=
    transportedCoreForm_positive d p (outerNegativeSignedFrame d z₀ a)
      (outerNegativeSignedFrame_positive d z₀ a ha)
  obtain ⟨r, hr, heq⟩ := topForms_positive_proportional
    (outerSignedForm d z₀ (Completion.surfaceCore d p)) (transportedCoreForm d p) w hα hβ
  dsimp only
  intro v hv
  let v' : Fin 2 → E2 := fun i =>
    mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)
  have heval := congrArg (fun A : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) => A v') heq
  have heval' : outerSignedForm d z₀ (Completion.surfaceCore d p) v' =
      r * transportedCoreForm d p v' := by
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using! heval
  have hpositive : 0 < transportedCoreForm d p v' := by
    simpa only [v'] using! (transportedCoreForm_positive d p v hv)
  change 0 < outerSignedForm d z₀ (Completion.surfaceCore d p) v'
  rw [heval']
  exact mul_pos hr hpositive

/-- Every original positive source frame has positive value under the actual
    inner signed local form at strictly negative seam points. -/
private theorem innerSignedForm_negative_core_positive {K : Representative} (d : ImmersedDisk K)
    (z₀ : Circle) (a : NegativeSeam d) (ha : a.val.1 ∈ (innerAngularSign d z₀).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (v : Fin 2 → TangentSpace (𝓡∂ 2) (innerNegativeCore d a : PuncturedSource d)),
      Completion.PositiveSourceFrame d (innerNegativeCore d a) v →
      0 < innerSignedForm d z₀ (Completion.surfaceCore d (innerNegativeCore d a))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (innerNegativeCore d a) (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let p : PuncturedSource d := innerNegativeCore d a
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d p) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (innerNegativeSignedFrame d z₀ a i)
  have hα : 0 < innerSignedForm d z₀ (Completion.surfaceCore d p) w :=
    innerSignedForm_negative_frame_positive d z₀ a ha
  have hβ : 0 < transportedCoreForm d p w :=
    transportedCoreForm_positive d p (innerNegativeSignedFrame d z₀ a)
      (innerNegativeSignedFrame_positive d z₀ a ha)
  obtain ⟨r, hr, heq⟩ := topForms_positive_proportional
    (innerSignedForm d z₀ (Completion.surfaceCore d p)) (transportedCoreForm d p) w hα hβ
  dsimp only
  intro v hv
  let v' : Fin 2 → E2 := fun i =>
    mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)
  have heval := congrArg (fun A : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) => A v') heq
  have heval' : innerSignedForm d z₀ (Completion.surfaceCore d p) v' =
      r * transportedCoreForm d p v' := by
    simpa only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] using! heval
  have hpositive : 0 < transportedCoreForm d p v' := by
    simpa only [v'] using! (transportedCoreForm_positive d p v hv)
  change 0 < innerSignedForm d z₀ (Completion.surfaceCore d p) v'
  rw [heval']
  exact mul_pos hr hpositive

/-- On a same-side negative seam overlap, the two actual signed forms
    have a common original positive frame and hence are positive multiples. -/
private theorem outerSignedForms_negative_overlap {K : Representative} (d : ImmersedDisk K)
    (z₁ z₂ : Circle) (a : NegativeSeam d)
    (h₁ : a.val.1 ∈ (outerAngularSign d z₁).region)
    (h₂ : a.val.1 ∈ (outerAngularSign d z₂).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∃ r : ℝ, 0 < r ∧
      outerSignedForm d z₁ (Completion.surfaceCore d (outerNegativeCore d a)) =
        r • outerSignedForm d z₂ (Completion.surfaceCore d (outerNegativeCore d a)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  obtain ⟨v, hv⟩ := source_positive_frame_exists d (outerNegativeCore d a)
  let w := fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (outerNegativeCore d a) (v i)
  exact topForms_positive_proportional
    (outerSignedForm d z₁ (Completion.surfaceCore d (outerNegativeCore d a)))
    (outerSignedForm d z₂ (Completion.surfaceCore d (outerNegativeCore d a))) w
    (outerSignedForm_negative_core_positive d z₁ a h₁ v hv)
    (outerSignedForm_negative_core_positive d z₂ a h₂ v hv)

/-- On a same-side negative seam overlap, the two actual signed forms
    have a common original positive frame and hence are positive multiples. -/
private theorem innerSignedForms_negative_overlap {K : Representative} (d : ImmersedDisk K)
    (z₁ z₂ : Circle) (a : NegativeSeam d)
    (h₁ : a.val.1 ∈ (innerAngularSign d z₁).region)
    (h₂ : a.val.1 ∈ (innerAngularSign d z₂).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∃ r : ℝ, 0 < r ∧
      innerSignedForm d z₁ (Completion.surfaceCore d (innerNegativeCore d a)) =
        r • innerSignedForm d z₂ (Completion.surfaceCore d (innerNegativeCore d a)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  obtain ⟨v, hv⟩ := source_positive_frame_exists d (innerNegativeCore d a)
  let w := fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (innerNegativeCore d a) (v i)
  exact topForms_positive_proportional
    (innerSignedForm d z₁ (Completion.surfaceCore d (innerNegativeCore d a)))
    (innerSignedForm d z₂ (Completion.surfaceCore d (innerNegativeCore d a))) w
    (innerSignedForm_negative_core_positive d z₁ a h₁ v hv)
    (innerSignedForm_negative_core_positive d z₂ a h₂ v hv)

/-- The actual B89 core chart sends the B97 push of the B78 signed frame
    to its signed Euclidean coordinate basis. -/
private theorem interiorSignedFrame_quotient_coordinates {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) (hx : x ∈ (interiorSign d c).region)
    (i : Fin 2) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    let p := (extChartAt (𝓡 2) c).symm x
    mvfderiv (𝓡 2) ((coreInteriorChart d c).extend (𝓡 2)) (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (interiorSignedFrame d c x i)) =
      signedE2Basis (interiorSign d c).sign i := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  let e := extChartAt (𝓡 2) c
  let p := e.symm x
  let chart := coreInteriorChart d c
  have htarget : x ∈ e.target := (interiorSign d c).chart_subset hx
  have hdomain : Completion.surfaceCore d p ∈ interiorSignedDomain d c := by
    refine ⟨x, hx, ?_⟩
    simpa [p, e, surfaceInteriorMap] using interiorCoreChart_inverse d c x
  have hsource : Completion.surfaceCore d p ∈ chart.source := interiorSignedDomain_subset_chart d c hdomain
  have hm : chart ∈ IsManifold.maximalAtlas (𝓡 2) 1 (Completion.Surface d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 2) (by simp)) (S.core_charts c)
  have hchartMD := chart.mdifferentiableAt_extend hm hsource
  have hcoreMD : MDifferentiableAt (𝓡∂ 2) (𝓡 2)
      (Completion.surfaceCore d) (p : PuncturedSource d) :=
    S.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hincMD : MDifferentiableAt (𝓡 2) (𝓡∂ 2)
      (fun q : InteriorCarrier 2 (PuncturedSource d) => (q : PuncturedSource d)) p :=
    P.inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hinvMD : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) e.symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) c x htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) c).mem_nhds htarget)).mdifferentiableAt (by simp)
  let F : InteriorCarrier 2 (PuncturedSource d) → E2 := fun w =>
    (chart.extend (𝓡 2)) (Completion.surfaceCore d (w : PuncturedSource d))
  have hFMD : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) F p :=
    hchartMD.comp p (hcoreMD.comp p hincMD)
  have heq : (F ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 2) c).mem_nhds htarget] with y hy
    simp only [Function.comp_apply, F, chart, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_eq]
    rw [show Completion.surfaceCore d (e.symm y : PuncturedSource d) = surfaceInteriorMap d (e.symm y) by rfl,
      interiorCoreChart_coordinates d c (e.symm y), e.right_inv hy]
  have hfderiv : fderiv ℝ (F ∘ e.symm) x = ContinuousLinearMap.id ℝ E2 := by
    rw [heq.fderiv_eq]
    exact (hasFDerivAt_id x).fderiv
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (signedE2Basis (interiorSign d c).sign i)
  have hpoint := mvfderiv_comp_apply x hFMD hinvMD u
  rw [mvfderiv_eq_fderiv] at hpoint
  change (fderiv ℝ (F ∘ e.symm) x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap u = _ at hpoint
  rw [hfderiv] at hpoint
  have hinner := mfderiv_comp p hcoreMD hincMD
  have hchain := mvfderiv_comp_apply p hchartMD (hcoreMD.comp p hincMD)
    (mfderiv 𝓘(ℝ, E2) (𝓡 2) e.symm x u)
  rw [hinner] at hchain
  simp only [ContinuousLinearMap.comp_apply] at hchain
  simpa [F, u, interiorSignedFrame, Function.comp_def, e, p, chart] using hchain.symm.trans hpoint.symm

/-- The selected interior local form is positive on the explicitly
    constructed original positive frame at every point of its domain. -/
private theorem interiorSignedForm_frame_positive {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) (hx : x ∈ (interiorSign d c).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    let p := (extChartAt (𝓡 2) c).symm x
    0 < interiorSignedForm d c (Completion.surfaceCore d p)
      (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (interiorSignedFrame d c x i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  let p := (extChartAt (𝓡 2) c).symm x
  have hdom : Completion.surfaceCore d p ∈ interiorSignedDomain d c := by
    refine ⟨x, hx, ?_⟩
    simpa [p, surfaceInteriorMap] using interiorCoreChart_inverse d c x
  have hp := interiorSignedDomain_subset_chart d c hdom
  have hv : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) (coreInteriorChart d c) (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (interiorSignedFrame d c x i))) =
      signedE2Basis (interiorSign d c).sign := by
    funext i
    have h := interiorSignedFrame_quotient_coordinates d c x hx i
    simp only [p, mvfderiv, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, ContinuousLinearMap.comp_apply] at h
    -- The output identification is the actual fromTangentSpace equivalence;
    -- Mathlib defines it by tangentSpaceCastModel, whose toFun is identity.
    change mfderiv (𝓡 2) 𝓘(ℝ, E2) (coreInteriorChart d c)
        (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
          (interiorSignedFrame d c x i)) =
      signedE2Basis (interiorSign d c).sign i at h
    exact h
  change 0 < surfaceChartForm d (coreInteriorChart d c) (interiorSign d c).sign _ _
  rw [surfaceChartForm_apply_of_mem d _ _ _ hp, hv]
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (signedE2Basis (interiorSign d c).sign) = (interiorSign d c).sign := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hd := signedE2Basis_det (interiorSign d c).sign (ContinuousLinearMap.id ℝ E2)
    change b.det (signedE2Basis (interiorSign d c).sign) =
      (interiorSign d c).sign * b.det b at hd
    rw [b.det_self, mul_one] at hd
    exact hd
  rw [hdet]
  rcases (interiorSign d c).sign_value with h | h <;> rw [h] <;> norm_num

private theorem interiorSignedForm_core_positive {K : Representative} (d : ImmersedDisk K)
    (c : InteriorCarrier 2 (PuncturedSource d)) (x : E2) (hx : x ∈ (interiorSign d c).region) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    let p := (extChartAt (𝓡 2) c).symm x
    ∀ (v : Fin 2 → TangentSpace (𝓡∂ 2) (p : PuncturedSource d)),
      Completion.PositiveSourceFrame d p v →
      0 < interiorSignedForm d c (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  let p := (extChartAt (𝓡 2) c).symm x
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d p) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (interiorSignedFrame d c x i)
  have hα : 0 < interiorSignedForm d c (Completion.surfaceCore d p) w :=
    interiorSignedForm_frame_positive d c x hx
  have hβ : 0 < transportedCoreForm d p w :=
    transportedCoreForm_positive d p (interiorSignedFrame d c x) (interiorSignedFrame_positive d c x hx)
  obtain ⟨r, hr, heq⟩ := topForms_positive_proportional
    (interiorSignedForm d c (Completion.surfaceCore d p)) (transportedCoreForm d p) w hα hβ
  dsimp only
  intro v hv
  let α : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) :=
    interiorSignedForm d c (Completion.surfaceCore d p)
  let β : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) := transportedCoreForm d p
  let v₀ : Fin 2 → E2 := fun i =>
    mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)
  have heval : α v₀ = r * β v₀ := by
    have h : α = r • β := heq
    calc
      α v₀ = (r • β) v₀ := congrArg (fun A : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2) => A v₀) h
      _ = r * β v₀ := rfl
  have hpositive : 0 < β v₀ := transportedCoreForm_positive d p v hv
  change 0 < α v₀
  rw [heval]
  exact mul_pos hr hpositive

/-- Every actual core-interior / outer-seam overlap carries the same
    original positive ray. The quotient overlap is necessarily negative time. -/
private theorem interior_outer_signed_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ∀ (c : InteriorCarrier 2 (PuncturedSource d)) (z₀ : Circle) (q : Completion.Surface d),
      q ∈ interiorSignedDomain d c → q ∈ outerSignedDomain d z₀ →
      ∃ r : ℝ, 0 < r ∧ interiorSignedForm d c q = r • outerSignedForm d z₀ q := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  dsimp only
  intro c z₀ q hcore hseam
  obtain ⟨x, hx, hq⟩ := hcore
  obtain ⟨⟨z, t⟩, ⟨hz, htmem⟩, htq⟩ := hseam
  let u : InteriorCarrier 2 (PuncturedSource d) := (extChartAt (𝓡 2) c).symm x
  have hqcore : q = surfaceInteriorMap d u := by
    exact hq.symm.trans (interiorCoreChart_inverse d c x)
  have hu : surfaceInteriorMap d u = Completion.outerSurfaceSeam d (z, t) :=
    hqcore.symm.trans htq.symm
  have ht : (t : ℝ) < 0 := outer_core_overlap_negative d u (z, t) hu
  let a : NegativeSeam d := ⟨(z, t), ht⟩
  have hp : (u : PuncturedSource d) = (outerNegativeCore d a : PuncturedSource d) := by
    apply (completion_core_embeddings d).2.1.injective
    exact hu.trans (outer_negative_identification d a).symm
  obtain ⟨v, hv⟩ := source_positive_frame_exists d (u : PuncturedSource d)
  let v₀ : Fin 2 → E2 := v
  have hv₀ : Completion.PositiveSourceFrame d (u : PuncturedSource d) v₀ := hv
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d (u : PuncturedSource d)) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (u : PuncturedSource d) (v₀ i)
  have hα : 0 < interiorSignedForm d c (Completion.surfaceCore d (u : PuncturedSource d)) w := by
    exact interiorSignedForm_core_positive d c x hx v₀ hv₀
  have hβ : 0 < outerSignedForm d z₀ (Completion.surfaceCore d (u : PuncturedSource d)) w := by
    let G : PuncturedSource d → Prop := fun y => Completion.PositiveSourceFrame d y v₀
    have hv₁ : G (outerNegativeCore d a) := hp ▸ hv₀
    let F : PuncturedSource d → Prop := fun y =>
      0 < outerSignedForm d z₀ (Completion.surfaceCore d y)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) y (v₀ i))
    have hβ₁ : F (outerNegativeCore d a) :=
      outerSignedForm_negative_core_positive d z₀ a hz v₀ hv₁
    have hβ₂ : F (u : PuncturedSource d) := hp.symm ▸ hβ₁
    change F (u : PuncturedSource d)
    exact hβ₂
  rw [hqcore]
  change ∃ r : ℝ, 0 < r ∧
    interiorSignedForm d c (Completion.surfaceCore d (u : PuncturedSource d)) =
      r • outerSignedForm d z₀ (Completion.surfaceCore d (u : PuncturedSource d))
  exact topForms_positive_proportional _ _ w hα hβ

/-- Every actual core-interior / inner-seam overlap carries the same
    original positive ray. The quotient overlap is necessarily negative time. -/
private theorem interior_inner_signed_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ∀ (c : InteriorCarrier 2 (PuncturedSource d)) (z₀ : Circle) (q : Completion.Surface d),
      q ∈ interiorSignedDomain d c → q ∈ innerSignedDomain d z₀ →
      ∃ r : ℝ, 0 < r ∧ interiorSignedForm d c q = r • innerSignedForm d z₀ q := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  dsimp only
  intro c z₀ q hcore hseam
  obtain ⟨x, hx, hq⟩ := hcore
  obtain ⟨⟨z, t⟩, ⟨hz, htmem⟩, htq⟩ := hseam
  let u : InteriorCarrier 2 (PuncturedSource d) := (extChartAt (𝓡 2) c).symm x
  have hqcore : q = surfaceInteriorMap d u := by
    exact hq.symm.trans (interiorCoreChart_inverse d c x)
  have hu : surfaceInteriorMap d u = Completion.innerSurfaceSeam d (z, t) :=
    hqcore.symm.trans htq.symm
  have ht : (t : ℝ) < 0 := inner_core_overlap_negative d u (z, t) hu
  let a : NegativeSeam d := ⟨(z, t), ht⟩
  have hp : (u : PuncturedSource d) = (innerNegativeCore d a : PuncturedSource d) := by
    apply (completion_core_embeddings d).2.1.injective
    exact hu.trans (inner_negative_identification d a).symm
  obtain ⟨v, hv⟩ := source_positive_frame_exists d (u : PuncturedSource d)
  let v₀ : Fin 2 → E2 := v
  have hv₀ : Completion.PositiveSourceFrame d (u : PuncturedSource d) v₀ := hv
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d (u : PuncturedSource d)) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (u : PuncturedSource d) (v₀ i)
  have hα : 0 < interiorSignedForm d c (Completion.surfaceCore d (u : PuncturedSource d)) w := by
    exact interiorSignedForm_core_positive d c x hx v₀ hv₀
  have hβ : 0 < innerSignedForm d z₀ (Completion.surfaceCore d (u : PuncturedSource d)) w := by
    let G : PuncturedSource d → Prop := fun y => Completion.PositiveSourceFrame d y v₀
    have hv₁ : G (innerNegativeCore d a) := hp ▸ hv₀
    let F : PuncturedSource d → Prop := fun y =>
      0 < innerSignedForm d z₀ (Completion.surfaceCore d y)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) y (v₀ i))
    have hβ₁ : F (innerNegativeCore d a) :=
      innerSignedForm_negative_core_positive d z₀ a hz v₀ hv₁
    have hβ₂ : F (u : PuncturedSource d) := hp.symm ▸ hβ₁
    change F (u : PuncturedSource d)
    exact hβ₂
  rw [hqcore]
  change ∃ r : ℝ, 0 < r ∧
    interiorSignedForm d c (Completion.surfaceCore d (u : PuncturedSource d)) =
      r • innerSignedForm d z₀ (Completion.surfaceCore d (u : PuncturedSource d))
  exact topForms_positive_proportional _ _ w hα hβ

/-- Two actual signed interior charts agree on the original positive ray
    wherever their quotient domains overlap. -/
private theorem interior_interior_signed_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    letI := (interiorAtlasData 2 (PuncturedSource d)).charts
    letI := (interiorAtlasData 2 (PuncturedSource d)).manifold
    ∀ (c₁ c₂ : InteriorCarrier 2 (PuncturedSource d)) (q : Completion.Surface d),
      q ∈ interiorSignedDomain d c₁ → q ∈ interiorSignedDomain d c₂ →
      ∃ r : ℝ, 0 < r ∧ interiorSignedForm d c₁ q = r • interiorSignedForm d c₂ q := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  dsimp only
  intro c₁ c₂ q h₁ h₂
  obtain ⟨x₁, hx₁, hq₁⟩ := h₁
  obtain ⟨x₂, hx₂, hq₂⟩ := h₂
  let u₁ : InteriorCarrier 2 (PuncturedSource d) := (extChartAt (𝓡 2) c₁).symm x₁
  let u₂ : InteriorCarrier 2 (PuncturedSource d) := (extChartAt (𝓡 2) c₂).symm x₂
  have hq₁core : q = surfaceInteriorMap d u₁ := hq₁.symm.trans (interiorCoreChart_inverse d c₁ x₁)
  have hq₂core : q = surfaceInteriorMap d u₂ := hq₂.symm.trans (interiorCoreChart_inverse d c₂ x₂)
  have hp : (u₁ : PuncturedSource d) = (u₂ : PuncturedSource d) := by
    apply (completion_core_embeddings d).2.1.injective
    exact hq₁core.symm.trans hq₂core
  obtain ⟨v, hv⟩ := source_positive_frame_exists d (u₁ : PuncturedSource d)
  let v₀ : Fin 2 → E2 := v
  let G : PuncturedSource d → Prop := fun y => Completion.PositiveSourceFrame d y v₀
  have hv₁ : G (u₁ : PuncturedSource d) := hv
  have hv₂ : G (u₂ : PuncturedSource d) := hp ▸ hv₁
  let w : Fin 2 → TangentSpace (𝓡 2) (Completion.surfaceCore d (u₁ : PuncturedSource d)) :=
    fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (u₁ : PuncturedSource d) (v₀ i)
  have hα : 0 < interiorSignedForm d c₁ (Completion.surfaceCore d (u₁ : PuncturedSource d)) w :=
    interiorSignedForm_core_positive d c₁ x₁ hx₁ v₀ hv₁
  have hβ : 0 < interiorSignedForm d c₂ (Completion.surfaceCore d (u₁ : PuncturedSource d)) w := by
    let F : PuncturedSource d → Prop := fun y =>
      0 < interiorSignedForm d c₂ (Completion.surfaceCore d y)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) y (v₀ i))
    have hβ₂ : F (u₂ : PuncturedSource d) :=
      interiorSignedForm_core_positive d c₂ x₂ hx₂ v₀ hv₂
    have hβ₁ : F (u₁ : PuncturedSource d) := hp.symm ▸ hβ₂
    change F (u₁ : PuncturedSource d)
    exact hβ₁
  rw [hq₁core]
  change ∃ r : ℝ, 0 < r ∧
    interiorSignedForm d c₁ (Completion.surfaceCore d (u₁ : PuncturedSource d)) =
      r • interiorSignedForm d c₂ (Completion.surfaceCore d (u₁ : PuncturedSource d))
  exact topForms_positive_proportional _ _ w hα hβ

/-- Opposite signed seam domains are disjoint on the literal quotient. -/
private theorem outer_inner_signed_domains_disjoint {K : Representative} (d : ImmersedDisk K)
    (z₁ z₂ : Circle) : Disjoint (outerSignedDomain d z₁) (innerSignedDomain d z₂) := by
  apply Set.disjoint_left.mpr
  intro q hq₁ hq₂
  obtain ⟨a, ha, hqa⟩ := hq₁
  obtain ⟨b, hb, hqb⟩ := hq₂
  exact (Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨a, hqa⟩ ⟨b, hqb⟩

/-- Every same-seam overlap has one literal common angular/time parameter;
    this uses the original seam open embedding, not a chosen representative. -/
private theorem outerSignedDomain_overlap_parameter {K : Representative} (d : ImmersedDisk K)
    (z₁ z₂ : Circle) (q : Completion.Surface d)
    (h₁ : q ∈ outerSignedDomain d z₁) (h₂ : q ∈ outerSignedDomain d z₂) :
    ∃ (z : Circle) (t : Completion.SeamTime d),
      z ∈ (outerAngularSign d z₁).region ∧ z ∈ (outerAngularSign d z₂).region ∧
      Completion.outerSurfaceSeam d (z, t) = q := by
  obtain ⟨a, ha, hqa⟩ := h₁
  obtain ⟨b, hb, hqb⟩ := h₂
  have hab : a = b := (completion_seam_open_embeddings d).2.2.1.injective (hqa.trans hqb.symm)
  subst b
  exact ⟨a.1, a.2, ha.1, hb.1, hqa⟩

private theorem innerSignedDomain_overlap_parameter {K : Representative} (d : ImmersedDisk K)
    (z₁ z₂ : Circle) (q : Completion.Surface d)
    (h₁ : q ∈ innerSignedDomain d z₁) (h₂ : q ∈ innerSignedDomain d z₂) :
    ∃ (z : Circle) (t : Completion.SeamTime d),
      z ∈ (innerAngularSign d z₁).region ∧ z ∈ (innerAngularSign d z₂).region ∧
      Completion.innerSurfaceSeam d (z, t) = q := by
  obtain ⟨a, ha, hqa⟩ := h₁
  obtain ⟨b, hb, hqb⟩ := h₂
  have hab : a = b := (completion_seam_open_embeddings d).2.2.2.injective (hqa.trans hqb.symm)
  subst b
  exact ⟨a.1, a.2, ha.1, hb.1, hqa⟩

/-- Same outer-seam signed forms agree on the positive ray at every signed
    time, by comparing their fixed-chart evaluations with the negative reference. -/
private theorem outerSignedForms_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z₁ z₂ : Circle) (q : Completion.Surface d),
      q ∈ outerSignedDomain d z₁ → q ∈ outerSignedDomain d z₂ →
      ∃ r : ℝ, 0 < r ∧ outerSignedForm d z₁ q = r • outerSignedForm d z₂ q := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z₁ z₂ q hq₁ hq₂
  obtain ⟨z, t, hz₁, hz₂, hq⟩ := outerSignedDomain_overlap_parameter d z₁ z₂ q hq₁ hq₂
  let p₁ : Circle × Completion.SeamTime d := (z₁, referenceSeamTime d)
  let p₂ : Circle × Completion.SeamTime d := (z₂, referenceSeamTime d)
  let e₁ := outerSourceSeamChart d p₁
  let e₂ := outerSourceSeamChart d p₂
  let q₀ := Completion.outerSurfaceSeam d (z, referenceSeamTime d)
  let qₜ := Completion.outerSurfaceSeam d (z, t)
  let x₀ := e₁ q₀
  let xₜ := e₁ qₜ
  have hq₀₁ : q₀ ∈ outerSignedDomain d z₁ := outerSeamTube_contains_all_time d _ z hz₁ _
  have hq₀₂ : q₀ ∈ outerSignedDomain d z₂ := outerSeamTube_contains_all_time d _ z hz₂ _
  have hqₜ₁ : qₜ ∈ outerSignedDomain d z₁ := outerSeamTube_contains_all_time d _ z hz₁ t
  have hqₜ₂ : qₜ ∈ outerSignedDomain d z₂ := outerSeamTube_contains_all_time d _ z hz₂ t
  have hsrc₀₁ : q₀ ∈ e₁.source := outerSignedDomain_subset_chart d z₁ hq₀₁
  have hsrc₀₂ : q₀ ∈ e₂.source := outerSignedDomain_subset_chart d z₂ hq₀₂
  have hsrcₜ₁ : qₜ ∈ e₁.source := outerSignedDomain_subset_chart d z₁ hqₜ₁
  have hsrcₜ₂ : qₜ ∈ e₂.source := outerSignedDomain_subset_chart d z₂ hqₜ₂
  have hx₀ : x₀ ∈ e₁.target := e₁.map_source hsrc₀₁
  have hxₜ : xₜ ∈ e₁.target := e₁.map_source hsrcₜ₁
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := S.outer_charts p₁
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := S.outer_charts p₂
  have hx₀val : x₀ = productToModel2 (chartAt (Model 1) z₁ z, (referenceSeamTime d : ℝ)) := by
    exact outerSeamChart_on_seam d p₁ z (referenceSeamTime d)
  have hxₜval : xₜ = productToModel2 (chartAt (Model 1) z₁ z, (t : ℝ)) := by
    exact outerSeamChart_on_seam d p₁ z t
  have hang := angularTransition_differentiable z₁ z₂ z
    ((outerAngularSign d z₁).chart_subset hz₁) ((outerAngularSign d z₂).chart_subset hz₂)
  have hdet : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) xₜ).toLinearMap =
      LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x₀).toLinearMap := by
    have ht := outerSeamTransition_det_time_independent d p₁ p₂ (chartAt (Model 1) z₁ z) (t : ℝ)
      (by simpa [← hxₜval, e₁] using hxₜ) hang
    have h₀ := outerSeamTransition_det_time_independent d p₁ p₂ (chartAt (Model 1) z₁ z)
      (referenceSeamTime d : ℝ) (by simpa [← hx₀val, e₁] using hx₀) hang
    simpa [e₁, e₂, hx₀val, hxₜval, Function.comp_def] using ht.trans h₀.symm
  let w₀ := surfaceFixedChartFrame d e₁ x₀
  let wₜ := surfaceFixedChartFrame d e₁ xₜ
  have hback₀ : e₁.symm x₀ = q₀ := by
    dsimp only [x₀]
    exact e₁.left_inv hsrc₀₁
  have hbackₜ : e₁.symm xₜ = qₜ := by
    dsimp only [xₜ]
    exact e₁.left_inv hsrcₜ₁
  have hsrc₀₂' : e₁.symm x₀ ∈ e₂.source := by
    rw [hback₀]
    exact hsrc₀₂
  have hsrcₜ₂' : e₁.symm xₜ ∈ e₂.source := by
    rw [hbackₜ]
    exact hsrcₜ₂
  have hα₀ : outerSignedForm d z₁ q₀ w₀ = (outerAngularSign d z₁).sign := by
    have h := surfaceChartForm_eval_ownFixedChart d e₁ (outerAngularSign d z₁).sign he₁ x₀ hx₀
    rw [hback₀] at h
    simpa only [outerSignedForm, e₁, p₁, w₀] using! h
  have hαₜ : outerSignedForm d z₁ qₜ wₜ = (outerAngularSign d z₁).sign := by
    have h := surfaceChartForm_eval_ownFixedChart d e₁ (outerAngularSign d z₁).sign he₁ xₜ hxₜ
    rw [hbackₜ] at h
    simpa only [outerSignedForm, e₁, p₁, wₜ] using! h
  have hβ₀ : outerSignedForm d z₂ q₀ w₀ =
      (outerAngularSign d z₂).sign * LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x₀).toLinearMap := by
    have h := surfaceChartForm_eval_fixedChart_det d e₁ e₂ (outerAngularSign d z₂).sign he₁ he₂ x₀ hx₀ hsrc₀₂'
    rw [hback₀] at h
    simpa only [outerSignedForm, e₂, p₂, w₀] using! h
  have hβₜ : outerSignedForm d z₂ qₜ wₜ =
      (outerAngularSign d z₂).sign * LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) xₜ).toLinearMap := by
    have h := surfaceChartForm_eval_fixedChart_det d e₁ e₂ (outerAngularSign d z₂).sign he₁ he₂ xₜ hxₜ hsrcₜ₂'
    rw [hbackₜ] at h
    simpa only [outerSignedForm, e₂, p₂, wₜ] using! h
  let a : NegativeSeam d := ⟨(z, referenceSeamTime d), referenceSeamTime_negative d⟩
  obtain ⟨r, hr, href⟩ := outerSignedForms_negative_overlap d z₁ z₂ a hz₁ hz₂
  have href' : outerSignedForm d z₁ q₀ = r • outerSignedForm d z₂ q₀ := by
    simpa [q₀, a, surfaceInteriorMap] using (outer_negative_identification d a) ▸ href
  have heval : outerSignedForm d z₁ qₜ wₜ = r * outerSignedForm d z₂ qₜ wₜ := by
    calc
      _ = outerSignedForm d z₁ q₀ w₀ := hαₜ.trans hα₀.symm
      _ = r * outerSignedForm d z₂ q₀ w₀ := by rw [href']; rfl
      _ = r * outerSignedForm d z₂ qₜ wₜ := by rw [hβ₀, hβₜ, hdet]
  have hne : outerSignedForm d z₁ qₜ wₜ ≠ 0 := by
    rw [hαₜ]
    rcases (outerAngularSign d z₁).sign_value with h | h <;> rw [h] <;> norm_num
  rw [← hq]
  exact topForms_positive_ratio_on_frame _ _ wₜ r hr hne heval

/-- Same inner-seam signed forms agree on the positive ray at every signed
    time, by comparing their fixed-chart evaluations with the negative reference. -/
private theorem innerSignedForms_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (z₁ z₂ : Circle) (q : Completion.Surface d),
      q ∈ innerSignedDomain d z₁ → q ∈ innerSignedDomain d z₂ →
      ∃ r : ℝ, 0 < r ∧ innerSignedForm d z₁ q = r • innerSignedForm d z₂ q := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro z₁ z₂ q hq₁ hq₂
  obtain ⟨z, t, hz₁, hz₂, hq⟩ := innerSignedDomain_overlap_parameter d z₁ z₂ q hq₁ hq₂
  let p₁ : Circle × Completion.SeamTime d := (z₁, referenceSeamTime d)
  let p₂ : Circle × Completion.SeamTime d := (z₂, referenceSeamTime d)
  let e₁ := innerSourceSeamChart d p₁
  let e₂ := innerSourceSeamChart d p₂
  let q₀ := Completion.innerSurfaceSeam d (z, referenceSeamTime d)
  let qₜ := Completion.innerSurfaceSeam d (z, t)
  let x₀ := e₁ q₀
  let xₜ := e₁ qₜ
  have hq₀₁ : q₀ ∈ innerSignedDomain d z₁ := innerSeamTube_contains_all_time d _ z hz₁ _
  have hq₀₂ : q₀ ∈ innerSignedDomain d z₂ := innerSeamTube_contains_all_time d _ z hz₂ _
  have hqₜ₁ : qₜ ∈ innerSignedDomain d z₁ := innerSeamTube_contains_all_time d _ z hz₁ t
  have hqₜ₂ : qₜ ∈ innerSignedDomain d z₂ := innerSeamTube_contains_all_time d _ z hz₂ t
  have hsrc₀₁ : q₀ ∈ e₁.source := innerSignedDomain_subset_chart d z₁ hq₀₁
  have hsrc₀₂ : q₀ ∈ e₂.source := innerSignedDomain_subset_chart d z₂ hq₀₂
  have hsrcₜ₁ : qₜ ∈ e₁.source := innerSignedDomain_subset_chart d z₁ hqₜ₁
  have hsrcₜ₂ : qₜ ∈ e₂.source := innerSignedDomain_subset_chart d z₂ hqₜ₂
  have hx₀ : x₀ ∈ e₁.target := e₁.map_source hsrc₀₁
  have hxₜ : xₜ ∈ e₁.target := e₁.map_source hsrcₜ₁
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := S.inner_charts p₁
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) := S.inner_charts p₂
  have hx₀val : x₀ = productToModel2 (chartAt (Model 1) z₁ z, (referenceSeamTime d : ℝ)) := by
    exact innerSeamChart_on_seam d p₁ z (referenceSeamTime d)
  have hxₜval : xₜ = productToModel2 (chartAt (Model 1) z₁ z, (t : ℝ)) := by
    exact innerSeamChart_on_seam d p₁ z t
  have hang := angularTransition_differentiable z₁ z₂ z
    ((innerAngularSign d z₁).chart_subset hz₁) ((innerAngularSign d z₂).chart_subset hz₂)
  have hdet : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) xₜ).toLinearMap =
      LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x₀).toLinearMap := by
    have ht := innerSeamTransition_det_time_independent d p₁ p₂ (chartAt (Model 1) z₁ z) (t : ℝ)
      (by simpa [← hxₜval, e₁] using hxₜ) hang
    have h₀ := innerSeamTransition_det_time_independent d p₁ p₂ (chartAt (Model 1) z₁ z)
      (referenceSeamTime d : ℝ) (by simpa [← hx₀val, e₁] using hx₀) hang
    simpa [e₁, e₂, hx₀val, hxₜval, Function.comp_def] using ht.trans h₀.symm
  let w₀ := surfaceFixedChartFrame d e₁ x₀
  let wₜ := surfaceFixedChartFrame d e₁ xₜ
  have hback₀ : e₁.symm x₀ = q₀ := by
    dsimp only [x₀]
    exact e₁.left_inv hsrc₀₁
  have hbackₜ : e₁.symm xₜ = qₜ := by
    dsimp only [xₜ]
    exact e₁.left_inv hsrcₜ₁
  have hsrc₀₂' : e₁.symm x₀ ∈ e₂.source := by
    rw [hback₀]
    exact hsrc₀₂
  have hsrcₜ₂' : e₁.symm xₜ ∈ e₂.source := by
    rw [hbackₜ]
    exact hsrcₜ₂
  have hα₀ : innerSignedForm d z₁ q₀ w₀ = (innerAngularSign d z₁).sign := by
    have h := surfaceChartForm_eval_ownFixedChart d e₁ (innerAngularSign d z₁).sign he₁ x₀ hx₀
    rw [hback₀] at h
    simpa only [innerSignedForm, e₁, p₁, w₀] using! h
  have hαₜ : innerSignedForm d z₁ qₜ wₜ = (innerAngularSign d z₁).sign := by
    have h := surfaceChartForm_eval_ownFixedChart d e₁ (innerAngularSign d z₁).sign he₁ xₜ hxₜ
    rw [hbackₜ] at h
    simpa only [innerSignedForm, e₁, p₁, wₜ] using! h
  have hβ₀ : innerSignedForm d z₂ q₀ w₀ =
      (innerAngularSign d z₂).sign * LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x₀).toLinearMap := by
    have h := surfaceChartForm_eval_fixedChart_det d e₁ e₂ (innerAngularSign d z₂).sign he₁ he₂ x₀ hx₀ hsrc₀₂'
    rw [hback₀] at h
    simpa only [innerSignedForm, e₂, p₂, w₀] using! h
  have hβₜ : innerSignedForm d z₂ qₜ wₜ =
      (innerAngularSign d z₂).sign * LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) xₜ).toLinearMap := by
    have h := surfaceChartForm_eval_fixedChart_det d e₁ e₂ (innerAngularSign d z₂).sign he₁ he₂ xₜ hxₜ hsrcₜ₂'
    rw [hbackₜ] at h
    simpa only [innerSignedForm, e₂, p₂, wₜ] using! h
  let a : NegativeSeam d := ⟨(z, referenceSeamTime d), referenceSeamTime_negative d⟩
  obtain ⟨r, hr, href⟩ := innerSignedForms_negative_overlap d z₁ z₂ a hz₁ hz₂
  have href' : innerSignedForm d z₁ q₀ = r • innerSignedForm d z₂ q₀ := by
    simpa [q₀, a, surfaceInteriorMap] using (inner_negative_identification d a) ▸ href
  have heval : innerSignedForm d z₁ qₜ wₜ = r * innerSignedForm d z₂ qₜ wₜ := by
    calc
      _ = innerSignedForm d z₁ q₀ w₀ := hαₜ.trans hα₀.symm
      _ = r * innerSignedForm d z₂ q₀ w₀ := by rw [href']; rfl
      _ = r * innerSignedForm d z₂ qₜ wₜ := by rw [hβ₀, hβₜ, hdet]
  have hne : innerSignedForm d z₁ qₜ wₜ ≠ 0 := by
    rw [hαₜ]
    rcases (innerAngularSign d z₁).sign_value with h | h <;> rw [h] <;> norm_num
  rw [← hq]
  exact topForms_positive_ratio_on_frame _ _ wₜ r hr hne heval

private theorem positiveFormRelation_symm {α β : ContinuousAlternatingMap ℝ E2 ℝ (Fin 2)}
    (h : ∃ r : ℝ, 0 < r ∧ α = r • β) : ∃ r : ℝ, 0 < r ∧ β = r • α := by
  obtain ⟨r, hr, hα⟩ := h
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  rw [hα, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]

/-- All local forms on the actual signed surface cover have the same
    positive ray on overlap. Each case refers to the literal original chart
    and quotient data; this statement is still unelaborated. -/
private theorem surfaceSignedForm_overlap {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ (i j : SurfaceSignedIndex d) (p : Completion.Surface d),
      p ∈ surfaceSignedDomain d i → p ∈ surfaceSignedDomain d j →
      ∃ r : ℝ, 0 < r ∧ surfaceSignedForm d i p = r • surfaceSignedForm d j p := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  dsimp only
  intro i j p hi hj
  rcases i with c | (z | z) <;> rcases j with c' | (z' | z')
  · exact interior_interior_signed_overlap d c c' p hi hj
  · exact interior_outer_signed_overlap d c z' p hi hj
  · exact interior_inner_signed_overlap d c z' p hi hj
  · exact positiveFormRelation_symm (interior_outer_signed_overlap d c' z p hj hi)
  · exact outerSignedForms_overlap d z z' p hi hj
  · exact False.elim ((Set.disjoint_left.mp (outer_inner_signed_domains_disjoint d z z')) hi hj)
  · exact positiveFormRelation_symm (interior_inner_signed_overlap d c' z p hj hi)
  · exact False.elim ((Set.disjoint_left.mp (outer_inner_signed_domains_disjoint d z' z)) hj hi)
  · exact innerSignedForms_overlap d z z' p hi hj

/-- B104 glues the actual signed local forms with the actual subordinate
    partition. The original boundary-frame positivity is a separate obligation. -/
private theorem surfaceGlued_exists {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∃ orientation : SmoothOrientation (n := 2) (Completion.Surface d),
      orientation.topForm = PositiveTopFormGluing.weightedForm (surfaceSignedPartition d) (surfaceSignedForm d) ∧
      ∀ (p : Completion.Surface d) (i : SurfaceSignedIndex d), p ∈ surfaceSignedDomain d i →
        ∀ v : Fin 2 → TangentSpace (𝓡 2) p, 0 < surfaceSignedForm d i p v → 0 < orientation.topForm p v := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let htop := CompletionAttachTopology.completed_original_spaces d
  letI : T2Space (Completion.Surface d) := htop.2.2.1
  letI : SecondCountableTopology (Completion.Surface d) := htop.2.2.2
  exact PositiveTopFormGluing.gluing (surfaceSignedDomain d)
    (surfaceSignedDomain_open d) (surfaceSignedDomain_cover d)
    (surfaceSignedPartition d) (surfaceSignedPartition_subordinate d)
    (surfaceSignedForm d) (surfaceSignedForm_nonzero d)
    (surfaceSignedForm_overlap d) (surfaceSignedForm_coefficients_smooth d)

private def surfaceGluedOrientation {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    SmoothOrientation (n := 2) (Completion.Surface d) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact Classical.choose (surfaceGlued_exists d)

private theorem surfaceGlued_positive {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : Completion.Surface d) (i : SurfaceSignedIndex d), p ∈ surfaceSignedDomain d i →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < surfaceSignedForm d i p v → 0 < (surfaceGluedOrientation d).topForm p v := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  exact (Classical.choose_spec (surfaceGlued_exists d)).2

/-- The actual glued orientation has the original source positivity at all
    core interior points; boundary remains a separate obligation. -/
private theorem surfaceGlued_core_positive_interior {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      (𝓡∂ 2).IsInteriorPoint p → Completion.PositiveSourceFrame d p v →
      0 < (surfaceGluedOrientation d).topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  let P := interiorAtlasData 2 (PuncturedSource d)
  letI := P.charts
  letI := P.manifold
  dsimp only
  intro p v hp hv
  let c : InteriorCarrier 2 (PuncturedSource d) := ⟨p, hp⟩
  let x := (extChartAt (𝓡 2) c) c
  have hx : x ∈ (interiorSign d c).region := (interiorSign d c).center_mem
  have hleft : (extChartAt (𝓡 2) c).symm x = c :=
    (extChartAt (𝓡 2) c).left_inv (mem_extChartAt_source c)
  have hpoint : (((extChartAt (𝓡 2) c).symm x :
      InteriorCarrier 2 (PuncturedSource d)) : PuncturedSource d) = p := by
    rw [hleft]
  let v₀ : Fin 2 → E2 := v
  let G : PuncturedSource d → Prop := fun y => Completion.PositiveSourceFrame d y v₀
  have hv₀ : G p := hv
  have hv_at_chart : G (((extChartAt (𝓡 2) c).symm x :
      InteriorCarrier 2 (PuncturedSource d)) : PuncturedSource d) := hpoint.symm ▸ hv₀
  have hlocal : 0 < interiorSignedForm d c (Completion.surfaceCore d p)
      (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
    let F : PuncturedSource d → Prop := fun y =>
      0 < interiorSignedForm d c (Completion.surfaceCore d y)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) y (v₀ i))
    have hc : F (((extChartAt (𝓡 2) c).symm x :
        InteriorCarrier 2 (PuncturedSource d)) : PuncturedSource d) :=
      interiorSignedForm_core_positive d c x hx v₀ hv_at_chart
    have h : F p := hpoint ▸ hc
    change F p
    exact h
  have hdom : Completion.surfaceCore d p ∈ surfaceSignedDomain d (.inl c) := by
    exact interiorSignedDomain_center d c
  exact surfaceGlued_positive d (Completion.surfaceCore d p) (.inl c) hdom _ hlocal

private theorem model2_operator_determinant_continuous :
    Continuous (fun L : Model 2 →L[ℝ] Model 2 =>
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => L (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hc : Continuous (fun L : Model 2 →L[ℝ] Model 2 => b.toMatrix (fun i => L (b i))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have heval : Continuous (fun L : Model 2 →L[ℝ] Model 2 => L (b j)) :=
      continuous_id.clm_apply continuous_const
    have hproj : Continuous (fun L : Model 2 →L[ℝ] Model 2 =>
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Model 2 →L[ℝ] ℝ) (L (b j))) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Model 2 →L[ℝ] ℝ).continuous.comp heval
    simpa only [b, Basis.toMatrix_apply, Basis.coord_apply, EuclideanSpace.basisFun_repr,
      PiLp.proj_apply] using! hproj
  have hdet : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  simpa only [Basis.det_apply, Function.comp_def, b] using! hdet.comp hc


private theorem halfspace2_within_jacobian_continuous (f : Model 2 → Model 2) (x : Model 2)
    (hx : x ∈ range (𝓡∂ 2)) (hf : ContDiffWithinAt ℝ ∞ f (range (𝓡∂ 2)) x) :
    ContinuousWithinAt (fun y => (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderivWithin ℝ f (range (𝓡∂ 2)) y (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (range (𝓡∂ 2)) x := by
  have hD : ContinuousWithinAt (fun y => fderivWithin ℝ f (range (𝓡∂ 2)) y)
      (range (𝓡∂ 2)) x :=
    hf.continuousWithinAt_fderivWithin (𝓡∂ 2).uniqueDiffOn (by simp) hx
  exact model2_operator_determinant_continuous.continuousAt.comp_continuousWithinAt hD


private theorem boundary_source_coordinate_contDiffWithinAt {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) :
    ContDiffWithinAt ℝ ∞
      ((Subtype.val : PuncturedSource d → E2) ∘ (extChartAt (𝓡∂ 2) p).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p) := by
  have hsrc : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞
      (Subtype.val : PuncturedSource d → E2) p :=
    (source_inclusion_smooth d).contMDiffAt
  have hcoord : ContMDiffWithinAt 𝓘(ℝ, Model 2) 𝓘(ℝ, E2) ∞
      ((Subtype.val : PuncturedSource d → E2) ∘ (extChartAt (𝓡∂ 2) p).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p) :=
    contMDiffAt_iff_source.mp hsrc
  exact hcoord.contDiffWithinAt

/-- Literal completed seam chart through actual B97 source core, written in
    that same original source boundary chart. -/
private theorem boundary_core_seam_coordinate_contDiffWithinAt {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    ContDiffWithinAt ℝ ∞ (e ∘ Completion.surfaceCore d ∘ (extChartAt (𝓡∂ 2) p).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he hp
  have he_smooth : ContMDiffAt (𝓡 2) 𝓘(ℝ, E2) ∞ e
      (Completion.surfaceCore d p) :=
    contMDiffAt_of_mem_maximalAtlas he hp
  have hmap : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞
      (e ∘ Completion.surfaceCore d) p :=
    he_smooth.comp p S.core_smooth.contMDiffAt
  have hcoord : ContMDiffWithinAt 𝓘(ℝ, Model 2) 𝓘(ℝ, E2) ∞
      ((e ∘ Completion.surfaceCore d) ∘ (extChartAt (𝓡∂ 2) p).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p) :=
    contMDiffAt_iff_source.mp hmap
  simpa only [Function.comp_assoc] using hcoord.contDiffWithinAt

/-- Fixed source-boundary chart coordinates of any actual smooth immersion
    into E2 have an injective within-Jacobian, including at boundary points. -/
private theorem source_halfspace_coordinate_jacobian_injective {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) (f : PuncturedSource d → E2)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ f p)
    (hinj : Function.Injective (mvfderiv (𝓡∂ 2) f p)) :
    Function.Injective (fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ 2) p).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p)) := by
  let E := extChartAt (𝓡∂ 2) p
  let x := E p
  have hsource : p ∈ E.source := mem_extChartAt_source p
  have htarget : x ∈ E.target := E.map_source hsource
  have hleft : E.symm x = p := E.left_inv hsource
  have hInv := (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ 2) htarget).injective
  have hfMD := hf.mdifferentiableAt (by simp)
  have hiMD := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 2) htarget
  have hu := (𝓡∂ 2).uniqueMDiffOn x ((extChartAt_target_subset_range p) htarget)
  have hchain := mvfderiv_comp_mfderivWithin_of_eq hfMD hiMD hu hleft
  rw [mvfderivWithin_eq_fderivWithin] at hchain
  have hcomp : Function.Injective ((fderivWithin ℝ (f ∘ E.symm)
      (range (𝓡∂ 2)) x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) := by
    rw [hchain]
    intro u v huv
    apply hInv
    apply hinj
    change mvfderiv (𝓡∂ 2) f p
        (mfderivWithin 𝓘(ℝ, Model 2) (𝓡∂ 2) E.symm (range (𝓡∂ 2)) x u) =
      mvfderiv (𝓡∂ 2) f p
        (mfderivWithin 𝓘(ℝ, Model 2) (𝓡∂ 2) E.symm (range (𝓡∂ 2)) x v) at huv
    exact huv
  intro u v huv
  change fderivWithin ℝ (f ∘ E.symm) (range (𝓡∂ 2)) x u =
    fderivWithin ℝ (f ∘ E.symm) (range (𝓡∂ 2)) x v at huv
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  apply N.symm.injective
  apply hcomp
  change fderivWithin ℝ (f ∘ E.symm) (range (𝓡∂ 2)) x (N (N.symm u)) =
    fderivWithin ℝ (f ∘ E.symm) (range (𝓡∂ 2)) x (N (N.symm v))
  rw [N.apply_symm_apply, N.apply_symm_apply]
  exact huv


private theorem boundary_core_seam_coordinate_jacobian_injective {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    Function.Injective (fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘
      (extChartAt (𝓡∂ 2) p).symm) (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he hp
  have hme : e ∈ IsManifold.maximalAtlas (𝓡 2) 1 (Completion.Surface d) :=
    (IsManifold.maximalAtlas_subset_of_le (I := 𝓡 2) (by simp)) he
  have heInv := (isInvertible_mfderiv_extend hme hp).injective
  have heCoord : Function.Injective (mvfderiv (𝓡 2) e (Completion.surfaceCore d p)) := by
    intro u v huv
    apply heInv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (Completion.surfaceCore d p))).injective
    simpa [mvfderiv, ContinuousLinearMap.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! huv
  have hcore := surfaceCore_mfderiv_injective d p
  have hcoreMD : MDifferentiableAt (𝓡∂ 2) (𝓡 2)
      (Completion.surfaceCore d) p :=
    S.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have heMD : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2)
      e (Completion.surfaceCore d p) :=
    (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have hgInj : Function.Injective (mvfderiv (𝓡∂ 2) (e ∘ Completion.surfaceCore d) p) := by
    rw [mvfderiv_comp p heMD hcoreMD]
    intro u v huv
    apply hcore
    apply heCoord
    change mvfderiv (𝓡 2) e (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p u) =
      mvfderiv (𝓡 2) e (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v) at huv
    exact huv
  apply source_halfspace_coordinate_jacobian_injective d p (e ∘ Completion.surfaceCore d) ?_ hgInj
  exact (contMDiffAt_of_mem_maximalAtlas he hp).comp p S.core_smooth.contMDiffAt


private theorem halfspace2_within_jacobian_ne_zero (f : E2 → E2) (x : E2)
    (hinj : Function.Injective (fderivWithin ℝ f (range (𝓡∂ 2)) x)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderivWithin ℝ f (range (𝓡∂ 2)) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≠ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change b.det ((fderivWithin ℝ f (range (𝓡∂ 2)) x).toLinearMap ∘ b) ≠ 0
  rw [b.det_comp, b.det_self, mul_one]
  intro hz
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hz
  exact hz (LinearMap.ker_eq_bot.mpr hinj)

/-- Product of the two actual source and completed-chart coordinate
    determinants in one fixed original source half-space chart. -/
private def boundaryRayProduct {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2))
    (sgn : ℝ) (x : Model 2) : ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderivWithin ℝ ((Subtype.val : PuncturedSource d → E2) ∘
        (extChartAt (𝓡∂ 2) p).symm) (range (𝓡∂ 2)) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) *
    (sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘
        (extChartAt (𝓡∂ 2) p).symm) (range (𝓡∂ 2)) x (EuclideanSpace.basisFun (Fin 2) ℝ i)))

private theorem boundaryRayProduct_continuousWithinAt {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2))
    (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    ContinuousWithinAt (boundaryRayProduct d p e sgn) (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he hp
  have hx : (extChartAt (𝓡∂ 2) p) p ∈ range (𝓡∂ 2) :=
    (extChartAt_target_subset_range p) (mem_extChartAt_target p)
  have hsrc := halfspace2_within_jacobian_continuous _ _ hx (boundary_source_coordinate_contDiffWithinAt d p)
  have hcore := halfspace2_within_jacobian_continuous _ _ hx
    (boundary_core_seam_coordinate_contDiffWithinAt d p e he hp)
  exact hsrc.mul (continuousWithinAt_const.mul hcore)

private theorem boundaryRayProduct_ne_zero {K : Representative} (d : ImmersedDisk K)
    (p : PuncturedSource d) (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2))
    (sgn : ℝ) (hs : sgn ≠ 0) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    boundaryRayProduct d p e sgn ((extChartAt (𝓡∂ 2) p) p) ≠ 0 := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he hp
  apply mul_ne_zero
  · apply halfspace2_within_jacobian_ne_zero
    exact source_halfspace_coordinate_jacobian_injective d p _ (source_inclusion_smooth d).contMDiffAt
      (source_inclusion_mvfderiv_injective d p)
  · apply mul_ne_zero hs
    apply halfspace2_within_jacobian_ne_zero
    exact boundary_core_seam_coordinate_jacobian_injective d p e he hp

private def boundaryApproachTime {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    CollarTime (globalCollarWidth d) := by
  have hw : 0 < globalCollarWidth d := (globalCollarWidth_properties d).1
  have hden : 0 < (n : ℝ) + 2 := by positivity
  refine ⟨globalCollarWidth d / ((n : ℝ) + 2), le_of_lt (div_pos hw hden), ?_⟩
  rw [div_lt_iff₀ hden]
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

private theorem boundaryApproachTime_pos {K : Representative} (d : ImmersedDisk K) (n : ℕ) :
    0 < (boundaryApproachTime d n : ℝ) := by
  change 0 < globalCollarWidth d / ((n : ℝ) + 2)
  exact div_pos (globalCollarWidth_properties d).1 (by positivity)

private theorem boundaryApproachTime_tendsto {K : Representative} (d : ImmersedDisk K) :
    Tendsto (boundaryApproachTime d) atTop (𝓝 (globalCollarTimeZero d)) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto (fun n : ℕ => globalCollarWidth d / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      ((tendsto_const_div_atTop_nhds_zero_nat (globalCollarWidth d)).comp (tendsto_add_atTop_nat 2))
  simpa only [boundaryApproachTime, globalCollarTimeZero] using h

private theorem outerBoundaryApproach_tendsto {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Tendsto (fun n => restrictedOuterSourceCollar d (z, boundaryApproachTime d n)) atTop
      (𝓝 (restrictedOuterSourceCollar d (z, globalCollarTimeZero d))) := by
  have hpairs : Tendsto (fun n : ℕ => (z, boundaryApproachTime d n)) atTop
      (𝓝 (z, globalCollarTimeZero d)) :=
    (tendsto_const_nhds (x := z)).prodMk_nhds (boundaryApproachTime_tendsto d)
  have hc : ContinuousAt (restrictedOuterSourceCollar d) (z, globalCollarTimeZero d) :=
    (restrictedOuterSourceCollar_smooth d).continuous.continuousAt
  exact hc.tendsto.comp hpairs

private theorem innerBoundaryApproach_tendsto {K : Representative} (d : ImmersedDisk K) (z : Circle) :
    Tendsto (fun n => restrictedInnerSourceCollar d (z, boundaryApproachTime d n)) atTop
      (𝓝 (restrictedInnerSourceCollar d (z, globalCollarTimeZero d))) := by
  have hpairs : Tendsto (fun n : ℕ => (z, boundaryApproachTime d n)) atTop
      (𝓝 (z, globalCollarTimeZero d)) :=
    (tendsto_const_nhds (x := z)).prodMk_nhds (boundaryApproachTime_tendsto d)
  have hc : ContinuousAt (restrictedInnerSourceCollar d) (z, globalCollarTimeZero d) :=
    (restrictedInnerSourceCollar_smooth d).continuous.continuousAt
  exact hc.tendsto.comp hpairs

private def boundaryApproachNegativeSeam {K : Representative}
    (d : ImmersedDisk K) (z : Circle) (n : ℕ) : NegativeSeam d :=
  ⟨(z, negativeTime d (boundaryApproachTime d n)), by
    change -(boundaryApproachTime d n : ℝ) < 0
    exact neg_neg_of_pos (boundaryApproachTime_pos d n)⟩

private theorem outer_boundary_approach_negative_core {K : Representative}
    (d : ImmersedDisk K) (z : Circle) (n : ℕ) :
    (outerNegativeCore d (boundaryApproachNegativeSeam d z n) : PuncturedSource d) =
      restrictedOuterSourceCollar d (z, boundaryApproachTime d n) := by
  change restrictedOuterSourceCollar d _ = restrictedOuterSourceCollar d _
  apply congrArg (restrictedOuterSourceCollar d)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change -(-(boundaryApproachTime d n : ℝ)) = (boundaryApproachTime d n : ℝ)
    exact neg_neg _

private theorem inner_boundary_approach_negative_core {K : Representative}
    (d : ImmersedDisk K) (z : Circle) (n : ℕ) :
    (innerNegativeCore d (boundaryApproachNegativeSeam d z n) : PuncturedSource d) =
      restrictedInnerSourceCollar d (z, boundaryApproachTime d n) := by
  change restrictedInnerSourceCollar d _ = restrictedInnerSourceCollar d _
  apply congrArg (restrictedInnerSourceCollar d)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change -(-(boundaryApproachTime d n : ℝ)) = (boundaryApproachTime d n : ℝ)
    exact neg_neg _

private theorem two_jacobian_sign_of_positive_frame
    (A B : E2 →ₗ[ℝ] E2) (sgn : ℝ) (v : Fin 2 → E2)
    (ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (A ∘ v))
    (hb : 0 < sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (B ∘ v)) :
    0 < LinearMap.det A * (sgn * LinearMap.det B) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change 0 < b.det (A ∘ v) at ha
  change 0 < sgn * b.det (B ∘ v) at hb
  rw [b.det_comp] at ha hb
  have hv : b.det v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ha
    exact (lt_irrefl (0 : ℝ)) ha
  have hp : 0 < (b.det v * b.det v) *
      (LinearMap.det A * (sgn * LinearMap.det B)) := by
    have h := mul_pos ha hb
    convert h using 1 <;> ring
  exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr hv)).mp hp

private theorem positive_frame_of_two_jacobian_sign
    (A B : E2 →ₗ[ℝ] E2) (sgn : ℝ) (v : Fin 2 → E2)
    (ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (A ∘ v))
    (hprod : 0 < LinearMap.det A * (sgn * LinearMap.det B)) :
    0 < sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (B ∘ v) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change 0 < b.det (A ∘ v) at ha
  change 0 < sgn * b.det (B ∘ v)
  rw [b.det_comp] at ha ⊢
  have hA : LinearMap.det A ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha
    exact (lt_irrefl (0 : ℝ)) ha
  have h : 0 < (LinearMap.det A * LinearMap.det A) *
      (sgn * (LinearMap.det B * b.det v)) := by
    have hp := mul_pos ha hprod
    convert hp using 1 <;> ring
  exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr hA)).mp h

/-- The actual source and completion chart derivatives on every tangent vector
    are represented by the corresponding fixed half-space Jacobians. -/

private theorem boundaryRayProduct_positive_of_sequence
    (F : E2 → ℝ) (x₀ : E2) (x : ℕ → E2)
    (hcont : ContinuousWithinAt F (range (𝓡∂ 2)) x₀)
    (hx : Tendsto x atTop (𝓝 x₀))
    (hmem : ∀ᶠ n in atTop, x n ∈ range (𝓡∂ 2))
    (hpos : ∀ᶠ n in atTop, 0 < F (x n))
    (hne : F x₀ ≠ 0) : 0 < F x₀ := by
  have hwithin : Tendsto x atTop (𝓝[range (𝓡∂ 2)] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hmem⟩
  have hlim : Tendsto (fun n => F (x n)) atTop (𝓝 (F x₀)) :=
    hcont.tendsto.comp hwithin
  have hnonneg : 0 ≤ F x₀ := by
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds) hlim
    exact hpos.mono fun _ h => le_of_lt h
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Coordinates of the original tangent vector in its own fixed half-space
    chart turn the manifold derivative into the actual within Jacobian. -/

private theorem source_boundary_chart_mvfderiv_chain {K : Representative}
    (d : ImmersedDisk K) (p₀ p : PuncturedSource d)
    (hp : p ∈ (extChartAt (𝓡∂ 2) p₀).source)
    (g : PuncturedSource d → Model 2)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Model 2) g p)
    (v : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) g p v =
      fderivWithin ℝ (g ∘ (extChartAt (𝓡∂ 2) p₀).symm)
        (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p₀) p)
        (mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p₀) p v) := by
  let e : OpenPartialHomeomorph (PuncturedSource d) (EuclideanHalfSpace 2) :=
    chartAt (EuclideanHalfSpace 2) p₀
  let x := (extChartAt (𝓡∂ 2) p₀) p
  have hm : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 (PuncturedSource d) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanHalfSpace 2) p₀)
  have hs : p ∈ (e.extend (𝓡∂ 2)).source := by
    simpa [e, extChartAt] using hp
  have hs' : p ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hs
  have hx : x = (e.extend (𝓡∂ 2)) p := rfl
  have ht : x ∈ (e.extend (𝓡∂ 2)).target := by
    rw [hx]
    exact (e.extend (𝓡∂ 2)).map_source hs
  have hleft : (e.extend (𝓡∂ 2)).symm x = p := by
    rw [hx]
    exact (e.extend (𝓡∂ 2)).left_inv hs
  have hi := mdifferentiableWithinAt_extend_symm hm ht
  have hu := (𝓡∂ 2).uniqueMDiffOn x (e.extend_target_subset_range ht)
  have hg' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Model 2) g
      ((e.extend (𝓡∂ 2)).symm x) := by rw [hleft]; exact hg
  have hcomp := mvfderiv_comp_mfderivWithin x hg' hi hu
  rw [mvfderivWithin_eq_fderivWithin] at hcomp
  let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hchart : E.symm (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Model 2) (e.extend (𝓡∂ 2)) p v := by
    change E.symm (E (mfderiv (𝓡∂ 2) 𝓘(ℝ, Model 2) (e.extend (𝓡∂ 2)) p v)) = _
    exact E.symm_apply_apply _
  have hback : mfderivWithin 𝓘(ℝ, Model 2) (𝓡∂ 2)
      (e.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) x
      (E.symm (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v)) = v := by
    rw [hchart, hx]
    have h := congrArg (fun T => T v)
      (mfderivWithin_extend_symm_comp_mfderiv_extend' hm hs')
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using! h
  have h := congrArg (fun T => T (E.symm
    (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v))) hcomp
  -- Explicitly expose the two CLM applications and the equivalence's coe.
  change fderivWithin ℝ (g ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) x
      (E (E.symm (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v))) =
    mvfderiv (𝓡∂ 2) g ((e.extend (𝓡∂ 2)).symm x)
      (mfderivWithin 𝓘(ℝ, Model 2) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm
        (range (𝓡∂ 2)) x (E.symm (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v))) at h
  rw [E.apply_symm_apply, hback, hleft] at h
  change mvfderiv (𝓡∂ 2) g p v =
    fderivWithin ℝ (g ∘ (e.extend (𝓡∂ 2)).symm) (range (𝓡∂ 2)) x
      (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) p v)
  exact h.symm


private theorem source_boundary_core_chart_on_vector {K : Representative}
    (d : ImmersedDisk K) (p₀ p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    p ∈ (extChartAt (𝓡∂ 2) p₀).source →
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source → ∀ v : TangentSpace (𝓡∂ 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, E2) e (Completion.surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v) =
      fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘ (extChartAt (𝓡∂ 2) p₀).symm)
        (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p₀) p)
        (mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p₀) p v) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro hp he hepoint v
  have heMD : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) e (Completion.surfaceCore d p) :=
    (contMDiffAt_of_mem_maximalAtlas he hepoint).mdifferentiableAt (by simp)
  have hcMD : MDifferentiableAt (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p :=
    S.core_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := mvfderiv_comp_apply p heMD hcMD v
  have h2 := source_boundary_chart_mvfderiv_chain d p₀ p hp
    (e ∘ Completion.surfaceCore d) (heMD.comp p hcMD) v
  have hchain := h1.symm.trans h2
  change (mfderiv (𝓡 2) 𝓘(ℝ, E2) e (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p v) : E2) =
    fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘ (extChartAt (𝓡∂ 2) p₀).symm)
      (range (𝓡∂ 2)) ((extChartAt (𝓡∂ 2) p₀) p)
      (mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p₀) p v) at hchain
  exact hchain

private theorem boundaryRayProduct_sign_of_actual_positive {K : Representative}
    (d : ImmersedDisk K) (p₀ p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    p ∈ (extChartAt (𝓡∂ 2) p₀).source →
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      Completion.PositiveSourceFrame d p v →
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) →
      0 < boundaryRayProduct d p₀ e sgn ((extChartAt (𝓡∂ 2) p₀) p) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro hp he hepoint v hv hpositive
  let x := (extChartAt (𝓡∂ 2) p₀) p
  let A := (fderivWithin ℝ ((Subtype.val : PuncturedSource d → E2) ∘
    (extChartAt (𝓡∂ 2) p₀).symm) (range (𝓡∂ 2)) x).toLinearMap
  let B := (fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘
    (extChartAt (𝓡∂ 2) p₀).symm) (range (𝓡∂ 2)) x).toLinearMap
  let w : Fin 2 → E2 := fun i => mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p₀) p (v i)
  have hsrc : (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) = A ∘ w := by
    funext i
    exact source_boundary_chart_mvfderiv_chain d p₀ p hp _
      ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp)) (v i)
  have hcore : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i))) = B ∘ w := by
    funext i
    exact source_boundary_core_chart_on_vector d p₀ p e hp he hepoint (v i)
  have ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (A ∘ w) := by
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) at hv
    rw [hsrc] at hv
    exact hv
  have hb : 0 < sgn * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (B ∘ w) := by
    rw [surfaceChartForm_apply_of_mem d e sgn _ hepoint] at hpositive
    rw [hcore] at hpositive
    exact hpositive
  have hsign := two_jacobian_sign_of_positive_frame A B sgn w ha hb
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change 0 < b.det (A ∘ b) * (sgn * b.det (B ∘ b))
  rw [b.det_comp, b.det_comp, b.det_self, mul_one, mul_one]
  exact hsign

private theorem boundaryRayProduct_actual_positive_of_sign {K : Representative}
    (d : ImmersedDisk K) (p₀ p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    p ∈ (extChartAt (𝓡∂ 2) p₀).source →
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source →
    0 < boundaryRayProduct d p₀ e sgn ((extChartAt (𝓡∂ 2) p₀) p) →
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      Completion.PositiveSourceFrame d p v →
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro hp he hepoint hprod v hv
  let x := (extChartAt (𝓡∂ 2) p₀) p
  let A := (fderivWithin ℝ ((Subtype.val : PuncturedSource d → E2) ∘
    (extChartAt (𝓡∂ 2) p₀).symm) (range (𝓡∂ 2)) x).toLinearMap
  let B := (fderivWithin ℝ (e ∘ Completion.surfaceCore d ∘
    (extChartAt (𝓡∂ 2) p₀).symm) (range (𝓡∂ 2)) x).toLinearMap
  let w : Fin 2 → E2 := fun i => mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) p₀) p (v i)
  have hsrc : (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) = A ∘ w := by
    funext i
    exact source_boundary_chart_mvfderiv_chain d p₀ p hp _
      ((source_inclusion_smooth d).contMDiffAt.mdifferentiableAt (by simp)) (v i)
  have hcore : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, E2) e (Completion.surfaceCore d p)
      (mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i))) = B ∘ w := by
    funext i
    exact source_boundary_core_chart_on_vector d p₀ p e hp he hepoint (v i)
  have ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (A ∘ w) := by
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2) p (v i)) at hv
    rw [hsrc] at hv
    exact hv
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hp' : 0 < LinearMap.det A * (sgn * LinearMap.det B) := by
    change 0 < b.det (A ∘ b) * (sgn * b.det (B ∘ b)) at hprod
    rw [b.det_comp, b.det_comp, b.det_self, mul_one, mul_one] at hprod
    exact hprod
  have hb := positive_frame_of_two_jacobian_sign A B sgn w ha hp'
  rw [surfaceChartForm_apply_of_mem d e sgn _ hepoint, hcore]
  exact hb

-- Open issues to check in the next authorized strict run: the coercion in
-- `change` for hchart/hchain, the `E.apply_symm_apply` simp after coe_coe,
-- and typed `rw [hcore]` under determinant at implicit transparency. No extra
-- premise, altered domain or boundary derivative replaced by ordinary derivative.

private theorem boundary_chart_positive_of_approach {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d)
    (e : OpenPartialHomeomorph (Completion.Surface d) (Model 2)) (sgn : ℝ)
    (q : ℕ → PuncturedSource d) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface d) →
    Completion.surfaceCore d p ∈ e.source → sgn ≠ 0 →
    Tendsto q atTop (𝓝 p) →
    (∀ᶠ n in atTop, ∃ v : Fin 2 → TangentSpace (𝓡∂ 2) (q n),
      Completion.PositiveSourceFrame d (q n) v ∧
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d (q n))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (q n) (v i))) →
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      Completion.PositiveSourceFrame d p v →
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro he hepoint hs hq hframes v hv
  let E := extChartAt (𝓡∂ 2) p
  have hEs : ∀ᶠ n in atTop, q n ∈ E.source := by
    exact hq.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)
  have hces : ∀ᶠ n in atTop, Completion.surfaceCore d (q n) ∈ e.source :=
    (S.core_smooth.continuous.continuousAt.tendsto.comp hq).eventually
      (e.open_source.mem_nhds hepoint)
  have hcoords : Tendsto (fun n => E (q n)) atTop (𝓝 (E p)) :=
    (continuousAt_extChartAt (I := 𝓡∂ 2) p).tendsto.comp hq
  have hmem : ∀ᶠ n in atTop, E (q n) ∈ range (𝓡∂ 2) := by
    filter_upwards [hEs] with n hn
    exact (extChartAt_target_subset_range p) (E.map_source hn)
  have hpositive : ∀ᶠ n in atTop, 0 < boundaryRayProduct d p e sgn (E (q n)) := by
    filter_upwards [hEs, hces, hframes] with n hn hn' ⟨w, hw, hw'⟩
    exact boundaryRayProduct_sign_of_actual_positive d p (q n) e sgn hn he hn' w hw hw'
  have hzero : boundaryRayProduct d p e sgn (E p) ≠ 0 :=
    boundaryRayProduct_ne_zero d p e sgn hs he hepoint
  have hlim := boundaryRayProduct_positive_of_sequence _ _ _
    (boundaryRayProduct_continuousWithinAt d p e sgn he hepoint) hcoords hmem hpositive hzero
  exact boundaryRayProduct_actual_positive_of_sign d p p e sgn
    (mem_extChartAt_source p) he hepoint hlim v hv

private theorem boundary_outer_actual_chart_positive {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) (a : Circle × Completion.SeamTime d)
    (ha : (a.2 : ℝ) = 0) (he : Completion.surfaceCore d p = Completion.outerSurfaceSeam d a) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p, Completion.PositiveSourceFrame d p v →
      0 < outerSignedForm d a.1 (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro v hv
  let e := outerSourceSeamChart d (a.1, referenceSeamTime d)
  let sgn := (outerAngularSign d a.1).sign
  have hs : sgn ≠ 0 := by
    rcases (outerAngularSign d a.1).sign_value with h | h <;> simp [sgn, h]
  have hpdom : Completion.surfaceCore d p ∈ outerSignedDomain d a.1 := by
    rw [he]
    exact outerSignedDomain_covers_seam d a.1 a.2
  have hep : Completion.surfaceCore d p ∈ e.source := outerSignedDomain_subset_chart d a.1 hpdom
  have hpoint : p = restrictedOuterSourceCollar d (a.1, globalCollarTimeZero d) := by
    have ht : (a.2 : ℝ) ≤ 0 := le_of_eq ha
    have htzero : Completion.compactSeamTime d a.2 ht = globalCollarTimeZero d := by
      apply Subtype.ext
      simp only [Completion.compactSeamTime, globalCollarTimeZero, ha, neg_zero]
    have hseam : Completion.outerSurfaceSeam d a =
        Completion.surfaceCore d (restrictedOuterSourceCollar d (a.1, globalCollarTimeZero d)) := by
      simp only [Completion.outerSurfaceSeam, dif_pos ht]
      rw [htzero]
    exact (completion_core_embeddings d).2.1.injective (he.trans hseam)
  let q : ℕ → PuncturedSource d := fun n => restrictedOuterSourceCollar d
    (a.1, boundaryApproachTime d n)
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [hpoint]
    exact outerBoundaryApproach_tendsto d a.1
  have hframes : ∀ᶠ n in atTop, ∃ w : Fin 2 → TangentSpace (𝓡∂ 2) (q n),
      Completion.PositiveSourceFrame d (q n) w ∧
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d (q n))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (q n) (w i)) := by
    apply Filter.Eventually.of_forall
    intro n
    let b := boundaryApproachNegativeSeam d a.1 n
    have hqeq : (outerNegativeCore d b : PuncturedSource d) = q n :=
      outer_boundary_approach_negative_core d a.1 n
    rw [← hqeq]
    obtain ⟨w, hw⟩ := source_positive_frame_exists d (outerNegativeCore d b)
    refine ⟨w, hw, ?_⟩
    have hb : b.val.1 ∈ (outerAngularSign d a.1).region := by
      change a.1 ∈ (outerAngularSign d a.1).region
      exact (outerAngularSign d a.1).center_mem
    have h := outerSignedForm_negative_core_positive d a.1 b hb w hw
    simpa only [outerSignedForm, e, sgn] using! h
  exact boundary_chart_positive_of_approach d p e sgn q (S.outer_charts (a.1, referenceSeamTime d)) hep hs hq hframes v hv

private theorem boundary_inner_actual_chart_positive {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d) (a : Circle × Completion.SeamTime d)
    (ha : (a.2 : ℝ) = 0) (he : Completion.surfaceCore d p = Completion.innerSurfaceSeam d a) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    letI := S.manifold
    ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p, Completion.PositiveSourceFrame d p v →
      0 < innerSignedForm d a.1 (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro v hv
  let e := innerSourceSeamChart d (a.1, referenceSeamTime d)
  let sgn := (innerAngularSign d a.1).sign
  have hs : sgn ≠ 0 := by
    rcases (innerAngularSign d a.1).sign_value with h | h <;> simp [sgn, h]
  have hpdom : Completion.surfaceCore d p ∈ innerSignedDomain d a.1 := by
    rw [he]
    exact innerSignedDomain_covers_seam d a.1 a.2
  have hep : Completion.surfaceCore d p ∈ e.source := innerSignedDomain_subset_chart d a.1 hpdom
  have hpoint : p = restrictedInnerSourceCollar d (a.1, globalCollarTimeZero d) := by
    have ht : (a.2 : ℝ) ≤ 0 := le_of_eq ha
    have htzero : Completion.compactSeamTime d a.2 ht = globalCollarTimeZero d := by
      apply Subtype.ext
      simp only [Completion.compactSeamTime, globalCollarTimeZero, ha, neg_zero]
    have hseam : Completion.innerSurfaceSeam d a =
        Completion.surfaceCore d (restrictedInnerSourceCollar d (a.1, globalCollarTimeZero d)) := by
      simp only [Completion.innerSurfaceSeam, dif_pos ht]
      rw [htzero]
    exact (completion_core_embeddings d).2.1.injective (he.trans hseam)
  let q : ℕ → PuncturedSource d := fun n => restrictedInnerSourceCollar d
    (a.1, boundaryApproachTime d n)
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [hpoint]
    exact innerBoundaryApproach_tendsto d a.1
  have hframes : ∀ᶠ n in atTop, ∃ w : Fin 2 → TangentSpace (𝓡∂ 2) (q n),
      Completion.PositiveSourceFrame d (q n) w ∧
      0 < surfaceChartForm d e sgn (Completion.surfaceCore d (q n))
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) (q n) (w i)) := by
    apply Filter.Eventually.of_forall
    intro n
    let b := boundaryApproachNegativeSeam d a.1 n
    have hqeq : (innerNegativeCore d b : PuncturedSource d) = q n :=
      inner_boundary_approach_negative_core d a.1 n
    rw [← hqeq]
    obtain ⟨w, hw⟩ := source_positive_frame_exists d (innerNegativeCore d b)
    refine ⟨w, hw, ?_⟩
    have hb : b.val.1 ∈ (innerAngularSign d a.1).region := by
      change a.1 ∈ (innerAngularSign d a.1).region
      exact (innerAngularSign d a.1).center_mem
    have h := innerSignedForm_negative_core_positive d a.1 b hb w hw
    simpa only [innerSignedForm, e, sgn] using! h
  exact boundary_chart_positive_of_approach d p e sgn q (S.inner_charts (a.1, referenceSeamTime d)) hep hs hq hframes v hv

/-- Proposed body for surfaceGlued_core_positive_boundary after the preceding
    helpers elaborate; this does not replace the registered explicit fail yet. -/

private theorem boundary_gluing_consumer_draft {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      (𝓡∂ 2).IsBoundaryPoint p → Completion.PositiveSourceFrame d p v →
      0 < (surfaceGluedOrientation d).topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  dsimp only
  intro p v hp hv
  rcases boundary_core_seam_cover d p hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · have hdom : Completion.surfaceCore d p ∈ surfaceSignedDomain d (.inr (.inl a.1)) := by
      change Completion.surfaceCore d p ∈ outerSignedDomain d a.1
      rw [he]
      exact outerSignedDomain_covers_seam d a.1 a.2
    have hlocal := boundary_outer_actual_chart_positive d p a ha he v hv
    exact surfaceGlued_positive d (Completion.surfaceCore d p) (.inr (.inl a.1)) hdom _ hlocal
  · have hdom : Completion.surfaceCore d p ∈ surfaceSignedDomain d (.inr (.inr a.1)) := by
      change Completion.surfaceCore d p ∈ innerSignedDomain d a.1
      rw [he]
      exact innerSignedDomain_covers_seam d a.1 a.2
    have hlocal := boundary_inner_actual_chart_positive d p a ha he v hv
    exact surfaceGlued_positive d (Completion.surfaceCore d p) (.inr (.inr a.1)) hdom _ hlocal

/- Boundary proof plan, approved as ordinary mathematics by Root:
Fix an original boundary chart and the literal collar curve p(t)=collar(z,-t),
t ≤ 0. The actual B86 collar and original core/chart maps are C∞, so the
source-frame and seam-core Jacobian scalar coefficients are continuous within
the fixed half-space chart. B97 and the actual collar/charts have invertible
differentials, hence these coefficients are nonzero at t=0. Existing negative
ray positivity passes to the closed nonnegative half-line as t tends to 0;
nonzero upgrades the limiting value to strictly positive. The one-dimensional
space of top alternating forms then gives every original positive frame.
The fixed-chart within-derivative, transport and limit bodies are not yet
implemented; this is not a PASS, an extra assumption, or an existence oracle. -/
private theorem surfaceGlued_core_positive_boundary {K : Representative} (d : ImmersedDisk K) :
    let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      (𝓡∂ 2).IsBoundaryPoint p → Completion.PositiveSourceFrame d p v →
      0 < (surfaceGluedOrientation d).topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  exact boundary_gluing_consumer_draft d

/-- Internal certificate contains actual B104-constructed orientation and the
    whole original core-positivity property; no certificate is an input. -/
private structure SurfaceCert {K : Representative} (d : ImmersedDisk K) where
  orientation : let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    SmoothOrientation (n := 2) (Completion.Surface d)
  positive : let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
    letI := S.charts
    ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
      Completion.PositiveSourceFrame d p v →
      0 < orientation.topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i))

private theorem surfaceCert_exists {K : Representative} (d : ImmersedDisk K) :
    Nonempty (SurfaceCert d) := by
  let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
  letI := S.charts
  letI := S.manifold
  refine ⟨⟨surfaceGluedOrientation d, ?_⟩⟩
  dsimp only
  intro p v hp
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · exact surfaceGlued_core_positive_interior d p v hi hp
  · exact surfaceGlued_core_positive_boundary d p v hb hp

/-- The actual selected surface orientation is the certificate choice. -/
noncomputable def surfaceOrientationData :
    ∀ {K : Representative} (d : ImmersedDisk K),
      let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
      letI := S.charts
      SmoothOrientation (n := 2) (Completion.Surface d) :=
  fun {K} d => (Classical.choice (surfaceCert_exists d)).orientation

theorem surfaceOrientation_core :
    ∀ {K : Representative} (d : ImmersedDisk K),
      let S := CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d
      letI := S.charts
      ∀ (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
        Completion.PositiveSourceFrame d p v →
        0 < (surfaceOrientationData d).topForm (Completion.surfaceCore d p)
          (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) := by
  dsimp only
  intro K d
  exact (Classical.choice (surfaceCert_exists d)).positive

theorem surfaceOrientation_full_value :
    @surfaceOrientationData =
      (fun {K : Representative} (d : ImmersedDisk K) =>
        (Classical.choice (surfaceCert_exists d)).orientation) := rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B108:CONTRACTS_WRITTEN:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B94SURFACE:PARTIAL_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.CompletionSourceOrientation

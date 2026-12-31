import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixFamiliesAreUniformlyLipschitzOnEachCompactSpatialCylinder
import KnotHolonomy.ProofExecution20261113.OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison

open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000


open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open MeasureTheory
open KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
set_option maxHeartbeats 23500000

open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
open Filter
set_option maxHeartbeats 26500000
open KnotHolonomy.ProofExecution20261113
open OriginalSmoothMatrixFamiliesAreUniformlyLipschitzOnEachCompactSpatialCylinder
open OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch
open KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality

namespace KnotHolonomy.ProofExecution20261113.OriginalRawSourceFamiliesAreUniformlyLipschitzOnEveryCompactExterior

theorem the_same_raw_full_and_reference_forms_have_their_true_uniform_native_time_bounds_in_every_spatial_row :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (ι : ℝ → fullBirthParameterOpen m hm),
      (∀ t ∈ Icc 0 U, (ι t).val = t) →
    let E := fun (p : Complement K) i => patchedConeFrame K (ν : ℝ) 1 p i
    let F := fun (t : ℝ) => (sourceFullNativeAF m hm (ι t)).form
    let R := fun (t : ℝ) => (sourceReferenceAF m hm (Ω t)).form
    ∀ Z : Set (Complement K), IsCompact Z →
      ∀ i : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Z, ∀ s ∈ Icc (0 : ℝ) U, ∀ t ∈ Icc (0 : ℝ) U,
        ‖F t p (E p i) - F s p (E p i)‖ ≤ C * |t - s| ∧
        ‖R t p (E p i) - R s p (E p i)‖ ≤ C * |t - s| := by
  classical
  intro m hm U Ω K ν hν ι hι E F R Z hZ i
  let V := fullBirthParameterOpen m hm
  let j : ℝ → V := fun t => if h : t ∈ V then ⟨t,h⟩ else
    ⟨0, zero_mem_fullBirthParameterOpen m hm⟩
  have hjval (t : ℝ) (ht : t ∈ V) : (j t).val = t := by
    simp only [j, dite_eq_left ht]
  have hj (t : ℝ) (ht : t ∈ Icc 0 U) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ j t := by
    apply (ContMDiffAt.subtypeVal_comp_iff V j t).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [V.isOpen.mem_nhds (fullBirthParameter_contains_target m hm ht)] with y hy
    exact hjval y hy
  have heq (t : ℝ) (ht : t ∈ Icc 0 U) : ι t = j t :=
    Subtype.ext ((hι t ht).trans (hjval t (fullBirthParameter_contains_target m hm ht)).symm)
  have hΩ (t : ℝ) (ht : t ∈ Icc 0 U) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Ω t := by
    have ha := (the_actual_native_frequency_is_analytic_and_inverts_the_original_parameter_including_both_endpoints
      m hm).2.2.2 t ht
    exact ha.1.contMDiffAt.of_le le_top
  let e := SourceMarkedFamilyAlignment.fixedComplementDiffeomorph m hm
  let T := fun z : Complement K × ℝ =>
    tangentMap (𝓡 3) (𝓡 3) e
      (⟨z.1, E z.1 i⟩ : TangentBundle (𝓡 3) (Complement K))
  have hT : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3).tangent ∞ T :=
    (e.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      ((patchedConeFrame_contMDiff K hν.ne' 1 i).comp contMDiff_fst)
  let W := SourceExistingFamilyTransport.sourceWeyl
  let A : Matrix2 →L[ℝ] Matrix2 :=
    ((LinearMap.mulRight ℝ ((W⁻¹ : SU2) : Matrix2)).comp
      (LinearMap.mulLeft ℝ (W : Matrix2))).toContinuousLinearMap
  have hA : ContMDiff 𝓘(ℝ, Matrix2) 𝓘(ℝ, Matrix2) ∞ A := A.contMDiff
  let G := fun z : Complement K × ℝ =>
    (sourceFullNativeAF m hm (j z.2)).form z.1 (E z.1 i)
  let Q := fun z : Complement K × ℝ => R z.2 z.1 (E z.1 i)
  have hG (p : Complement K) (_hp : p ∈ Z) (s : ℝ) (hs : s ∈ Icc 0 U) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) 1 G (p,s) := by
    have ht : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : Complement K × ℝ => j z.2) (p,s) :=
      (hj s hs).comp (p,s) contMDiffAt_snd
    have h := (targetFullNativeForm_joint_contMDiff m hm).contMDiffAt.comp (p,s)
      ((hT (p,s)).prodMk ht)
    simp only [G, sourceFullNativeAF, framedPullback_apply]
    exact (hA.contMDiffAt.comp (p,s) h).of_le (by simp)
  have hQ (p : Complement K) (_hp : p ∈ Z) (s : ℝ) (hs : s ∈ Icc 0 U) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) 1 Q (p,s) := by
    have ht : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : Complement K × ℝ => Ω z.2) (p,s) :=
      (hΩ s hs).comp (p,s) contMDiffAt_snd
    have h := (targetReferenceForm_joint_contMDiff m hm).contMDiffAt.comp (p,s)
      ((hT (p,s)).prodMk ht)
    simp only [Q, R, sourceReferenceAF, framedPullback_apply]
    exact (hA.contMDiffAt.comp (p,s) h).of_le (by simp)
  obtain ⟨C, hC, hg⟩ :=
    the_actual_time_derivatives_of_a_jointly_smooth_matrix_family_have_one_uniform_bound_on_each_compact_cylinder
      K Z U hZ G hG
  obtain ⟨B, _, hq⟩ :=
    the_actual_time_derivatives_of_a_jointly_smooth_matrix_family_have_one_uniform_bound_on_each_compact_cylinder
      K Z U hZ Q hQ
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
  intro p hp s hs t ht
  constructor
  · dsimp only [F]
    rw [heq t ht, heq s hs]
    exact (hg p hp s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact (hq p hp s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalRawSourceFamiliesAreUniformlyLipschitzOnEveryCompactExterior

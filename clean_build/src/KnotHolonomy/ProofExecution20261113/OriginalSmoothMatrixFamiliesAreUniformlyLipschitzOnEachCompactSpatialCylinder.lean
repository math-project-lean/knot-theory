import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixFamiliesAreUniformlyLipschitzOnEachCompactSpatialCylinder

theorem the_actual_time_derivatives_of_a_jointly_smooth_matrix_family_have_one_uniform_bound_on_each_compact_cylinder :
  ∀ (K : Representative) (Z : Set (Complement K)) (b : ℝ), IsCompact Z →
    ∀ H : Complement K × ℝ → Matrix2,
      (∀ p ∈ Z, ∀ s ∈ Icc (0 : ℝ) b,
        ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) 1 H (p, s)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Z, ∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
        ‖H (p, t) - H (p, s)‖ ≤ C * |t - s| := by
  intro K Z b hZ H hH
  let F : (Complement K × ℝ) → ℝ → Matrix2 := fun z t => H (z.1, t)
  let D : (Complement K × ℝ) → ℝ →L[ℝ] Matrix2 := fun z => fderiv ℝ (F z) z.2
  have hD : ContinuousOn D (Z ×ˢ Icc 0 b) := by
    intro z hz
    have hproj : ContMDiff (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        ((𝓡 3).prod 𝓘(ℝ, ℝ)) 1
        (fun w : (Complement K × ℝ) × ℝ => (w.1.1, w.2)) :=
      (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
    have hF : ContMDiffAt (((𝓡 3).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, Matrix2) 1 (Function.uncurry F) (z, z.2) :=
      (hH z.1 hz.1 z.2 hz.2).comp (z, z.2) (hproj (z, z.2))
    have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Matrix2))
      (J := (𝓡 3).prod 𝓘(ℝ, ℝ)) (m := 0) (n := 1) F Prod.snd
      hF contMDiffAt_snd (by simp)
    simp +unfoldPartialApp only [inTangentCoordinates,
      inCoordinates_tangent_bundle_core_model_space] at hd
    have he : (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) (F y) y.2) =
        (fun y => fderiv ℝ (F y) y.2) := by
      funext y
      rw [mfderiv_eq_fderiv]
      rfl
    rw [he] at hd
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hZ.prod isCompact_Icc).bddAbove_image hD.norm
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro p hp s hs t ht
  have hdiff (r : ℝ) (hr : r ∈ Icc 0 b) :
      DifferentiableAt ℝ (fun y : ℝ => H (p, y)) r := by
    have hi : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) 1 (fun y : ℝ => (p, y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact ((hH p hp r hr).comp r (hi r)).contDiffAt.differentiableAt (by simp)
  have hbound (r : ℝ) (hr : r ∈ Icc 0 b) :
      ‖fderiv ℝ (fun y : ℝ => H (p, y)) r‖ ≤ max 0 C := by
    have hle : ‖D (p, r)‖ ≤ C := hC ⟨(p, r), ⟨hp, hr⟩, rfl⟩
    exact hle.trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hs ht

end KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixFamiliesAreUniformlyLipschitzOnEachCompactSpatialCylinder

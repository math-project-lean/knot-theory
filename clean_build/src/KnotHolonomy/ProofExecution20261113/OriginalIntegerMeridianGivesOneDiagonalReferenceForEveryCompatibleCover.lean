import KnotHolonomy.FullContracts20261013.BoundaryModelRetained
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization
import KnotHolonomy.FullContracts20261013.FloerConstruction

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegerMeridianGivesOneDiagonalReferenceForEveryCompatibleCover

theorem the_original_integer_meridian_supplies_a_flat_diagonal_reference_with_all_periods_and_all_compatible_normal_forms :
  ∀ (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ),
    (φ (collarBasedPositiveMeridian K b p)).toAdd = 1 →
    ∀ freq : ℝ, ∃ A : FlatConnection K,
      holonomy A b = (integerMeridianPower (freq * (2 * Real.pi))).comp φ ∧
      IsFlat A.val ∧
      (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
        ∃ a : ℝ, A.val.val p v = a • BoundaryModel.generator) ∧
      (∀ ν ell : ℕ, (ν : ℝ) * freq = (ell : ℝ) → BoundaryModel.NormalForm K ν ell A.val) ∧
      ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius K ∧ NativeCollarNormalForm K A.val.val freq β r := by
  intro K b p φ hmer freq
  rw [collarBasedPositiveMeridian_eq_basedRadialMeridian] at hmer
  obtain ⟨A, hA, hreg, hflat, hhol, hdiag, β, hβ, hsource⟩ :=
    exists_global_normalized_abelianConnection K b p freq φ hmer
  let F : FlatConnection K := ⟨⟨A, hA, hreg⟩, hflat⟩
  let ρ := collarExtensionInnerRadius K
  let r := KnotHolonomy.Handoff20261011.nativeCollarCommonRadius K ρ
  have hr : 0 < r :=
    KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_pos K ρ (collarExtensionInnerRadius_pos K)
  have hi : r ≤ innerRadius K :=
    KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_le_inner K ρ
  have hs : r ≤ ρ :=
    KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_le_source K ρ
  have hc : NativeCollarNormalForm K F.val.val freq β r :=
    KnotHolonomy.Handoff20261011.nativeCollarNormalForm_of_sourcePullback
      K A freq β ρ r hi hs hsource
  refine ⟨F, hhol, ?_, hdiag, ?_, β, r, hβ, hr, hi, hc⟩
  · intro x u v
    exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] Matrix2 =>
      T u v) (F.property x)
  · intro ν ell hcompat
    exact normalForm_of_nativeCollar K ν ell F.val freq hcompat β hβ r hr hi hc

end KnotHolonomy.ProofExecution20261113.OriginalIntegerMeridianGivesOneDiagonalReferenceForEveryCompatibleCover

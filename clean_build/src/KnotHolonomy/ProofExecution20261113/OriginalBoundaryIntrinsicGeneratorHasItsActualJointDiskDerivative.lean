import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

local instance jointDiskCoefficientPathNormedGroup : NormedAddCommGroup MatrixCoefficientPath :=
  inferInstance

local instance jointDiskCoefficientPathNormedSpace : NormedSpace ℝ MatrixCoefficientPath :=
  inferInstance

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative

private def assembleCoordinateDerivatives (m k : ℕ) :
    (Fin k → ((Fin m → ℝ) →L[ℝ] Matrix2)) →L[ℝ]
      ((Fin m → ℝ) →L[ℝ] (Fin k → Matrix2)) :=
  ({ toFun := fun T => ContinuousLinearMap.pi T
     map_add' := fun T U => by ext v i; rfl
     map_smul' := fun a T => by ext v i; rfl } :
      (Fin k → ((Fin m → ℝ) →L[ℝ] Matrix2)) →ₗ[ℝ]
        ((Fin m → ℝ) →L[ℝ] (Fin k → Matrix2))).mkContinuous 1 <| by
    intro T
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg v))).2
    intro i
    exact ((T i).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm T i) (norm_nonneg v))

theorem the_same_original_boundary_intrinsic_generator_has_its_actual_joint_disk_derivative :
  ∀ (K : Representative) (P : IntrinsicGenerator K),
      let Disk := {z : ℂ // ‖z‖ ≤ 1}
      let path := fun (A : SmoothConnection K) (i : Fin P.arity) (z : Disk) =>
        curveCoefficientPath (𝓡 3) A.1 A.2.2 (P.tori.curve i z.val)
          (P.tori.curve_smooth i z.val z.property)
      ∃ (F : AmbientClassFunction P.arity) (L : ℝ), 0 < L ∧
        (∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U) ∧
        (∀ U : Fin P.arity → SU2, ‖fderiv ℝ F.scalar (fun i => (U i : Matrix2))‖ ≤ L) ∧
        ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
          let B := fun (p : (Fin m → ℝ) × Disk) (i : Fin P.arity) =>
            matrixMultiplicationPath (path (affineConnection A V p.1) i p.2)
          let E := fun (z : Disk) (i : Fin P.arity) =>
            matrixMultiplicationPathCLM.comp (finitePathCombinationCLM (fun j : Fin m => path (V j) i z))
          let U := fun (p : (Fin m → ℝ) × Disk) (i : Fin P.arity) =>
            (intrinsicHolonomyTuple P (affineConnection A V p.1) p.2.val p.2.property i : Matrix2)
          let row := fun (p : (Fin m → ℝ) × Disk) =>
            intrinsicIntegrand P (affineConnection A V p.1) p.2.val
          ∀ (c₀ : Fin m → ℝ) (r : ℝ), 0 ≤ r →
            let Q : Set ((Fin m → ℝ) × Disk) :=
              Metric.closedBall c₀ r ×ˢ Set.univ
            ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ) * h = 1 ∧
              (∀ p ∈ Q, ∀ i : Fin P.arity, |h| * ‖B p i‖ < 1) ∧
              let D := fun (p : (Fin m → ℝ) × Disk) =>
                ContinuousLinearMap.pi (fun i : Fin P.arity =>
                  (subdivisionEndpointDerivative h (B p i) n).comp (E p.2 i))
              let Dr := fun (p : (Fin m → ℝ) × Disk) =>
                P.disk_density.density p.2.val • (fderiv ℝ F.scalar (U p)).comp (D p)
              ContinuousOn U Q ∧ ContinuousOn D Q ∧ ContinuousOn row Q ∧ ContinuousOn Dr Q ∧
              (∀ p ∈ Q,
                (∀ i : Fin P.arity, U p i = subdivisionEndpoint h (B p i) n) ∧
                HasFDerivAt (fun c => U (c,p.2)) (D p) p.1 ∧
                HasFDerivAt (fun c => row (c,p.2)) (Dr p) p.1) ∧
              ∃ M > (0 : ℝ), ∀ p ∈ Q, ‖Dr p‖ ≤ M := by
  intro K P Disk path
  obtain ⟨F, L, hL, hAgreement, hClassBound, hClassSlices⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative K P
  obtain ⟨_, hDensity, hJointPaths⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K P
  refine ⟨F, L, hL, hAgreement, hClassBound, ?_⟩
  intro m A V B E U row c₀ r hr Q
  obtain ⟨hB, hE, hBound⟩ := hJointPaths m A V
  obtain ⟨bound, hBoundPositive, hCoefficientBound, _⟩ := hBound c₀ r hr
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  have hnPositive : 0 < (n : ℝ) := hBoundPositive.trans hn
  let h : ℝ := (n : ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr hnPositive
  have hend : (n : ℝ) * h = 1 := mul_inv_cancel₀ hnPositive.ne'
  have hSmall (p : (Fin m → ℝ) × Disk) (hp : p ∈ Q) (i : Fin P.arity) :
      |h| * ‖B p i‖ < 1 := by
    calc
      |h| * ‖B p i‖ = ‖B p i‖ / (n : ℝ) := by
        rw [abs_of_pos hh, div_eq_mul_inv]
        exact mul_comm _ _
      _ < 1 := (div_lt_one hnPositive).2 ((hCoefficientBound p.1 hp.1 p.2 i).trans_lt hn)
  refine ⟨n, h, hh, hend, hSmall, ?_⟩
  intro D Dr
  let contract : Set MatrixCoefficientPath := {b | |h| * ‖b‖ < 1}
  have hEndpointContinuous : ContinuousOn (fun b => subdivisionEndpoint h b n) contract :=
    fun b hb => (subdivisionEndpoint_contDiffAt h b hb n).continuousAt.continuousWithinAt
  have hEndpointDerivativeContinuous :
      ContinuousOn (fun b => subdivisionEndpointDerivative h b n) contract := by
    have hFDeriv : ContinuousOn (fderiv ℝ (fun b => subdivisionEndpoint h b n)) contract :=
      fun b hb =>
        ((subdivisionEndpoint_contDiffAt h b hb n).continuousAt_fderiv (by simp)).continuousWithinAt
    exact hFDeriv.congr fun b hb => (subdivisionEndpoint_hasFDerivAt h b hb n).fderiv.symm
  have hBslot (i : Fin P.arity) : Continuous (fun p => B p i) :=
    (continuous_apply i).comp hB
  have hEslot (i : Fin P.arity) : Continuous (fun p : (Fin m → ℝ) × Disk => E p.2 i) :=
    (continuous_apply i).comp (hE.comp continuous_snd)
  have hEndpoint (p : (Fin m → ℝ) × Disk) (hp : p ∈ Q) (i : Fin P.arity) :
      U p i = subdivisionEndpoint h (B p i) n := by
    let a := affineConnection A V p.1
    apply Eq.symm
    exact subdivisionEndpoint_eq_holonomy (path a i p.2) (fun t => a.2.1 _ _)
      hh (hSmall p hp i) n hend
  have hU : ContinuousOn U Q := by
    apply continuousOn_pi.mpr
    intro i
    exact (hEndpointContinuous.comp (hBslot i).continuousOn (fun p hp => hSmall p hp i)).congr
      fun p hp => hEndpoint p hp i
  have hD : ContinuousOn D Q := by
    let slots := fun (p : (Fin m → ℝ) × Disk) (i : Fin P.arity) =>
      (subdivisionEndpointDerivative h (B p i) n).comp (E p.2 i)
    have hSlots : ContinuousOn slots Q := by
      apply continuousOn_pi.mpr
      intro i
      have hOuter : ContinuousOn
          (fun p : (Fin m → ℝ) × Disk => subdivisionEndpointDerivative h (B p i) n) Q :=
        hEndpointDerivativeContinuous.comp (hBslot i).continuousOn (fun p hp => hSmall p hp i)
      have hInner : ContinuousOn (fun p : (Fin m → ℝ) × Disk => E p.2 i) Q :=
        (hEslot i).continuousOn
      exact ContinuousOn.clm_comp (𝕜 := ℝ) hOuter hInner
    exact (assembleCoordinateDerivatives m P.arity).continuous.comp_continuousOn hSlots
  have hRowFormula (p : (Fin m → ℝ) × Disk) : row p =
      P.disk_density.density p.2.val * F.scalar (U p) := by
    calc
      row p = P.disk_density.density p.2.val *
          P.class_function.scalar
            (intrinsicHolonomyTuple P (affineConnection A V p.1) p.2.val p.2.property) :=
        (hClassSlices m A V p.2.val p.2.property).2.2.2.1 p.1
      _ = _ := congrArg (fun a : ℝ => P.disk_density.density p.2.val * a)
        (hAgreement (intrinsicHolonomyTuple P (affineConnection A V p.1) p.2.val p.2.property)).symm
  have hDensityQ : ContinuousOn (fun p : (Fin m → ℝ) × Disk => P.disk_density.density p.2.val) Q :=
    (hDensity.comp continuous_snd).continuousOn
  have hRow : ContinuousOn row Q :=
    (hDensityQ.mul (F.smooth.continuous.comp_continuousOn hU)).congr
      fun p _ => hRowFormula p
  have hDr : ContinuousOn Dr Q :=
    hDensityQ.smul (((F.smooth.continuous_fderiv (by simp)).comp_continuousOn hU).clm_comp hD)
  refine ⟨hU, hD, hRow, hDr, ?_, ?_⟩
  · intro p hp
    have hDerivative : HasFDerivAt (fun c => U (c, p.2)) (D p) p.1 := by
      apply hasFDerivAt_pi.mpr
      intro i
      exact curveHolonomy_affine_hasFDerivAt (𝓡 3) A.1 (fun j => (V j).1) A.2.1
        (fun j => (V j).2.1) A.2.2 (fun j => (V j).2.2)
        (P.tori.curve i p.2.val) (P.tori.curve_smooth i p.2.val p.2.property)
        p.1 hh (hSmall p hp i) n hend
    have hFcar : HasFDerivAt F.scalar (fderiv ℝ F.scalar (U p)) (U p) :=
      (F.smooth.differentiable (by simp) (U p)).hasFDerivAt
    have hChain := (hFcar.comp p.1 hDerivative).const_smul (P.disk_density.density p.2.val)
    have hEquality : (fun c => row (c, p.2)) =
        fun c => P.disk_density.density p.2.val * F.scalar (U (c, p.2)) :=
      funext fun c => hRowFormula (c, p.2)
    refine ⟨hEndpoint p hp, hDerivative, ?_⟩
    rw [hEquality]
    exact hChain
  · have hDiskEq : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
      ext z
      change (‖z‖ ≤ 1) ↔ z ∈ Metric.closedBall (0 : ℂ) 1
      simp only [Metric.mem_closedBall, dist_zero_right]
    have hDiskSet : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
      rw [hDiskEq]
      exact isCompact_closedBall _ _
    let : CompactSpace Disk := isCompact_iff_compactSpace.mp hDiskSet
    have hCompact : IsCompact Q := (isCompact_closedBall c₀ r).prod isCompact_univ
    obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hDr
    refine ⟨max M 0 + 1, by positivity, ?_⟩
    intro p hp
    exact (hM p hp).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_joint_disk_derivative

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative

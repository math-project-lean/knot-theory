import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeBoundaryLift001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCapAdjoint001

/-!
The actual fixed incoming four-ball cover, restricted to its SAME planar
divisor complement, has a single whole-punctured-cap gauge. It is the
already constructed boundary lift composed with literal radial projection.
The base projection and its radial boundary readback commute exactly.

The resulting gauge solves the original boundary connection pulled back
through that exact base map. No product metric, local root chart, filled
axis extension, or positive-isotropy identification is inferred here.
DRAFT_UNCOMPILED: same-source build and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001 SourceActualIncomingBoundaryNative001
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryGauge001
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001
open SourceActualTwoCapAdjointParallelGauge

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def actualIncomingNativeCapProjection (n : ℕ) : C(incomingComplementOpen,incomingComplementOpen) where
  toFun q := ⟨incomingNativeBallMap n q.val,
    fun h => q.property ((incomingNativeBallMap_divisor_iff n q.val).mp h)⟩
  continuous_toFun := ((incomingNativeBallMap n).continuous.comp continuous_subtype_val).subtype_mk _

theorem actualIncomingNativeCapProjection_value (n : ℕ) (q : incomingComplementOpen) :
    (actualIncomingNativeCapProjection n q).val.val = incomingNativeCover n q.val.val := rfl

theorem actualIncomingNativeCapProjection_surjective (n : ℕ) (hn : 0<n) :
    Surjective (actualIncomingNativeCapProjection n) := by
  intro q
  obtain ⟨p,hp⟩ := incomingNativeBallMap_surjective n hn q.val
  have hdiv : p ∉ incomingCapDivisor := by
    intro h
    exact q.property (hp ▸ (incomingNativeBallMap_divisor_iff n p).mpr h)
  exact ⟨⟨p,hdiv⟩,Subtype.ext hp⟩

theorem actualIncomingCapNormal_ne_zero (q : incomingComplementOpen) :
    incomingNormalCoordinate q.val.val ≠ 0 := by
  intro h
  exact q.property ((incomingNormalCoordinate_zero_iff q.val.val).mp h)

theorem actualIncomingNativeCapProjection_smooth (n : ℕ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (actualIncomingNativeCapProjection n) := by
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : incomingComplementOpen => incomingNativeCover n q.val.val) := by
    intro q
    exact ContDiffAt.comp_contMDiffAt
      (f := fun r : incomingComplementOpen => r.val.val) (x := q)
      (incomingNativeCover_smoothAt n (actualIncomingCapNormal_ne_zero q))
      (incomingComplement_value_smooth q)
  apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
  apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
  exact hv

/-- Literal radial normalization commutes with the SAME fixed-ball cover. -/
theorem actualIncomingNativeCapProjection_radial (n : ℕ) (q : incomingComplementOpen) :
    incomingRadialProjection (actualIncomingNativeCapProjection n q) =
      incomingNativeBoundaryMap n (incomingRadialProjection q) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [incomingRadialProjection_value,incomingNativeBoundaryMap_value,
    actualIncomingNativeCapProjection_value,incomingNativeCover_norm,
    incomingRadialProjection_value,incomingNativeCover_nonneg_smul n _ (inv_nonneg.mpr (norm_nonneg _))]

def actualIncomingNativeCapBoundaryLift (n : ℕ) :
    C(incomingComplementOpen,ActualIncomingBoundaryCover n) :=
  (actualIncomingNativeBoundaryLift n).comp incomingRadialProjection

theorem actualIncomingNativeCapBoundaryLift_projection (n : ℕ) (q : incomingComplementOpen) :
    actualIncomingBoundaryProjection n (actualIncomingNativeCapBoundaryLift n q) =
      incomingRadialProjection (actualIncomingNativeCapProjection n q) := by
  change actualIncomingBoundaryProjection n
    (actualIncomingNativeBoundaryLift n (incomingRadialProjection q)) = _
  rw [actualIncomingNativeBoundaryLift_projection,actualIncomingNativeCapProjection_radial]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

def actualIncomingNativeCapGauge (q : incomingComplementOpen) : SU2 :=
  actualIncomingBoundaryGauge S hS anchor hR hAb (actualIncomingNativeCapBoundaryLift nu q)

theorem actualIncomingNativeCapGauge_boundary (q : incomingComplementOpen) :
    actualIncomingNativeCapGauge S hS anchor hR hAb q =
      actualIncomingNativeBoundaryGauge S hS anchor hR hAb (incomingRadialProjection q) := rfl

theorem actualIncomingNativeCapGauge_matrix_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,Matrix2) ∞
      (fun q => (actualIncomingNativeCapGauge S hS anchor hR hAb q : Matrix2)) :=
  (actualIncomingNativeBoundaryGauge_matrix_smooth S hS anchor hR hAb).comp
    incomingRadialProjection_smooth

theorem actualIncomingNativeCapGauge_operator_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ModelEnd) ∞
      (fun q => actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q)) := by
  intro q
  exact actualModelGaugeOperator_contMDiffAt (𝓡 4) _
    (actualIncomingNativeCapGauge_matrix_smooth S hS anchor hR hAb q)

theorem actualIncomingNativeCapGauge_inverse_operator_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ,ModelEnd) ∞
      (fun q => actualModelGaugeOperator ((actualIncomingNativeCapGauge S hS anchor hR hAb q)⁻¹)) := by
  intro q
  apply actualModelGaugeOperator_contMDiffAt (𝓡 4)
    (fun r => (actualIncomingNativeCapGauge S hS anchor hR hAb r)⁻¹)
  exact matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt
    (actualIncomingNativeCapGauge_matrix_smooth S hS anchor hR hAb q)

/-- The whole fixed-ball punctured gauge solves the pulled-back original
matrix equation in every actual cap tangent direction. -/
theorem actualIncomingNativeCapGauge_parallel (q : incomingComplementOpen)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4)
        (fun r => (actualIncomingNativeCapGauge S hS anchor hR hAb r : Matrix2)) q v +
      (S.boundary false).val (incomingRadialProjection (actualIncomingNativeCapProjection nu q))
        (mfderiv (𝓡 4) (𝓡 3)
          (fun r => incomingRadialProjection (actualIncomingNativeCapProjection nu r)) q v) *
        (actualIncomingNativeCapGauge S hS anchor hR hAb q : Matrix2) = 0 := by
  let f := incomingRadialProjection
  let i := incomingNativeBoundaryMap nu
  let g := actualIncomingNativeBoundaryGauge S hS anchor hR hAb
  have hf := (incomingRadialProjection_smooth q).mdifferentiableAt (by simp)
  have hi := (incomingNativeBoundaryMap_smooth nu (f q)).mdifferentiableAt (by simp)
  have hg := (actualIncomingNativeBoundaryGauge_matrix_smooth S hS anchor hR hAb (f q)).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp_apply_of_eq q hg hf rfl v
  have hbase := mfderiv_comp_apply_of_eq q hi hf rfl v
  have hP := actualIncomingNativeBoundaryGauge_parallel S hS anchor hR hAb (f q)
    (mfderiv (𝓡 4) (𝓡 3) f q v)
  change mvfderiv (𝓡 3) (fun r => (g r : Matrix2)) (f q)
      (mfderiv (𝓡 4) (𝓡 3) f q v) +
    (S.boundary false).val (i (f q))
      (mfderiv (𝓡 3) (𝓡 3) i (f q) (mfderiv (𝓡 4) (𝓡 3) f q v)) * (g (f q) : Matrix2) = 0 at hP
  rw [←hd,←hbase] at hP
  have hread : (fun r : incomingComplementOpen =>
      incomingRadialProjection (actualIncomingNativeCapProjection nu r)) = fun r => i (f r) :=
    funext (actualIncomingNativeCapProjection_radial nu)
  rw [actualIncomingNativeCapProjection_radial,hread]
  exact hP

#print axioms actualIncomingNativeCapProjection_radial
#print axioms actualIncomingNativeCapBoundaryLift_projection
#print axioms actualIncomingNativeCapGauge_matrix_smooth
#print axioms actualIncomingNativeCapGauge_parallel
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001

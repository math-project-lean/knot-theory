import KnotHolonomy.ContractRevision20261029.NativeFlatKernelCurlPairing
import KnotHolonomy.ContractRevision20261029.ActualElectricKernelRegularScope
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The original Abelian boundary supplies the literal flatness needed
for closed-kernel splitting.  The SAME electric input has zero scalar
coordinate, and its actual forcing coefficient against the scalar kernel
projection is consequently zero almost everywhere by the proved time
equation.  No vanishing of the full nonlinear kernel source is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelScalarSource
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open NativeFlatHessianCoreEnergy NativeFlatClosedKernelSplit
open ActualElectricNativeMaximal ActualElectricKernelTimeEquation ActualElectricKernelIntegrability
open ActualElectricKernelTail OriginalTailRealExtension ActualWeakEndBandTime

private theorem inner_scalarFiberProjection (v w : RealForm) :
    inner ℝ v (nativeScalarFiberProjection w) = inner ℝ (v 0) (w 0) := by
  simp [nativeScalarFiberProjection,zeroFormInclusion,PiLp.inner_apply,Fin.sum_univ_succ]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Actual original boundary data, not a new flatness input, supply both
pieces of each original closed/minimal kernel element. -/
theorem actualOriginalKernel_split
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    let T := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2
    let P := nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
    (P xi,0) ∈ T.graph ∧ (xi-P xi,0) ∈ T.graph := by
  apply nativeFlat_closedKernel_split _ (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 _ xi hxi
  intro p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact (hAbelian side).1 p v w

/-- The SAME electric field pairs to zero with any scalar projection.
This is a pointwise-in-time identity of genuine spatial L2 integrals,
using only the already defined zero scalar input coordinate. -/
theorem actualElectricKernelCoefficient_scalar_projection_eq_zero
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (t : Completion.PositiveTime) :
    actualElectricKernelCoefficient S hS u z0 side
      (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) xi) t = 0 := by
  unfold actualElectricKernelCoefficient
  apply integral_eq_zero_of_ae
  have hproj := nativeScalarFiberProjection.coeFn_compLpL xi
  filter_upwards [hproj] with x hx
  change inner ℝ (fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
    (actualWeakNativeElectricField S hS u side t) x)
    (nativeScalarFiberProjection.compLpL 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) xi x) = 0
  rw [hx,inner_scalarFiberProjection]
  change inner ℝ (0 : HilbertSU2) (xi x 0) = 0
  exact inner_zero_left _

/-- The original scalar kernel source condition is a consequence of the
actual forced time equation and actual electric scalar coordinate.  It
does not set the one-form kernel forcing, or the full forcing, to zero. -/
theorem actualElectricKernelForcing_scalar_projection_ae_zero
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      S (fun _ => True))
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualElectricKernelForcingCoefficient S hS u z0 side
        (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) xi) t = 0 := by
  let xi0 := nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) xi
  let q := actualElectricKernelForcingCoefficient S hS u z0 side xi0
  have hker := (actualOriginalKernel_split S hS hAbelian z0 side xi hxi).1
  have hq := originalTailExtension_integrable q
    (actualElectricKernelForcingCoefficient_integrable S hS
      (delta := S.delta) (phi := S.weight) hRegular hAbelian u z0 side xi0)
  have hw : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi (1 : ℝ) →
      (∫ s, g s • originalTailExtension q s) = 0 := by
    intro g hg hgc hgt
    have he := (actualElectricKernelCoefficient_weak_time_equation S hS hAbelian u z0 side
      xi0 hker g hg hgc hgt).2.2
    have he0 (t : Completion.PositiveTime) : actualElectricKernelCoefficient S hS u z0 side xi0 t = 0 :=
      actualElectricKernelCoefficient_scalar_projection_eq_zero S hS u z0 side xi t
    simp only [he0,mul_zero,integral_zero,neg_zero] at he
    calc
      (∫ s, g s • originalTailExtension q s) = ∫ s, originalTailExtension q s * g s := by
        simp only [smul_eq_mul,mul_comm]
      _ = ∫ t, q t * g t.val ∂nativeEndTailTimeMeasure := originalTailExtension_integral_mul q g
      _ = 0 := by simpa only [q,mul_comm] using he.symm
  have hz := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hq.locallyIntegrable.locallyIntegrableOn (Ioi (1 : ℝ))) hw
  have hm : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  have hreal := hm.quasiMeasurePreserving.ae (ae_restrict_of_ae hz)
  filter_upwards [hreal,originalTailExtension_ae q,nativeEndTailTime_gt_one] with t ht he hgt
  exact he.symm.trans (ht hgt)

#print axioms actualOriginalKernel_split
#print axioms actualElectricKernelCoefficient_scalar_projection_eq_zero
#print axioms actualElectricKernelForcing_scalar_projection_ae_zero
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelScalarSource
end

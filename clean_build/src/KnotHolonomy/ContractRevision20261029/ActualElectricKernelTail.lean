import KnotHolonomy.ContractRevision20261029.ActualElectricKernelIntegrability
import KnotHolonomy.ContractRevision20261029.OriginalTailRealExtension
import KnotHolonomy.ContractRevision20261029.HalfLineWeakL2Tail

/-! Every fixed original closed-kernel coefficient of the SAME actual
electric field has its actual nonlinear source-tail representative.
That representative is locally absolutely continuous and tends to zero.
No self-adjointness, spectral gap, zero forcing, or decay rate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelTail
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricKernelTimeEquation ActualElectricKernelIntegrability ActualWeakEndBandTime
open OriginalTailRealExtension PositiveTimeWeakIntegration
open L1TailPrimitiveWeak HalfLineWeakL2Tail

private theorem originalTailExtension_tail_integral
    (f : Completion.PositiveTime → ℝ) (a : ℝ) :
    (∫ s in Ioi a, originalTailExtension f s) =
      ∫ t, (if a < t.val then f t else 0) ∂nativeEndTailTimeMeasure := by
  rw [← integral_indicator measurableSet_Ioi]
  have hz (s : ℝ) (hs : s ∉ Ioi (1 : ℝ)) :
      (Ioi a).indicator (originalTailExtension f) s = 0 := by
    by_cases ha : s ∈ Ioi a
    · rw [indicator_of_mem ha,originalTailExtension_zero f s hs]
    · exact indicator_of_notMem ha _
  rw [← positiveTimeTail_integral _ hz]
  apply integral_congr_ae
  filter_upwards [originalTailExtension_ae f] with t ht
  by_cases ha : a < t.val
  · rw [indicator_of_mem (show t.val ∈ Ioi a from ha),if_pos ha,ht]
  · rw [indicator_of_notMem (show t.val ∉ Ioi a from ha),if_neg ha]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

def actualElectricKernelTailRepresentative
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) : ℝ → ℝ :=
  negativeTailPrimitive (originalTailExtension
    (actualElectricKernelForcingCoefficient S hS u z0 side xi))

theorem actualElectricKernelTailRepresentative_eq_source_tail
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (a : ℝ) :
    actualElectricKernelTailRepresentative S hS u z0 side xi a =
      -(∫ t, (if a < t.val then actualElectricKernelForcingCoefficient S hS u z0 side xi t else 0)
        ∂nativeEndTailTimeMeasure) := by
  exact congrArg Neg.neg (originalTailExtension_tail_integral
    (actualElectricKernelForcingCoefficient S hS u z0 side xi) a)

theorem actualElectricKernelTailRepresentative_norm_le_source_tail
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (a : ℝ) :
    ‖actualElectricKernelTailRepresentative S hS u z0 side xi a‖ ≤
      ∫ t, (if a < t.val then ‖actualElectricKernelForcingCoefficient S hS u z0 side xi t‖ else 0)
        ∂nativeEndTailTimeMeasure := by
  rw [actualElectricKernelTailRepresentative_eq_source_tail,norm_neg]
  have he (t : Completion.PositiveTime) :
      ‖if a < t.val then actualElectricKernelForcingCoefficient S hS u z0 side xi t else 0‖ =
        if a < t.val then ‖actualElectricKernelForcingCoefficient S hS u z0 side xi t‖ else 0 := by
    split_ifs <;> simp only [norm_zero]
  simpa only [he] using norm_integral_le_integral_norm
    (f := fun t : Completion.PositiveTime =>
      if a < t.val then actualElectricKernelForcingCoefficient S hS u z0 side xi t else 0)
    (μ := nativeEndTailTimeMeasure)

include hphi in
set_option maxHeartbeats 400000 in
/-- The original kernel coefficient has the SAME actual nonlinear
tail representative, locally absolutely continuous and vanishing at
infinity. Equality is with the genuine weak coefficient almost
everywhere; no pointwise regularity of that coefficient is assumed. -/
theorem actualElectricKernel_has_tail_representative
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    let R := actualElectricKernelTailRepresentative S hS u z0 side xi
    (∀ᵐ t ∂nativeEndTailTimeMeasure, actualElectricKernelCoefficient S hS u z0 side xi t = R t.val) ∧
    (∀ a b, AbsolutelyContinuousOnInterval R a b) ∧
    Tendsto R atTop (𝓝 0) := by
  let e := actualElectricKernelCoefficient S hS u z0 side xi
  let q := actualElectricKernelForcingCoefficient S hS u z0 side xi
  have he := originalTailExtension_memLp_two e
    (actualElectricKernelCoefficient_memLp_two S hS hAbelian u z0 side xi)
  have hq := originalTailExtension_integrable q
    (actualElectricKernelForcingCoefficient_integrable S hS hphi hAbelian u z0 side xi)
  have hw : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi (1 : ℝ) →
      (∫ t, originalTailExtension e t * deriv g t) = -(∫ t, originalTailExtension q t * g t) := by
    intro g hg hgc hgt
    rw [originalTailExtension_integral_mul,originalTailExtension_integral_mul]
    have h := (actualElectricKernelCoefficient_weak_time_equation S hS hAbelian u z0 side xi hxi
      g hg hgc hgt).2.2
    have h' : -(∫ t, e t * deriv g t.val ∂nativeEndTailTimeMeasure) =
        ∫ t, q t * g t.val ∂nativeEndTailTimeMeasure := by
      simpa only [e,q,mul_comm] using h
    linarith
  have h := weakL2_has_actual_tail_representative 1 (originalTailExtension e)
    (originalTailExtension q) he hq hw
  refine ⟨?_,h.2.1,h.2.2.1⟩
  have hm : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  have hreal := hm.quasiMeasurePreserving.ae (ae_restrict_of_ae h.1)
  filter_upwards [hreal,originalTailExtension_ae e,nativeEndTailTime_gt_one] with t ht heq hgt
  exact heq.symm.trans (ht hgt)

#print axioms actualElectricKernelTailRepresentative_eq_source_tail
#print axioms actualElectricKernelTailRepresentative_norm_le_source_tail
#print axioms actualElectricKernel_has_tail_representative
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelTail
end

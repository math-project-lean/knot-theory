import KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalTimeForcing
import KnotHolonomy.ContractRevision20261030.ActualSolutionPhysicalBracketTime

/-! Read the SAME original conjugated scalar/selfdual output on the
original InputCore at order S.order. The already proved forcing is this
output minus the SAME actual bracket; no replacement source is selected.
The one successor-order conversion uses the original geometry condition
4 <= S.order internally. SOURCE_ONLY pending kernel validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOriginalCorePhysicalOutput
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceHilbert ProductL2SliceConvergence NativeConeHilbertSeparable
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationPhysicalRows ActualVariationPhysicalTimeForcing
open ActualVariationPhysicalRowBounds ActualSolutionPhysicalBracketTime
open TimeTailCutoffGeometry TimeTailL2Limit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

def actualOriginalCorePhysicalRows
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    NativeEndProduct K side → RealForm :=
  actualEndTensorPhysicalRows S
    (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) z0 side

def actualOriginalCorePhysicalForcing
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    NativeEndProduct K side → RealForm :=
  actualOriginalCorePhysicalRows S b a z0 side -
    actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side

def actualOriginalCorePhysicalOutputHilbert
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualOriginalCorePhysicalRows S b a z0 side)

def actualOriginalCorePhysicalForcingHilbert
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualOriginalCorePhysicalForcing S b a z0 side)

include hS hphi in
theorem actualOriginalCorePhysicalForcing_memLp_two
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    MemLp (actualOriginalCorePhysicalForcing S b a z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have horder : S.order-1+1=S.order := Nat.sub_add_cancel
    (le_trans (by norm_num : (1 : ℕ) ≤ 4) hS.order_admissible)
  have hall := actualRegularPhysicalForcing_memLp_two S hS hphi (S.order-1)
  change ∀ (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1+1))
      (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool),
      MemLp (fun p => actualEndTensorPhysicalRows S
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) z0 side p -
        actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side p)
        2 (nativeProductEndTailMeasure K (nu : ℝ) side) at hall
  rw [horder] at hall
  exact hall b a z0 side

include hS hphi in
theorem actualOriginalCorePhysicalOutput_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) (z0 : Circle) (side : Bool) :
    MemLp (actualOriginalCorePhysicalRows S b a z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hf := actualOriginalCorePhysicalForcing_memLp_two S hS hphi b a z0 side
  have hb := actualCoreBracketPhysicalRows_memLp_two S hS u a ha b z0 side
  have he : actualOriginalCorePhysicalRows S b a z0 side =
      actualOriginalCorePhysicalForcing S b a z0 side +
        actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side := by
    funext p
    exact (sub_add_cancel _ _).symm
  exact (memLp_congr_ae (Eventually.of_forall (congrFun he))).mpr (hf.add hb)

include hS hphi in
theorem actualOriginalCorePhysicalOutputHilbert_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) (z0 : Circle) (side : Bool) :
    MemLp (actualOriginalCorePhysicalOutputHilbert S b a z0 side) 2 nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  exact productL2Slice_memLp_two _
    (actualOriginalCorePhysicalOutput_memLp_two S hS hphi u a ha b z0 side)

include hS hphi in
/-- The identity is between the SAME literal time-slice classes, including
the same original physical representative in the bracket and output. -/
theorem actualOriginalCorePhysicalForcingHilbert_eq_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualOriginalCorePhysicalForcingHilbert S b a z0 side t =
        actualOriginalCorePhysicalOutputHilbert S b a z0 side t -
          actualCoreBracketPhysicalHilbert S b a z0 side t := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let P := actualOriginalCorePhysicalRows S b a z0 side
  let B := actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side
  let F := actualOriginalCorePhysicalForcing S b a z0 side
  have hP := product_memLp_two_slices mu nativeEndTailTimeMeasure
    (actualOriginalCorePhysicalOutput_memLp_two S hS hphi u a ha b z0 side)
  have hB := product_memLp_two_slices mu nativeEndTailTimeMeasure
    (actualCoreBracketPhysicalRows_memLp_two S hS u a ha b z0 side)
  filter_upwards [hP,hB] with t hp hb
  have hf : MemLp (fun x => F (x,t)) 2 mu := hp.sub hb
  change productL2Slice mu F t = productL2Slice mu P t - productL2Slice mu B t
  rw [productL2Slice_eq (f := F) (t := t) mu hf,
    productL2Slice_eq (f := P) (t := t) mu hp,
    productL2Slice_eq (f := B) (t := t) mu hb]
  rfl

include hS hphi in
theorem actualOriginalCorePhysicalForcing_tail_norm_le
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a)
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) (z0 : Circle) (side : Bool) (R : ℕ) :
    (eLpNorm (fun t : Completion.PositiveTime =>
      timeTailCutoff R t.val • actualOriginalCorePhysicalForcingHilbert S b a z0 side t)
      2 nativeEndTailTimeMeasure).toReal ≤
    (eLpNorm (fun t : Completion.PositiveTime =>
      timeTailCutoff R t.val • actualOriginalCorePhysicalOutputHilbert S b a z0 side t)
      2 nativeEndTailTimeMeasure).toReal +
    (eLpNorm (fun t : Completion.PositiveTime =>
      timeTailCutoff R t.val • actualCoreBracketPhysicalHilbert S b a z0 side t)
      2 nativeEndTailTimeMeasure).toReal := by
  let P := actualOriginalCorePhysicalOutputHilbert S b a z0 side
  let B := actualCoreBracketPhysicalHilbert S b a z0 side
  let F := actualOriginalCorePhysicalForcingHilbert S b a z0 side
  have hP := actualOriginalCorePhysicalOutputHilbert_memLp_two S hS hphi u a ha b z0 side
  have hB := actualCoreBracketPhysicalHilbert_memLp_two S hS u a ha b z0 side
  have hbound (t : ℝ) : |timeTailCutoff R t| ≤ 1 := by
    rw [abs_of_nonneg (timeTailCutoff_bounds R t).1]
    exact (timeTailCutoff_bounds R t).2
  have hCP := positiveTime_memLp_scalar_mul P hP (timeTailCutoff R)
    (timeTailCutoff_contDiff R).continuous 1 zero_le_one hbound
  have hCB := positiveTime_memLp_scalar_mul B hB (timeTailCutoff R)
    (timeTailCutoff_contDiff R).continuous 1 zero_le_one hbound
  have he : (fun t : Completion.PositiveTime => timeTailCutoff R t.val • F t) =ᵐ[nativeEndTailTimeMeasure]
      (fun t => timeTailCutoff R t.val • P t) - (fun t => timeTailCutoff R t.val • B t) := by
    filter_upwards [actualOriginalCorePhysicalForcingHilbert_eq_ae S hS hphi u a ha b z0 side]
      with t ht
    change timeTailCutoff R t.val • F t = timeTailCutoff R t.val • P t-timeTailCutoff R t.val • B t
    rw [show F t=P t-B t from ht,smul_sub]
  change (eLpNorm (fun t : Completion.PositiveTime => timeTailCutoff R t.val • F t)
      2 nativeEndTailTimeMeasure).toReal ≤ _
  rw [eLpNorm_congr_ae he]
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hCP.eLpNorm_ne_top,hCB.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := fun t : Completion.PositiveTime => timeTailCutoff R t.val • P t)
      (g := fun t : Completion.PositiveTime => timeTailCutoff R t.val • B t)
      (p := 2) (μ := nativeEndTailTimeMeasure) (by norm_num))
  simpa only [ENNReal.toReal_add hCP.eLpNorm_ne_top hCB.eLpNorm_ne_top] using htri

#print axioms actualOriginalCorePhysicalForcing_memLp_two
#print axioms actualOriginalCorePhysicalOutput_memLp_two
#print axioms actualOriginalCorePhysicalOutputHilbert_memLp_two
#print axioms actualOriginalCorePhysicalForcingHilbert_eq_ae
#print axioms actualOriginalCorePhysicalForcing_tail_norm_le
end KnotHolonomy.ContractRevision20261030.ActualOriginalCorePhysicalOutput
end

import KnotHolonomy.ContractRevision20261030.ActualEndCompactAnnihilator

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY. Fubini carries the SAME genuine target end readout and the
original native compact core tests to the SAME spatial Hilbert time
equation. The actual value and Hessian maps retain their canonical L2
classes, both end signs and the original logarithmic shift.

The four new root modules ActualEndTargetDualCoordinates,
ActualEndAuxiliaryTargetL2, ActualEndCoreTargetPairing and
ActualEndCompactAnnihilator are SOURCE_ONLY dependencies at this cut.
This file adds no time cutoff, graph closure, rough derivative,
Fredholmness or numerical index hypothesis or conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorHilbertTime
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeFredholm
open NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021
open ActualProductEndCoordinateChart ActualProductEndMeasure
open ActualConeCompactTestPairing ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261029
open L2WeakPairingLimit ProductL2SeparatedTests ProductL2SliceHilbert
open NativeL2SpatialTimeTests NativeConeHilbertSeparable
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference
open ActualReferenceCorePhysicalPairing ActualEndAuxiliaryTargetL2
open ActualEndCompactAnnihilator ActualVariationWeakTime

section Pairing
variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]

/-- A separated test is paired with its literal L2 class. The physical
representative is retained through the supplied AE equality, and both
integrability statements are outputs of the same product L2 bound. -/
private theorem separated_pairing_slice_integral
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta))
    (xi : Lp V 2 mu) (g : X → V)
    (hxi : (xi : X → V) =ᵐ[mu] g)
    (h : T → ℝ) (hh : MemLp h 2 eta) :
    Integrable (fun p => inner ℝ (f p) (h p.2 • g p.1)) (mu.prod eta) ∧
    Integrable (fun t => h t * inner ℝ (productL2Slice mu f t) xi) eta ∧
      (∫ p, inner ℝ (f p) (h p.2 • g p.1) ∂mu.prod eta) =
        ∫ t, h t * inner ℝ (productL2Slice mu f t) xi ∂eta := by
  have hg : MemLp g 2 mu := (memLp_congr_ae hxi).mp (Lp.memLp xi)
  have hi := memLp_two_inner_integrable (mu.prod eta) hf
    (separatedL2_memLp mu eta hg hh)
  have ht : Integrable
      (fun t => h t * (∫ x, inner ℝ (f (x,t)) (g x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hi.integral_prod_right
  have he : (fun t => h t * inner ℝ (productL2Slice mu f t) xi) =ᵐ[eta]
      (fun t => h t * (∫ x, inner ℝ (f (x,t)) (g x) ∂mu)) := by
    filter_upwards [productL2Slice_inner_ae mu eta hf xi] with t ht
    rw [ht]
    apply congrArg (fun r : ℝ => h t * r)
    apply integral_congr_ae
    filter_upwards [hxi] with x hx
    rw [hx]
  refine ⟨hi,ht.congr he.symm,?_⟩
  rw [integral_prod_symm _ hi]
  simp only [real_inner_smul_right,integral_const_mul]
  exact (integral_congr_ae he).symm
end Pairing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The SAME original genuine target readout as an actual spatial L2
class at almost every time; the existing slice construction fills only
its null exceptional times by zero. -/
def actualAuxiliaryTargetEndTime (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (y : actualAuxiliaryTarget S) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualAuxiliaryTargetEndReadout S z0 side anchor y)

/-- L2 in the original positive-time carrier follows from the actual
product readout. No derivative or operator-value witness is required. -/
theorem actualAuxiliaryTargetEndTime_memLp (hS : S.GeometryConditions)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (y : actualAuxiliaryTarget S) :
    MemLp (actualAuxiliaryTargetEndTime S z0 side anchor y) 2 nativeEndTailTimeMeasure := by
  let Kn := ASDGeometry.endKnot (K := K) side
  letI := patchedConeMeasure_isFinite Kn (Nat.cast_pos.mpr hS.metric.1)
  letI := nativeConeHilbert_separable Kn (Nat.cast_pos.mpr hS.metric.1)
  exact productL2Slice_memLp_two _
    (actualAuxiliaryTargetEndReadout_memLp S hS hS.metric.1 z0 side anchor y)

variable (hS : S.GeometryConditions) {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- The physical product annihilation is the exact transpose time test
on the original compact native core. In particular, the shifted vector
is W-(sigma*delta)•V for the SAME boundary Hessian; neither a replacement
operator nor an assumed rough graph representative is introduced. -/
theorem actualNativeCompactEnd_annihilator_time_integral
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ)) :
    let U := actualAuxiliaryTargetEndTime S z0 side anchor y
    let V := nativeCompactCoreValueMap (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 v
    let W := nativeCompactCoreHessianMap (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2 v
    let sigma : ℝ := if side then 1 else -1
    Integrable (fun t => deriv theta t.val * inner ℝ (U t) V) nativeEndTailTimeMeasure ∧
    Integrable (fun t => theta t.val * inner ℝ (U t) (W-(sigma*delta side) • V))
      nativeEndTailTimeMeasure ∧
      (∫ t, deriv theta t.val * inner ℝ (U t) V ∂nativeEndTailTimeMeasure) +
        sigma * (∫ t, theta t.val * inner ℝ (U t) (W-(sigma*delta side) • V)
          ∂nativeEndTailTimeMeasure) = 0 := by
  dsimp only
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  letI := patchedConeMeasure_isFinite Kn (Nat.cast_pos.mpr hS.metric.1)
  let f := actualAuxiliaryTargetEndReadout S z0 side anchor y
  let U := productL2Slice mu f
  let V := nativeCompactCoreValueMap Kn (Nat.cast_pos.mpr hS.metric.1) z0 v
  let W := nativeCompactCoreHessianMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v
  let gV := nativeCompactCoreCoordinateMap Kn z0 v
  let gW := nativeCompactCoreHessianCoordinateMap Kn (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v
  let sigma : ℝ := if side then 1 else -1
  let c : ℝ := sigma * delta side
  change Integrable (fun t => deriv theta t.val * inner ℝ (U t) V) eta ∧
    Integrable (fun t => theta t.val * inner ℝ (U t) (W-c • V)) eta ∧
      (∫ t, deriv theta t.val * inner ℝ (U t) V ∂eta) +
        sigma * (∫ t, theta t.val * inner ℝ (U t) (W-c • V) ∂eta) = 0
  have hf : MemLp f 2 (mu.prod eta) :=
    actualAuxiliaryTargetEndReadout_memLp S hS hS.metric.1 z0 side anchor y
  have hV : (V : Complement Kn → RealForm) =ᵐ[mu] gV :=
    actualCore_value_ae Kn (Nat.cast_pos.mpr hS.metric.1) z0 v
  have hW : (W : Complement Kn → RealForm) =ᵐ[mu] gW :=
    (nativeCompactCoreHessianCoordinateMap_memLp Kn (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v).coeFn_toLp
  have htm : MemLp (fun t : Completion.PositiveTime => theta t.val) 2 eta :=
    originalTime_tail_memLp htheta.continuous hc
  have hdm : MemLp (fun t : Completion.PositiveTime => deriv theta t.val) 2 eta :=
    originalTime_tail_memLp (htheta.continuous_deriv (by simp)) hc.deriv
  obtain ⟨hiD,htD,heD⟩ := separated_pairing_slice_integral mu eta hf V gV hV
    (fun t : Completion.PositiveTime => deriv theta t.val) hdm
  obtain ⟨hiW,htW,heW⟩ := separated_pairing_slice_integral mu eta hf W gW hW
    (fun t : Completion.PositiveTime => theta t.val) htm
  obtain ⟨hiV,htV,heV⟩ := separated_pairing_slice_integral mu eta hf V gV hV
    (fun t : Completion.PositiveTime => theta t.val) htm
  let A : NativeEndProduct K side → ℝ := fun p =>
    inner ℝ (f p) (deriv theta p.2.val • gV p.1)
  let B : NativeEndProduct K side → ℝ := fun p =>
    inner ℝ (f p) (theta p.2.val • gW p.1)
  let C : NativeEndProduct K side → ℝ := fun p =>
    inner ℝ (f p) (theta p.2.val • gV p.1)
  have he : (fun p => inner ℝ
      (actualSeparatedNativeReferenceOutput S hS z0 side v theta delta p) (f p)) =
      fun p => A p + sigma * (B p-c*C p) := by
    funext p
    change inner ℝ (deriv theta p.2.val • gV p.1 +
      sigma • (theta p.2.val • gW p.1-c • (theta p.2.val • gV p.1))) (f p) = _
    rw [real_inner_comm]
    simp only [A,B,C,inner_add_right,inner_sub_right,real_inner_smul_right]
  have hz := (actualNativeCompactEnd_annihilator_product_integral S hS hphi
    D0 hD0 y hy z0 side anchor v theta htheta hc hs).2
  change (∫ p, inner ℝ
    (actualSeparatedNativeReferenceOutput S hS z0 side v theta delta p) (f p)
      ∂mu.prod eta) = 0 at hz
  have hiRest : Integrable (fun p => sigma * (B p-c*C p)) (mu.prod eta) :=
    (hiW.sub (hiV.const_mul c)).const_mul sigma
  rw [he,integral_add (f := A) (g := fun p => sigma * (B p-c*C p)) hiD hiRest,
    integral_const_mul,integral_sub (f := B) (g := fun p => c*C p) hiW (hiV.const_mul c),integral_const_mul,
    heD,heW,heV] at hz
  have hshift : (fun t => theta t.val * inner ℝ (U t) (W-c • V)) =
      fun t => theta t.val * inner ℝ (U t) W -
        c * (theta t.val * inner ℝ (U t) V) := by
    funext t
    simp only [inner_sub_right,real_inner_smul_right]
    ring
  have hshiftI : Integrable (fun t => theta t.val * inner ℝ (U t) (W-c • V)) eta := by
    rw [hshift]
    exact htW.sub (htV.const_mul c)
  refine ⟨htD,hshiftI,?_⟩
  rw [hshift,integral_sub htW (htV.const_mul c),integral_const_mul]
  exact hz

#print axioms actualAuxiliaryTargetEndTime_memLp
#print axioms actualNativeCompactEnd_annihilator_time_integral
end KnotHolonomy.ContractRevision20261030.ActualEndAnnihilatorHilbertTime
end

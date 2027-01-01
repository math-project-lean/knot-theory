import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoherentMetric001
import KnotHolonomy.ContractRevision20261110.SourceOpenMetricGlue001

/-!
An actual smooth positive metric on the SAME complete incoming open ball.
The radial cutoff is the approved squared-norm cutoff, identically zero
on r <= 5/8 and identically one on r >= 3/4. Its outer term is the proved
coherent full-axis collar tensor. The inner term is the literal Euclidean
metric pulled back by the actual ball inclusion. Smoothness is local on
the two overlapping open sets; the collar totalization is never asserted
smooth outside its proved source. Deck averaging is a subsequent step.

NEW_UNBUILT: same-source kernel build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialMetric001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceOpenRestrictionCalculus
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingRootCollar001 SourceActualIncomingMetricWindows001
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricPhysical001
open SourceActualIncomingMetricRootTransport001 SourceActualIncomingCoherentMetric001
open SourceOpenMetricGlue001

def incomingAmbientInnerBilinear : E4 →L[ℝ] E4 →L[ℝ] ℝ where
  toFun := innerSL ℝ
  map_add' := fun u v => (innerSL ℝ).map_add u v
  map_smul' := by
    intro c u
    ext v
    exact real_inner_smul_left u v c
  cont := (innerSL ℝ).continuous

theorem incomingAmbientInnerBilinear_symmetric (u v : E4) :
    incomingAmbientInnerBilinear u v = incomingAmbientInnerBilinear v u :=
  real_inner_comm v u

theorem incomingAmbientInnerBilinear_positive (u : E4) (hu : u ≠ 0) :
    0 < incomingAmbientInnerBilinear u u := real_inner_self_pos.mpr hu

theorem incomingAmbientInnerBilinear_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) E4 => incomingAmbientInnerBilinear z.2 z.2) := by
  have h : ContMDiff (𝓡 4).tangent 𝓘(ℝ, E4) ∞
      (fun z : TangentBundle (𝓡 4) E4 => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)
  exact (contDiff_inner (𝕜 := ℝ) (E := E4)).comp_contMDiff (h.prodMk_space h)

def incomingBallEuclideanTensor (y : incomingCapBall) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  smoothTensorPullback (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4)
    (fun _ => incomingAmbientInnerBilinear) y

theorem incomingBallEuclideanTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingBallEuclideanTensor y u v = incomingBallEuclideanTensor y v u :=
  smoothTensorPullback_symmetric (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall → E4)
    (fun _ => incomingAmbientInnerBilinear) (fun _ => incomingAmbientInnerBilinear_symmetric) y u v

theorem incomingBallEuclideanTensor_positive (y : incomingCapBall)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingBallEuclideanTensor y u u := by
  unfold incomingBallEuclideanTensor
  rw [smoothTensorPullback_apply]
  apply incomingAmbientInnerBilinear_positive
  intro hz
  exact hu ((open_inclusion_derivative_bijective (𝓡 4) incomingCapBall y).1
    (hz.trans (map_zero _).symm))

theorem incomingBallEuclideanTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingBallEuclideanTensor z.proj z.2 z.2) :=
  smoothTensorPullback_quadratic_smooth (𝓡 4) (𝓡 4)
    (Subtype.val : incomingCapBall → E4) contMDiff_subtype_val
    (fun _ => incomingAmbientInnerBilinear) incomingAmbientInnerBilinear_quadratic_smooth

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

def incomingRadialTensor (y : incomingCapBall) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  incomingMetricCutoff y • incomingCoherentCollarTensor x d S hnu y +
    (1 - incomingMetricCutoff y) • incomingBallEuclideanTensor y

theorem incomingRadialTensor_inner (y : incomingCapBall) (hy : ‖y.val‖ ≤ (5 / 8 : ℝ)) :
    incomingRadialTensor x d S hnu y = incomingBallEuclideanTensor y := by
  ext u v
  simp only [incomingRadialTensor, incomingMetricCutoff_zero y hy,
    add_apply, smul_apply, smul_eq_mul, zero_mul, sub_zero, one_mul, zero_add]

theorem incomingRadialTensor_outer (y : incomingCapBall) (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) :
    incomingRadialTensor x d S hnu y = incomingCoherentCollarTensor x d S hnu y := by
  ext u v
  simp only [incomingRadialTensor, incomingMetricCutoff_one y hy,
    add_apply, smul_apply, smul_eq_mul, one_mul, sub_self, zero_mul, add_zero]

theorem incomingRadialTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingRadialTensor x d S hnu y u v = incomingRadialTensor x d S hnu y v u := by
  simp only [incomingRadialTensor, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    incomingCoherentCollarTensor_symmetric x d S hnu y u v,
    incomingBallEuclideanTensor_symmetric y u v]

theorem incomingRadialTensor_positive (y : incomingCapBall)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingRadialTensor x d S hnu y u u := by
  have hE := incomingBallEuclideanTensor_positive y u hu
  by_cases hc : y ∈ incomingAttachmentCapImage x d
  · have hG := incomingCoherentCollarTensor_positive x d S hnu y hc u hu
    have hχ := incomingMetricCutoff_nonneg y
    have hχ' := incomingMetricCutoff_le_one y
    change 0 < incomingMetricCutoff y * incomingCoherentCollarTensor x d S hnu y u u +
      (1 - incomingMetricCutoff y) * incomingBallEuclideanTensor y u u
    by_cases hz : incomingMetricCutoff y = 0
    · simpa only [hz, zero_mul, sub_zero, one_mul, zero_add] using hE
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hχ (Ne.symm hz)) hG)
        (mul_nonneg (sub_nonneg.mpr hχ') hE.le)
  · have hr : ‖y.val‖ ≤ (1 / 2 : ℝ) := by
      exact le_of_not_gt (fun h => hc ((incomingAttachmentCapImage_norm_iff x d y).mpr h))
    rw [incomingRadialTensor_inner x d S hnu y (by linarith)]
    exact hE

include hS in
theorem incomingRadialTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingRadialTensor x d S hnu z.proj z.2 z.2) := by
  have hproj : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall => z.proj) := contMDiff_proj _
  have hχ : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall => incomingMetricCutoff z.proj) :=
    incomingMetricCutoff_smooth.comp hproj
  intro z
  by_cases hi : z.proj ∈ incomingMetricInnerBall
  · have hN : {w : TangentBundle (𝓡 4) incomingCapBall |
        w.proj ∈ incomingMetricInnerBall} ∈ 𝓝 z :=
      (incomingMetricInnerBall.isOpen.preimage hproj.continuous).mem_nhds hi
    apply (incomingBallEuclideanTensor_quadratic_smooth z).congr_of_eventuallyEq
    filter_upwards [hN] with w hw
    exact congrArg (fun L => L w.2 w.2)
      (incomingRadialTensor_inner x d S hnu w.proj (le_of_lt hw))
  · have hc : z.proj ∈ incomingAttachmentCapImage x d := by
      apply (incomingAttachmentCapImage_norm_iff x d z.proj).mpr
      change ¬ ‖z.proj.val‖ < (5 / 8 : ℝ) at hi
      linarith [le_of_not_gt hi]
    have hN : {w : TangentBundle (𝓡 4) incomingCapBall |
        w.proj ∈ incomingAttachmentCapImage x d} ∈ 𝓝 z :=
      ((incomingAttachmentCapImage x d).isOpen.preimage hproj.continuous).mem_nhds hc
    have hG := (incomingCoherentCollarTensor_quadratic_smoothOn x d S hS hnu z hc).contMDiffAt hN
    have hE := incomingBallEuclideanTensor_quadratic_smooth z
    have h := ((hχ z).mul hG).add (((contMDiffAt_const (c := (1 : ℝ))).sub (hχ z)).mul hE)
    apply h.congr_of_eventuallyEq
    filter_upwards [] with w
    simp only [incomingRadialTensor, add_apply, smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply]

def incomingUnaveragedMetric : SmoothMetric (n := 4) incomingCapBall :=
  openSmoothMetric (fun _ : Unit => (⊤ : TopologicalSpace.Opens incomingCapBall))
    (fun _ => ⟨(), mem_univ _⟩) (fun _ => incomingRadialTensor x d S hnu)
    (fun _ _ _ _ _ => rfl)
    (fun _ y _ u v => incomingRadialTensor_symmetric x d S hnu y u v)
    (fun _ y _ u hu => incomingRadialTensor_positive x d S hnu y u hu)
    (fun _ => (incomingRadialTensor_quadratic_smooth x d S hS hnu).contMDiffOn)

theorem incomingUnaveragedMetric_tensor :
    (incomingUnaveragedMetric x d S hS hnu).tensor = incomingRadialTensor x d S hnu := rfl

include hS in
theorem incomingRadialTensor_physical (y : incomingCapBall)
    (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) (ho : y ∉ incomingCapDivisor) :
    incomingRadialTensor x d S hnu y = incomingMetricPhysicalTensor x d S y := by
  rw [incomingRadialTensor_outer x d S hnu y hy]
  apply incomingCoherentCollarTensor_physical x d S hS hnu y
  apply (incomingOriginalMeasureCollarOpen_iff x d y).mpr
  exact ⟨by linarith, ho⟩

include hS in
theorem incomingRadialTensor_root (s : Circle) (y : incomingCapBall)
    (hy : (3 / 4 : ℝ) ≤ ‖y.val‖)
    (hs : y ∈ incomingRootMetricFullOpen x d nu hnu s) :
    incomingRadialTensor x d S hnu y = incomingMetricRootTensor x d nu hnu s y := by
  rw [incomingRadialTensor_outer x d S hnu y hy]
  exact incomingCoherentCollarTensor_root x d S hS hnu s y hs

#print axioms incomingBallEuclideanTensor_quadratic_smooth
#print axioms incomingRadialTensor_positive
#print axioms incomingRadialTensor_quadratic_smooth
#print axioms incomingUnaveragedMetric
#print axioms incomingRadialTensor_physical
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRadialMetric001

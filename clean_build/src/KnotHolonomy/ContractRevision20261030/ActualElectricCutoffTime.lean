import KnotHolonomy.ContractRevision20261029.ActualElectricHilbertTimeL2
import KnotHolonomy.ContractRevision20261030.ActualElectricNativeMinimal

/-! Compact real-time localization of the SAME actual W,V,Q-perp.
The existing positiveTimeExtension is retained.  Multiplication by a
genuine compact smooth chi supported in t>1 gives its exact tail zero
extension, without any boundary condition on the original weak field.
The existing original eta weak equation supplies the real-time forced
equation by the single test chi*h.  No new regularity or gap input occurs.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorRealTime PositiveTimeWeakIntegration NativeL2SpatialTimeTests
open ActualWeakEndBandTime L2WeakPairingLimit

/-- Only the already defined positive-time extension, with the actual
chosen scalar cutoff.  It agrees with chi*f at every positive time. -/
def originalTimeCutoff {V : Type*} [Zero V] [SMul ℝ V]
    (chi : ℝ → ℝ) (f : Completion.PositiveTime → V) (t : ℝ) : V :=
  chi t • positiveTimeExtension f t

theorem originalTimeCutoff_atPositive {V : Type*} [Zero V] [SMul ℝ V]
    (chi : ℝ → ℝ) (f : Completion.PositiveTime → V) (t : Completion.PositiveTime) :
    originalTimeCutoff chi f t.val = chi t.val • f t := by
  rw [originalTimeCutoff,positiveTimeExtension_atPositive]

theorem originalTimeCutoff_zero {V : Type*} [Zero V] [SMulWithZero ℝ V]
    (chi : ℝ → ℝ) (f : Completion.PositiveTime → V)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ)) (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) :
    originalTimeCutoff chi f t = 0 := by
  rw [originalTimeCutoff,image_eq_zero_of_notMem_tsupport (fun h => ht (hTail h)),zero_smul]

theorem originalTimeCutoff_hasCompactSupport {V : Type*} [Zero V] [SMulWithZero ℝ V]
    (chi : ℝ → ℝ) (f : Completion.PositiveTime → V) (hc : HasCompactSupport chi) :
    HasCompactSupport (originalTimeCutoff chi f) := hc.smul_right

/-- Exact L2 transport from the original tail measure.  This public
form permits the later real-time grouping to reuse the same conversion. -/
theorem positiveTimeTail_memLp_norm
    {V : Type*} [NormedAddCommGroup V] (F : ℝ → V)
    (hzero : ∀ t, t ∉ Ioi (1 : ℝ) → F t = 0)
    (hf : MemLp (fun t : Completion.PositiveTime => F t.val) 2 nativeEndTailTimeMeasure) :
    MemLp F 2 volume ∧
      eLpNorm F 2 volume = eLpNorm (fun t : Completion.PositiveTime => F t.val) 2 nativeEndTailTimeMeasure := by
  have hres : MemLp F 2 ((volume : Measure ℝ).restrict (Ioi 1)) := by
    rw [←nativeEndTailTimeMeasure_map]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).memLp_map_measure_iff.mpr hf
  have he : (Ioi (1 : ℝ)).indicator F = F := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht,hzero t ht]
  have hfull := (memLp_indicator_iff_restrict (f := F) measurableSet_Ioi).mpr hres
  rw [he] at hfull
  refine ⟨hfull,?_⟩
  have hmp : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  calc
    _ = eLpNorm F 2 ((volume : Measure ℝ).restrict (Ioi 1)) := by
      rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi,he]
    _ = _ := (eLpNorm_comp_measurePreserving hres.aestronglyMeasurable hmp).symm

private theorem positiveTimeTail_memLp_top
    (chi : ℝ → ℝ) (hc : Continuous chi) (hs : HasCompactSupport chi) :
    MemLp (fun t : Completion.PositiveTime => chi t.val) ∞ nativeEndTailTimeMeasure := by
  have hmp : MeasurePreserving (Subtype.val : Completion.PositiveTime → ℝ)
      nativeEndTailTimeMeasure ((volume : Measure ℝ).restrict (Ioi 1)) :=
    ⟨measurable_subtype_coe,nativeEndTailTimeMeasure_map⟩
  exact ((hc.memLp_of_hasCompactSupport hs (μ := volume) (p := ∞)).mono_measure
    Measure.restrict_le_self).comp_measurePreserving hmp

theorem originalTimeCutoff_memLp_norm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (chi : ℝ → ℝ) (hc : Continuous chi) (hs : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (f : Completion.PositiveTime → V) (hf : MemLp f 2 nativeEndTailTimeMeasure) :
    MemLp (originalTimeCutoff chi f) 2 volume ∧
      eLpNorm (originalTimeCutoff chi f) 2 volume =
        eLpNorm (fun t => chi t.val • f t) 2 nativeEndTailTimeMeasure := by
  have hm : MemLp (fun t : Completion.PositiveTime => chi t.val • f t)
      2 nativeEndTailTimeMeasure := (positiveTimeTail_memLp_top chi hc hs).smul hf
  have h := positiveTimeTail_memLp_norm (originalTimeCutoff chi f)
    (originalTimeCutoff_zero chi f hTail) (by simpa only [originalTimeCutoff_atPositive] using hm)
  simpa only [originalTimeCutoff_atPositive] using h

private theorem positiveTimeTail_ae
    (P : ℝ → Prop) (hp : ∀ᵐ t ∂nativeEndTailTimeMeasure, P t.val)
    (hout : ∀ t, t ∉ Ioi (1 : ℝ) → P t) : ∀ᵐ t ∂(volume : Measure ℝ), P t := by
  have hr : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 1), P t := by
    rw [←nativeEndTailTimeMeasure_map]
    change (Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure)
      {t | ¬ P t} = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_apply]
    exact hp
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hr] with t ht
  by_cases hh : t ∈ Ioi (1 : ℝ)
  · exact ht hh
  · exact hout t hh

private theorem originalTime_pairing_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Completion.PositiveTime → V) (hf : MemLp f 2 nativeEndTailTimeMeasure)
    (xi : V) (a : ℝ → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun t => a t.val * inner ℝ (f t) xi) nativeEndTailTimeMeasure := by
  have htest : MemLp (fun t : Completion.PositiveTime => a t.val • xi)
      2 nativeEndTailTimeMeasure :=
    (originalTime_tail_memLp ha hc).smul (memLp_top_const xi)
  simpa only [real_inner_smul_right] using
    memLp_two_inner_integrable nativeEndTailTimeMeasure hf htest

private theorem realTime_pairing_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ℝ → V) (hf : MemLp f 2 volume)
    (xi : V) (a : ℝ → ℝ) (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun t => a t * inner ℝ (f t) xi) := by
  have htest : MemLp (fun t : ℝ => a t • xi) 2 volume :=
    (ha.memLp_of_hasCompactSupport hc (μ := volume) (p := 2)).smul (memLp_top_const xi)
  simpa only [real_inner_smul_right] using memLp_two_inner_integrable volume hf htest

private theorem originalTimeCutoff_weak_derivative
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f d : Completion.PositiveTime → V)
    (hf : MemLp f 2 nativeEndTailTimeMeasure) (hd : MemLp d 2 nativeEndTailTimeMeasure)
    (hweak : ∀ (xi : V) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioi (1 : ℝ) →
      -(∫ t, deriv g t.val * inner ℝ (f t) xi ∂nativeEndTailTimeMeasure) =
        ∫ t, g t.val * inner ℝ (d t) xi ∂nativeEndTailTimeMeasure)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (xi : V) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    -(∫ t : ℝ, deriv h t * inner ℝ (originalTimeCutoff chi f t) xi) =
      ∫ t : ℝ, h t * inner ℝ
        (originalTimeCutoff chi d t + originalTimeCutoff (deriv chi) f t) xi := by
  have hdchi : ContDiff ℝ ∞ (deriv chi) := hchi.deriv'
  have hdTail : tsupport (deriv chi) ⊆ Ioi (1 : ℝ) := tsupport_deriv_subset.trans hTail
  let A := fun t : Completion.PositiveTime =>
    (chi t.val * deriv h t.val) * inner ℝ (f t) xi
  let B := fun t : Completion.PositiveTime =>
    (deriv chi t.val * h t.val) * inner ℝ (f t) xi
  let C := fun t : Completion.PositiveTime =>
    (chi t.val * h t.val) * inner ℝ (d t) xi
  have hA : Integrable A nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable f hf xi _
      (hchi.continuous.mul (hh.continuous_deriv (by simp))) hc.mul_right
  have hB : Integrable B nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable f hf xi _ (hdchi.continuous.mul hh.continuous) hc.deriv.mul_right
  have hC : Integrable C nativeEndTailTimeMeasure :=
    originalTime_pairing_integrable d hd xi _ (hchi.continuous.mul hh.continuous) hc.mul_right
  have hprod (t : ℝ) : deriv (fun s => chi s * h s) t =
      deriv chi t * h t + chi t * deriv h t :=
    deriv_mul (hchi.differentiable (by simp) t) (hh.differentiable (by simp) t)
  have hw := hweak xi (fun t => chi t * h t) (hchi.mul hh) hc.mul_right
    (tsupport_mul_subset_left.trans hTail)
  have he : (fun t : Completion.PositiveTime =>
      deriv (fun s => chi s * h s) t.val * inner ℝ (f t) xi) = fun t => B t + A t := by
    funext t
    rw [hprod]
    dsimp [A,B]
    ring
  rw [he,integral_add hB hA] at hw
  change -((∫ t, B t ∂nativeEndTailTimeMeasure) + ∫ t, A t ∂nativeEndTailTimeMeasure) =
    ∫ t, C t ∂nativeEndTailTimeMeasure at hw
  have hleft : (∫ t : ℝ, deriv h t * inner ℝ (originalTimeCutoff chi f t) xi) =
      ∫ t, A t ∂nativeEndTailTimeMeasure := by
    rw [←positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi f hTail t ht,inner_zero_left,mul_zero])]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,real_inner_smul_left]
    dsimp [A]
    ring
  have hright : (∫ t : ℝ, h t * inner ℝ
        (originalTimeCutoff chi d t + originalTimeCutoff (deriv chi) f t) xi) =
      (∫ t, C t ∂nativeEndTailTimeMeasure) + ∫ t, B t ∂nativeEndTailTimeMeasure := by
    rw [←positiveTimeTail_integral _ (fun t ht => by
      rw [originalTimeCutoff_zero chi d hTail t ht,
        originalTimeCutoff_zero (deriv chi) f hdTail t ht,zero_add,inner_zero_left,mul_zero])]
    rw [←integral_add hC hB]
    apply integral_congr_ae
    filter_upwards with t
    rw [originalTimeCutoff_atPositive,originalTimeCutoff_atPositive,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    dsimp [B,C]
    ring
  rw [hleft,hright]
  linarith

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualElectricOrthogonalEvolution ActualElectricHilbertTimeL2
open KnotHolonomy.ContractRevision20261030.ActualElectricNativeMinimal

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualElectricCutoffValue
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) : ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  originalTimeCutoff chi (actualNativeElectricOrthogonalComponent S hS u z0 side)

def actualElectricCutoffOutput
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) : ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  originalTimeCutoff chi (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side)

def actualElectricCutoffForcing
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) : ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  originalTimeCutoff chi (actualNativeElectricOrthogonalForcing S hS u z0 side) +
    originalTimeCutoff (deriv chi) (actualNativeElectricOrthogonalComponent S hS u z0 side)

theorem actualElectricCutoff_fields_memLp_compact
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ)) :
    MemLp (actualElectricCutoffValue S hS u z0 side chi) 2 volume ∧
    MemLp (actualElectricCutoffOutput S hS hAbelian u z0 side chi) 2 volume ∧
    MemLp (actualElectricCutoffForcing S hS u z0 side chi) 2 volume ∧
    HasCompactSupport (actualElectricCutoffValue S hS u z0 side chi) ∧
    HasCompactSupport (actualElectricCutoffOutput S hS hAbelian u z0 side chi) ∧
    HasCompactSupport (actualElectricCutoffForcing S hS u z0 side chi) := by
  have hWVQ := actualNativeElectricHilbert_fields_memLp_two S hS hAbelian u z0 side
  have hWQ := actualNativeElectricOrthogonal_fields_memLp_two S hS hAbelian u z0 side
  have hW := (originalTimeCutoff_memLp_norm chi hchi.continuous hc hTail _ hWQ.1).1
  have hV := (originalTimeCutoff_memLp_norm chi hchi.continuous hc hTail _ hWVQ.2.1).1
  have hQ := (originalTimeCutoff_memLp_norm chi hchi.continuous hc hTail _ hWQ.2).1
  have hdW := (originalTimeCutoff_memLp_norm (deriv chi) (hchi.continuous_deriv (by simp)) hc.deriv
    (tsupport_deriv_subset.trans hTail) _ hWQ.1).1
  exact ⟨hW,hV,hQ.add hdW,originalTimeCutoff_hasCompactSupport _ _ hc,
    originalTimeCutoff_hasCompactSupport _ _ hc,
    (originalTimeCutoff_hasCompactSupport _ _ hc).add
      (originalTimeCutoff_hasCompactSupport _ _ hc.deriv)⟩

theorem actualElectricCutoff_pair_minimal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (actualElectricCutoffValue S hS u z0 side chi t,
        actualElectricCutoffOutput S hS hAbelian u z0 side chi t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  apply positiveTimeTail_ae
  · filter_upwards [actualNativeElectricOrthogonalComponent_minimal_ae S hS hAbelian u z0 side] with t ht
    change (originalTimeCutoff chi _ t.val,originalTimeCutoff chi _ t.val) ∈ _
    rw [originalTimeCutoff_atPositive,originalTimeCutoff_atPositive]
    exact Submodule.smul_mem _ (chi t.val) ht
  · intro t ht
    change (originalTimeCutoff chi _ t,originalTimeCutoff chi _ t) ∈ _
    rw [originalTimeCutoff_zero chi _ hTail t ht,originalTimeCutoff_zero chi _ hTail t ht]
    exact Submodule.zero_mem _

theorem actualElectricCutoff_kernel_pairing_zero
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ)) (t : ℝ)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    inner ℝ (actualElectricCutoffValue S hS u z0 side chi t) xi = 0 := by
  by_cases ht : 1 < t
  · let tp : Completion.PositiveTime := ⟨t,lt_trans zero_lt_one ht⟩
    change inner ℝ (originalTimeCutoff chi _ tp.val) xi = 0
    rw [originalTimeCutoff_atPositive,real_inner_smul_left,
      actualNativeElectricOrthogonalComponent_kernel_pairing_zero S hS u z0 side tp xi hxi,mul_zero]
  · change inner ℝ (originalTimeCutoff chi _ t) xi = 0
    rw [originalTimeCutoff_zero chi _ hTail t ht,inner_zero_left]

/-- The exact real-time weak forced equation consumed by convolution.
The source is chi*Q-perp+chi'*W, with the SAME original sign and output. -/
theorem actualElectricCutoff_weak_forced
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (chi : ℝ → ℝ)
    (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hTail : tsupport chi ⊆ Ioi (1 : ℝ))
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    -(∫ t : ℝ, deriv h t * inner ℝ (actualElectricCutoffValue S hS u z0 side chi t) xi) +
      (if side then (1 : ℝ) else -1) *
        (∫ t : ℝ, h t * inner ℝ (actualElectricCutoffOutput S hS hAbelian u z0 side chi t) xi) =
      ∫ t : ℝ, h t * inner ℝ (actualElectricCutoffForcing S hS u z0 side chi t) xi := by
  let W := actualNativeElectricOrthogonalComponent S hS u z0 side
  let D := actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side
  let sigma : ℝ := if side then 1 else -1
  have hW := (actualNativeElectricOrthogonal_fields_memLp_two S hS hAbelian u z0 side).1
  have hD := actualNativeElectricOrthogonalTimeDerivative_memLp_two S hS hAbelian u z0 side
  have hw := originalTimeCutoff_weak_derivative W D hW hD
    (fun xi g hg hgc hgt =>
      (actualNativeElectricOrthogonalTimeDerivative_weak S hS hAbelian u z0 side xi g hg hgc hgt).2.2)
    chi hchi hc hTail xi h hh hhc
  have hdTail : tsupport (deriv chi) ⊆ Ioi (1 : ℝ) := tsupport_deriv_subset.trans hTail
  have he : (fun t => originalTimeCutoff chi D t + originalTimeCutoff (deriv chi) W t) =
      fun t => actualElectricCutoffForcing S hS u z0 side chi t -
        sigma • actualElectricCutoffOutput S hS hAbelian u z0 side chi t := by
    funext t
    by_cases ht : 1 < t
    · let tp : Completion.PositiveTime := ⟨t,lt_trans zero_lt_one ht⟩
      change originalTimeCutoff chi D tp.val + originalTimeCutoff (deriv chi) W tp.val =
        originalTimeCutoff chi _ tp.val + originalTimeCutoff (deriv chi) W tp.val -
          sigma • originalTimeCutoff chi _ tp.val
      simp only [originalTimeCutoff_atPositive]
      dsimp only [D,actualNativeElectricOrthogonalTimeDerivative,sigma]
      rw [smul_sub,smul_smul,smul_smul,mul_comm (chi tp.val)]
      abel
    · change originalTimeCutoff chi D t + originalTimeCutoff (deriv chi) W t =
        originalTimeCutoff chi _ t + originalTimeCutoff (deriv chi) W t -
          sigma • originalTimeCutoff chi _ t
      have hn : t ∉ tsupport chi := fun h => ht (hTail h)
      have hc0 : chi t = 0 := image_eq_zero_of_notMem_tsupport hn
      have hd0 : deriv chi t = 0 := deriv_of_notMem_tsupport hn
      simp only [originalTimeCutoff,hc0,hd0,zero_smul,zero_add,smul_zero,sub_zero]
  have hfields := actualElectricCutoff_fields_memLp_compact S hS hAbelian u z0 side chi hchi hc hTail
  have hV := realTime_pairing_integrable _ hfields.2.1 xi h hh.continuous hhc
  have hF := realTime_pairing_integrable _ hfields.2.2.1 xi h hh.continuous hhc
  have hr : (fun t => h t * inner ℝ
      (originalTimeCutoff chi D t + originalTimeCutoff (deriv chi) W t) xi) =
      fun t => h t * inner ℝ (actualElectricCutoffForcing S hS u z0 side chi t) xi -
        sigma * (h t * inner ℝ (actualElectricCutoffOutput S hS hAbelian u z0 side chi t) xi) := by
    funext t
    rw [congrFun he t,inner_sub_left,real_inner_smul_left]
    ring
  rw [hr,integral_sub hF (hV.const_mul sigma),integral_const_mul] at hw
  change -(∫ t : ℝ, deriv h t * inner ℝ (originalTimeCutoff chi W t) xi) +
    sigma * (∫ t : ℝ, h t * inner ℝ (actualElectricCutoffOutput S hS hAbelian u z0 side chi t) xi) = _
  linarith

#print axioms positiveTimeTail_memLp_norm
#print axioms originalTimeCutoff_memLp_norm
#print axioms actualElectricCutoff_fields_memLp_compact
#print axioms actualElectricCutoff_pair_minimal_ae
#print axioms actualElectricCutoff_kernel_pairing_zero
#print axioms actualElectricCutoff_weak_forced
end KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
end

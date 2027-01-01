import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I10Native
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPositiveCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePositiveWeights
open NativeSobolevInclusions
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion NativeTargetJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
  (cutoff density : ι → A.Model → ℝ) (μ : ι → Measure A.Model)
  [∀a,IsFiniteMeasureOnCompacts (μ a)]
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hc : ∀a,Continuous (cutoff a)) (hcompact : ∀a,HasCompactSupport (cutoff a))
  (hsub : ∀a,tsupport (cutoff a) ⊆ A.domain (chart a))
  (hd : ∀a,ContinuousOn (density a) (A.domain (chart a)))
  (hcut : ∀a x,0 ≤ cutoff a x) (hden : ∀a,∀x ∈ A.domain (chart a),0 ≤ density a x)
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V) (m : ℕ) (w : BaseWeight A)

def sdWeight (t : ActualNativeCores.SelfDual A V B Ra H) : ActualNativeCores.SelfDual A V B Ra H := by
  refine ⟨coreEquiv Ra.toNativeLinearTransport w t.val,?_⟩
  intro i x hx
  change H.star i x (w.val (A.projection i x) • t.val.val i x) = w.val (A.projection i x) • t.val.val i x
  rw [map_smul,t.property i x hx]

def sdEquiv : ActualNativeCores.SelfDual A V B Ra H ≃ₗ[ℝ] ActualNativeCores.SelfDual A V B Ra H where
  toFun := sdWeight Ra H w
  invFun := sdWeight Ra H (reciprocal w)
  left_inv t := Subtype.ext ((coreEquiv Ra.toNativeLinearTransport w).left_inv t.val)
  right_inv t := Subtype.ext ((coreEquiv Ra.toNativeLinearTransport w).right_inv t.val)
  map_add' t v := Subtype.ext ((coreEquiv Ra.toNativeLinearTransport w).map_add t.val v.val)
  map_smul' c t := Subtype.ext ((coreEquiv Ra.toNativeLinearTransport w).map_smul c t.val)

def targetEquiv : ActualNativeCores.Target A V B Ra H R0 ≃ₗ[ℝ] ActualNativeCores.Target A V B Ra H R0 :=
  (coreEquiv R0.toNativeLinearTransport w).prodCongr (sdEquiv Ra H w)
local notation "Hsrc" => genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "down" => genuineTargetOrderMap C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m (Nat.zero_le m)
local notation "ins" => genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden
local notation "testE" => ActualNativeCores.Target A V B Ra H R0
local notation "Wcore" => targetEquiv R0 Ra H w

def targetWeightedAction (u : Hsrc) : testE →ₗ[ℝ] ℝ where
  toFun t := inner ℝ (down u) (ins (Wcore t))
  map_add' t v := by simp only [map_add,inner_add_right]
  map_smul' c t := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul]
    exact real_inner_smul_right _ _ _

theorem targetWeightedAction_bound (u : Hsrc) (t : testE) :
    ‖targetWeightedAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m w u t‖ ≤ ‖u‖ * ‖ins (Wcore t)‖ := by
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (genuineTargetOrderMap_contraction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H 0 m _ u) (norm_nonneg _))

theorem targetWeightedAction_core_integral (s t : testE) :
    targetWeightedAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m w
      (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden s) t =
    (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden).inner s (Wcore t) := by
  change inner ℝ (down _) (ins _) = _
  rw [genuineTargetOrderMap_core,genuineTargetCoreInsertion_inner]

theorem targetWeightedAction_zero_iff (u : Hsrc) :
    (∀ t : testE, targetWeightedAction C g chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden R0 Ra R2 H m w u t = 0) ↔ down u = 0 := by
  constructor
  · intro h
    have hz : ∀ y, inner ℝ (down u) y = 0 := by
      intro y
      have hy := genuineTargetCoreInsertion_denseRange R0 Ra R2 H C g 0 chart cutoff density μ hA hΓ hc hcompact hsub hd hcut hden y
      have hclosed : IsClosed {z | inner ℝ (down u) z = 0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
      apply closure_minimal (t := {z | inner ℝ (down u) z = 0}) _ hclosed hy
      rintro _ ⟨t,rfl⟩
      have ht := h ((Wcore).symm t)
      change inner ℝ (down u) (ins (Wcore ((Wcore).symm t))) = 0 at ht
      rwa [LinearEquiv.apply_symm_apply] at ht
    exact inner_self_eq_zero.mp (hz _)
  · intro h t
    change inner ℝ (down u) _ = 0
    rw [h,inner_zero_left]
#print axioms targetWeightedAction_core_integral
#print axioms targetWeightedAction_bound
#print axioms targetWeightedAction_zero_iff
end NativePositiveWeights
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P043OriginalProductCores

set_option linter.unusedSectionVars false


/-! The exact original physical graph norms as integrals of the existing
full-native finite energy. P036 and its genuine target normalization are
reused without replacing the original measure or compact core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEnergyReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalTargetSpace KnotHolonomy.P036OriginalPhysicalFiniteCore
open NativeFiniteJets P036OriginalTargetDensity
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (m : ℕ) (s : OriginalCore S r R)

def energy : Completion.Ambient d→ℝ := pairingField S hS m s s

theorem energy_spec :
    Continuous (energy S hS R m s) ∧ HasCompactSupport (energy S hS R m s) ∧
    Integrable (energy S hS R m s) (originalFullMeasure S) ∧
    ∀ i z, z∈(originalNativeAtlas S).domain i →
      energy S hS R m s ((originalNativeAtlas S).projection i z)=
        nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m i z := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  have h := P036OriginalJetPairing.field_spec
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS)
    (originalNativeAtlas_lift_complete S) m (originalFullMeasure S) s s
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i z hz
  exact (h.2.2.2 i z hz).trans
    (nativeJetPairing_self_eq_energy _ _ s m i z hz)

theorem energy_nonneg (p : Completion.Ambient d) : 0≤energy S hS R m s p := by
  obtain ⟨i,z,hz,rfl⟩ := (originalNativeAtlas S).covers p
  rw [(energy_spec S hS R m s).2.2.2 i z hz]
  exact Finset.sum_nonneg (fun _ _ => orderedCoefficientEnergy_nonneg _ _)

theorem energy_integral :
    ∫ p, energy S hS R m s p ∂originalFullMeasure S=
      (orderedForm S hS m r R).inner s s := rfl

theorem source_norm_sq_integral
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) (a : OriginalCore S 1 R1) :
    ‖retainedSourceCoreMap S hS R1 a‖^2=
      ∫ p,energy S hS R1 S.order a p ∂originalFullMeasure S := by
  exact physicalJetMapLinear_norm_sq S hS R1 S.order a

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "J" => OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H

private theorem product_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (a : E) (b : F) :
    ‖WithLp.toLp 2 (a,b)‖^2=‖a‖^2+‖b‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem target_literal_energy (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖Analytic.A07.coreMap S hS R0 Ra R2 a‖^2=
      ‖KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion.cutoffJetMap
        S 0 (S.order-1) (Analytic.A07.scalarCore S hS R0 Ra a)‖^2+
      ‖KnotHolonomy.ContractRevision20261109.SourceNativeCutoffCompletion.cutoffJetMap
        S 2 (S.order-1) (Analytic.A07.twoCore S hS R0 Ra R2 a)‖^2 := by
  change ‖(Analytic.A07.coreMap S hS R0 Ra R2 a).val‖^2=_
  rw [Analytic.A07.coreMap_original_cutoff_tuple]
  exact product_norm_sq _ _

def targetEnergy (a : Analytic.A07.targetCore S hS R0 Ra) : Completion.Ambient d→ℝ :=
  fun p=>energy S hS R0 m a.1 p+(1/2:ℝ)*energy S hS R2 m (J a.2) p

theorem targetEnergy_integrable (a : Analytic.A07.targetCore S hS R0 Ra) :
    Integrable (targetEnergy S hS m R0 Ra R2 a) (originalFullMeasure S) :=
  (energy_spec S hS R0 m a.1).2.2.1.add
    ((energy_spec S hS R2 m (J a.2)).2.2.1.const_mul _)

theorem target_core_energy (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖Analytic.A07.coreMap S hS R0 Ra R2 a‖^2=
      (targetForm S hS (S.order-1) R0 Ra R2 H).inner a a := by
  let raw := KnotHolonomy.P036OriginalGlobalNormalization.toRaw S R0 Ra H
  calc
    _ = ‖physicalJetMapLinear S hS R0 (S.order-1) (raw a).1‖^2+
        ‖physicalJetMapLinear S hS R2 (S.order-1) (J (raw a).2)‖^2 :=
      target_literal_energy S hS R0 Ra R2 a
    _ = (KnotHolonomy.P036OriginalGlobalNormalization.rawForm
        S hS (S.order-1) R0 Ra R2 H).inner (raw a) (raw a) :=
      congrArg₂ (fun b c : ℝ=>b+c)
        (physicalJetMapLinear_norm_sq S hS R0 (S.order-1) (raw a).1)
        (physicalJetMapLinear_norm_sq S hS R2 (S.order-1) (J (raw a).2))
    _ = _ := KnotHolonomy.P036OriginalGlobalNormalization.original_global_energy
      S hS (S.order-1) R0 Ra R2 H a

theorem target_norm_sq_integral (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖Analytic.A07.coreMap S hS R0 Ra R2 a‖^2=
      ∫ p,targetEnergy S hS (S.order-1) R0 Ra R2 a p ∂originalFullMeasure S := by
  rw [target_core_energy S hS R0 Ra R2]
  change (∫ p,energy S hS R0 (S.order-1) a.1 p ∂originalFullMeasure S)+
    (1/2:ℝ)*(∫ p,energy S hS R2 (S.order-1) (J a.2) p ∂originalFullMeasure S)=_
  rw [←integral_const_mul,←integral_add
    (energy_spec S hS R0 (S.order-1) a.1).2.2.1
    ((energy_spec S hS R2 (S.order-1) (J a.2)).2.2.1.const_mul _)]
  rfl


/-- The same genuine original target norm at every finite order. -/
theorem target_completion_norm_sq_integral (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖completionInsertion S hS m R0 Ra R2 H a‖^2=
      ∫p,targetEnergy S hS m R0 Ra R2 a p ∂originalFullMeasure S := by
  rw [completionInsertion_norm_sq]
  change (∫p,energy S hS R0 m a.1 p ∂originalFullMeasure S)+
    (1/2:ℝ)*(∫p,energy S hS R2 m (J a.2) p ∂originalFullMeasure S)=_
  rw [←integral_const_mul,←integral_add
    (energy_spec S hS R0 m a.1).2.2.1
    ((energy_spec S hS R2 m (J a.2)).2.2.1.const_mul _)]
  rfl

theorem target_completion_norm (a : Analytic.A07.targetCore S hS R0 Ra) :
    ‖completionInsertion S hS (S.order-1) R0 Ra R2 H a‖=
      ‖Analytic.A07.coreMap S hS R0 Ra R2 a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [target_completion_norm_sq_integral,target_norm_sq_integral]


#print axioms energy_spec
#print axioms source_norm_sq_integral
#print axioms target_norm_sq_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalEnergyReadback

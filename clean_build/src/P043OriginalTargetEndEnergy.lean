import P043OriginalEndEnergy

/-! The genuine original scalar plus self-dual two-form target energy on
the complete positive end, with its unchanged one-half normalization. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalTargetEndEnergy
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P036OriginalTargetDensity NativeFiniteJets P043OriginalEnergyReadback
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (m : ℕ)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "J" => OriginalActualQuotients.orderedSelfDualInclusion S Ra R2 H

theorem targetEnergy_continuous (a : Analytic.A07.targetCore S hS R0 Ra) :
    Continuous (targetEnergy S hS m R0 Ra R2 a) :=
  (energy_spec S hS R0 m a.1).1.add
    ((energy_spec S hS R2 m (J a.2)).1.const_mul _)

theorem targetEnergy_nonneg (a : Analytic.A07.targetCore S hS R0 Ra)
    (p : Completion.Ambient d) : 0≤targetEnergy S hS m R0 Ra R2 a p :=
  add_nonneg (energy_nonneg S hS R0 m a.1 p)
    (mul_nonneg (by norm_num) (energy_nonneg S hS R2 m (J a.2) p))

theorem target_energy_end_le (anchor : Circle) (side : Bool)
    (a : Analytic.A07.targetCore S hS R0 Ra) :
    (∫ p,targetEnergy S hS (S.order-1) R0 Ra R2 a
      (originalInclusion S (nativeProductEndPoint S.completion side p))
      ∂nativeProductEndTailMeasure K (n:ℝ) side)≤
        ‖Analytic.A07.coreMap S hS R0 Ra R2 a‖^2 := by
  rw [target_norm_sq_integral S hS R0 Ra R2 a]
  exact P043OriginalEndEnergy.integral_end_le S hS anchor side _
    (targetEnergy_continuous S hS (S.order-1) R0 Ra R2 a)
    (targetEnergy_nonneg S hS (S.order-1) R0 Ra R2 a)
    (targetEnergy_integrable S hS (S.order-1) R0 Ra R2 a)

#print axioms targetEnergy_continuous
#print axioms targetEnergy_nonneg
#print axioms target_energy_end_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalTargetEndEnergy


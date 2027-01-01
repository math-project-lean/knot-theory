import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07LiteralDeck
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CoefficientBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe v

def literalTensorFiber (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q ν : ℕ) (k : ℤ) : NativeOrdered 4 q W →L[ℝ] NativeOrdered 4 q W :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin q => (literalDeckEquiv ν k).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Covariant pullback uses the SAME forward derivative in every slot and
the original deck map in the base. This includes ordered derivative slots;
it does not antisymmetrize them. -/
def literalTensorPullback (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q ν : ℕ) (k : ℤ) :
    Lp (NativeOrdered 4 q W) 2 (volume : Measure (NativeE 4)) →L[ℝ]
      Lp (NativeOrdered 4 q W) 2 (volume : Measure (NativeE 4)) :=
  ((literalTensorFiber W q ν k).compLpL 2 volume).comp
    (literalDeckPullback (NativeOrdered 4 q W) ν k).toContinuousLinearMap

theorem literalTensorPullback_readout (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q ν : ℕ) (k : ℤ) (u : Lp (NativeOrdered 4 q W) 2 (volume : Measure (NativeE 4))) :
    (literalTensorPullback W q ν k u : NativeE 4 → NativeOrdered 4 q W) =ᵐ[volume]
      (fun x => (u (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k x)).compContinuousLinearMap
        (fun _ : Fin q => (literalDeckEquiv ν k).toContinuousLinearEquiv.toContinuousLinearMap)) := by
  filter_upwards [(literalTensorFiber W q ν k).coeFn_compLpL
    (literalDeckPullback (NativeOrdered 4 q W) ν k u),
    literalDeckPullback_readout (NativeOrdered 4 q W) ν k u] with x hx hy
  change (((literalTensorFiber W q ν k).compLpL 2 volume)
    (literalDeckPullback (NativeOrdered 4 q W) ν k u)) x = _
  rw [hx,hy]
  rfl

theorem literalTensorPullback_norm_le (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q ν : ℕ) (k : ℤ) (u : Lp (NativeOrdered 4 q W) 2 (volume : Measure (NativeE 4))) :
    ‖literalTensorPullback W q ν k u‖ ≤ ‖literalTensorFiber W q ν k‖ * ‖u‖ := by
  change ‖((literalTensorFiber W q ν k).compLpL 2 volume)
    (literalDeckPullback (NativeOrdered 4 q W) ν k u)‖ ≤ _
  calc
    _ ≤ ‖(literalTensorFiber W q ν k).compLpL 2 volume‖ *
        ‖literalDeckPullback (NativeOrdered 4 q W) ν k u‖ :=
      ((literalTensorFiber W q ν k).compLpL 2 volume).le_opNorm _
    _ ≤ ‖literalTensorFiber W q ν k‖ * ‖literalDeckPullback (NativeOrdered 4 q W) ν k u‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
    _ = _ := by rw [(literalDeckPullback (NativeOrdered 4 q W) ν k).norm_map]

def literalOrderedSlotDecoder (r q : ℕ) (a : Fin q → Fin 4) :
    NativeE r →L[ℝ] NativeOrdered 4 q (NativeE r) :=
  (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear 4 q (NativeE r))).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin 4 => NativeE r) a)

def literalOrderedCoefficientL2 (r q : ℕ) (u : (Fin q → Fin 4) → ChartL2 4 r) :
    Lp (NativeOrdered 4 q (NativeE r)) 2 (volume : Measure (NativeE 4)) :=
  ∑ a, (literalOrderedSlotDecoder r q a).compLpL 2 volume (u a)

theorem literalTensor_coefficientSmoothing_tendsto (r q ν : ℕ) (k : ℤ)
    (margin : ℝ) (hm : 0 < margin) (u : (Fin q → Fin 4) → ChartL2 4 r) :
    Tendsto (fun n => literalTensorPullback (NativeE r) q ν k
      (literalOrderedCoefficientL2 r q (fun a => l2Mollify 4 r
        (NativeMollifierApproximation.approximationRadius margin n)
        (NativeMollifierApproximation.approximationRadius_pos margin hm n) (u a))))
      atTop (𝓝 (literalTensorPullback (NativeE r) q ν k (literalOrderedCoefficientL2 r q u))) := by
  apply ((literalTensorPullback (NativeE r) q ν k).continuous.tendsto _).comp
  unfold literalOrderedCoefficientL2
  apply tendsto_finset_sum
  intro a _
  exact ((literalOrderedSlotDecoder r q a).compLpL 2 volume).continuous.tendsto _ |>.comp
    (l2Mollify_tendsto 4 r margin hm (u a))

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalTensorPullback_readout
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalTensorPullback_norm_le
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalTensor_coefficientSmoothing_tendsto

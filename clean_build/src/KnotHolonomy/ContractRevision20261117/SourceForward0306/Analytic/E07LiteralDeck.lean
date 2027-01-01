import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Convergence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckLinear
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe v

/-- Surjectivity is proved for the original finite-dimensional deck map;
no new atlas linearity/surjectivity premise is introduced. -/
def literalDeckEquiv (ν : ℕ) (k : ℤ) : NativeE 4 ≃ₗᵢ[ℝ] NativeE 4 :=
  LinearIsometryEquiv.ofSurjective (Geometry.GG17.deckCoordinateIsometry ν k)
    (LinearMap.surjective_of_injective (Geometry.GG17.deckCoordinateIsometry ν k).injective)

theorem literalDeckEquiv_apply (ν : ℕ) (k : ℤ) (x : NativeE 4) :
    literalDeckEquiv ν k x = KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k x := rfl

theorem literalDeck_measurePreserving (ν : ℕ) (k : ℤ) :
    MeasurePreserving (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k) volume volume :=
  (literalDeckEquiv ν k).measurePreserving

/-- Literal original cone coordinate pullback. No identification with an
arbitrary A.deck is made before its actual GG07 readback is supplied. -/
def literalDeckPullback (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ν : ℕ) (k : ℤ) :
    Lp W 2 (volume : Measure (NativeE 4)) →ₗᵢ[ℝ] Lp W 2 (volume : Measure (NativeE 4)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (literalDeck_measurePreserving ν k)

theorem literalDeckPullback_readout (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ν : ℕ) (k : ℤ) (u : Lp W 2 (volume : Measure (NativeE 4))) :
    (literalDeckPullback W ν k u : NativeE 4 → W) =ᵐ[volume]
      (fun x => u (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k x)) :=
  Lp.coeFn_compMeasurePreserving u (literalDeck_measurePreserving ν k)

theorem literalDeckPullback_difference_norm (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ν : ℕ) (k : ℤ) (u v : Lp W 2 (volume : Measure (NativeE 4))) :
    ‖literalDeckPullback W ν k u-literalDeckPullback W ν k v‖ = ‖u-v‖ := by
  rw [← map_sub]
  exact (literalDeckPullback W ν k).norm_map _

theorem literalDeck_mollification_tendsto (r : ℕ) (ν : ℕ) (k : ℤ)
    (margin : ℝ) (hm : 0 < margin) (u : ChartL2 4 r) :
    Tendsto (fun n => literalDeckPullback (NativeE r) ν k
      (l2Mollify 4 r (NativeMollifierApproximation.approximationRadius margin n)
        (NativeMollifierApproximation.approximationRadius_pos margin hm n) u))
      atTop (𝓝 (literalDeckPullback (NativeE r) ν k u)) :=
  ((literalDeckPullback (NativeE r) ν k).continuous.tendsto u).comp
    (l2Mollify_tendsto 4 r margin hm u)

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalDeck_measurePreserving
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalDeckPullback_difference_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalDeck_mollification_tendsto

import KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
import KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
import KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy
import KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover

/-! The continuous representative of the SAME original weak connection
inherits the original deck law. The proof transports its a.e. equality
by the actual volume-preserving normal rotation, then uses continuity.
No pointwise off-axis equality is required as a new input. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConnectionAxisIsotropy

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeOriginalComplementAnchor
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureCanonicalCover
open KnotHolonomy.ContractRevision20261029.ActualConnectionCoverContinuousTensor
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.ContractRevision20261029.ActualContinuousAxisIsotropy

/-- The original deck coordinates preserve four-dimensional volume.
This follows from the original two-dimensional normal rotation and the
already verified original coordinate-volume decomposition. -/
theorem original_deckCoordinates_measurePreserving (nu : ℕ) (k : ℤ) :
    MeasurePreserving (deckCoordinates nu k) (volume : Measure (Model 4)) volume := by
  have hsplit : MeasurePreserving normalFirstSplit.toHomeomorph.toMeasurableEquiv volume volume :=
    normalFirstSplit_measurePreserving
  have hrot : MeasurePreserving
      (fun p : Model 2 × Model 2 => (normalRotation (deckCircle nu k) p.1, p.2))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (normalRotation (deckCircle nu k)).measurePreserving.prod (MeasurePreserving.id volume)
  have h := hsplit.symm.comp (hrot.comp hsplit)
  have heq : (fun z : Model 4 => normalFirstSplit.symm
      (normalRotation (deckCircle nu k) (normalFirstSplit z).1, (normalFirstSplit z).2)) =
      deckCoordinates nu k := by
    funext z
    rw [normalFirstSplit_apply, normalFirstSplit_symm_apply]
    unfold deckCoordinates
    congr 1
    ext i
    fin_cases i <;> simp [axisCoordinates, baseCoordinates, tangentialProjection,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  exact heq ▸ h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance : MeasurableSpace (Complement S.completion) := borel (Complement S.completion)
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

theorem continuousSamePullback_deck {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContinuousOn f (uniformizingSource S.completion nu (S.atlas.charts s).chart))
    (hae : nativeNormalTensorPullback S s T =ᵐ[
      volume.restrict (uniformizingSource S.completion nu (S.atlas.charts s).chart)] f)
    (k : ℤ) (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (v : Fin p → Model 4) :
    f (deckCoordinates nu k z) (fun j => actualDeckLinear nu k (v j)) =
      (S.atlas.charts s).isotropy k (f z v) := by
  let C := S.atlas.charts s
  let U := uniformizingSource S.completion nu C.chart
  let w : Fin p → Model 4 := fun j => actualDeckLinear nu k (v j)
  have hU : IsOpen U := uniformizingSource_isOpen S.completion nu C.chart
  have hglobal : ∀ᵐ y : Model 4, y ∈ U → nativeNormalTensorPullback S s T y = f y :=
    (ae_restrict_iff' hU.measurableSet).mp hae
  have hcomp : ∀ᵐ y : Model 4, deckCoordinates nu k y ∈ U →
      nativeNormalTensorPullback S s T (deckCoordinates nu k y) = f (deckCoordinates nu k y) :=
    (original_deckCoordinates_measurePreserving nu k).quasiMeasurePreserving.ae hglobal
  have hAE : (fun y => f (deckCoordinates nu k y) w) =ᵐ[volume.restrict U]
      (fun y => C.isotropy k (f y v)) := by
    filter_upwards [hae, ae_restrict_of_ae hcomp,
      actualOffAxisSource_ae S.completion nu C.chart] with y hy hc hyo
    have hyU : y ∈ U := hyo.1
    rw [← hc (C.deck_source k y hyU), ← hy]
    have h := actualTensorLift_deck_offAxis S.bundle C
      (nativeOriginalComplementAnchor S.completion) T (nativeNormalTensorPullback S s T)
      (nativeNormalTensorPullback_offAxis S s T) k ⟨y,hyo⟩ v
    simpa only [actualDeckCoordinates_fderiv,w] using h
  have hl : ContinuousOn (fun y => f (deckCoordinates nu k y) w) U :=
    (hf.comp (actualDeckCoordinates_contDiff nu k).continuous.continuousOn
      (C.deck_source k)).eval_const w
  have hr : ContinuousOn (fun y => C.isotropy k (f y v)) U :=
    (C.isotropy k).continuous.comp_continuousOn (hf.eval_const v)
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hAE hU hl hr hz

/-- Every tangential axis value of the SAME original weak connection
is fixed by its literal original isotropy character. -/
theorem actualConnectionCoverContinuousTensor_axis_fixed
    (s : Completion.Surface d)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z : Model 4)
    (hz : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (haxis : normalProjection z = 0) (v : Fin 1 → Model 4)
    (hv : ∀ j, normalProjection (v j) = 0) (k : ℤ) :
    (S.atlas.charts s).isotropy k
      (actualConnectionCoverContinuousTensor S hS s a z v) =
      actualConnectionCoverContinuousTensor S hS s a z v := by
  have hae : nativeNormalTensorPullback S s (canonicalBackground S hS a) =ᵐ[
      volume.restrict (uniformizingSource S.completion nu (S.atlas.charts s).chart)]
      actualConnectionCoverContinuousTensor S hS s a := by
    rw [← canonicalCoverTensor_zero_eq_background S hS s a]
    exact actualConnectionCoverContinuousTensor_ae S hS s a
  have h := continuousSamePullback_deck S s (canonicalBackground S hS a)
    (actualConnectionCoverContinuousTensor S hS s a)
    (actualConnectionCoverContinuousTensor_continuousOn S hS s a) hae k z hz v
  rw [original_deckCoordinates_axis nu k z haxis] at h
  have hslots : (fun j => actualDeckLinear nu k (v j)) = v := by
    funext j
    exact original_deckCoordinates_axis nu k (v j) (hv j)
  rw [hslots] at h
  exact h.symm

#print axioms original_deckCoordinates_measurePreserving
#print axioms continuousSamePullback_deck
#print axioms actualConnectionCoverContinuousTensor_axis_fixed

end KnotHolonomy.ContractRevision20261029.ActualConnectionAxisIsotropy
end

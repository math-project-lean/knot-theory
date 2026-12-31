import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator

noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open private periodicDifferential_value read0 from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local notation "End12" => BodyValue →L[ℝ] BodyValue

/-- The pinned physical box reader is nonsingular for the original flat
four-dimensional volume. This is a direct consequence of its exact scale and
restricted-box measure, with no coefficient measurability hypothesis. -/
theorem same_original_physical_box_read_pulls_back_flat_ae
    {p : Model 4 → Prop} (hp : ∀ᵐ x ∂(volume : Measure (Model 4)), p x) :
    ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus), p (physicalBoxRead z) := by
  have hBase :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  exact hBase.2.1.quasiMeasurePreserving.ae
    (Measure.smul_absolutelyContinuous.ae_le
      (Measure.absolutelyContinuous_restrict.ae_le hp))

/-- The actual completed physical first row is exactly the original periodic
first-order operator applied to its original Riesz graph. The coefficients may
agree only on the compact support: outside it both actual source slots vanish.
This supplies no fresh native source return. -/
theorem same_supported_physical_row_is_the_original_periodic_differential
    (O K : Set (Model 4)) (hO : MeasurableSet O)
    (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
    (hPeriodize : ∀ f, (fun z => periodize f z) =ᵐ[volume]
      fun z => O.indicator (fun q => f q) (physicalBoxRead z))
    (Aphys Aper : Fin 4 → Model 4 → End12)
    (Bphys Bper : Model 4 → End12)
    (hAper : ∀ i, Continuous (Aper i)) (hBper : Continuous Bper)
    (hA : ∀ x ∈ K, ∀ i, Aper i x = Aphys i x)
    (hB : ∀ x ∈ K, Bper x = Bphys x)
    (u : actualRieszFirstBodyGraph)
    (J : OrdinaryWindowL2 O) (D : Fin 4 → OrdinaryWindowL2 O)
    (g : OrdinaryWindowL2 O)
    (hZero : actualRieszFirstBodyValue u = periodize J)
    (hSlots : ∀ i, (u : ActualFirstBodySpace).ofLp (some i) = periodize (D i))
    (hSupport : ∀ᵐ x ∂(volume : Measure (Model 4)).restrict O,
      x ∉ K → J x = 0 ∧ ∀ i, D i x = 0)
    (hRow : ∀ᵐ x ∂(volume : Measure (Model 4)).restrict O,
      g x = (∑ i : Fin 4, Aphys i x (D i x)) + Bphys x (J x)) :
    actualPeriodicFirstBodyOperator Aper hAper Bper hBper u = periodize g := by
  classical
  have hs := same_original_physical_box_read_pulls_back_flat_ae
    ((ae_restrict_iff' hO).mp hSupport)
  have hr := same_original_physical_box_read_pulls_back_flat_ae
    ((ae_restrict_iff' hO).mp hRow)
  have hDs := ae_all_iff.mpr (fun i : Fin 4 => hPeriodize (D i))
  apply Lp.ext
  filter_upwards [periodicDifferential_value Aper hAper Bper hBper u,
    hPeriodize g, hPeriodize J, hDs, hs, hr] with z hp hg hJ hD hs hr
  change actualPeriodicFirstBodyOperator Aper hAper Bper hBper u z = periodize g z
  rw [hg]
  change actualPeriodicFirstBodyOperator Aper hAper Bper hBper u z = _ at hp
  rw [hp]
  change (∑ i : Fin 4, Aper i (physicalBoxRead z)
      (((u : ActualFirstBodySpace).ofLp (some i)) z)) +
      Bper (physicalBoxRead z) (actualRieszFirstBodyValue u z) = _
  rw [hZero]
  simp_rw [hSlots, hD]
  rw [hJ]
  by_cases hx : physicalBoxRead z ∈ O
  · simp only [Set.indicator_of_mem hx]
    by_cases hk : physicalBoxRead z ∈ K
    · simp_rw [hA _ hk]
      rw [hB _ hk]
      exact (hr hx).symm
    · have hz := hs hx hk
      rw [hr hx]
      simp only [hz.1, hz.2, map_zero, Finset.sum_const_zero, add_zero]
  · simp only [Set.indicator_of_notMem hx, map_zero, Finset.sum_const_zero, add_zero]

/-- The preceding pointwise row identification retains the same completed
source and target linear maps, hence has the literal composition needed by the
native local estimate. -/
theorem same_completed_physical_row_intertwines_the_original_periodic_operator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (O K : Set (Model 4)) (hO : MeasurableSet O)
    (periodize : OrdinaryWindowL2 O →L[ℝ] PeriodicBodyL2)
    (hPeriodize : ∀ f, (fun z => periodize f z) =ᵐ[volume]
      fun z => O.indicator (fun q => f q) (physicalBoxRead z))
    (Aphys Aper : Fin 4 → Model 4 → End12)
    (Bphys Bper : Model 4 → End12)
    (hAper : ∀ i, Continuous (Aper i)) (hBper : Continuous Bper)
    (hA : ∀ x ∈ K, ∀ i, Aper i x = Aphys i x)
    (hB : ∀ x ∈ K, Bper x = Bphys x)
    (read : X →L[ℝ] actualRieszFirstBodyGraph)
    (J : X →L[ℝ] OrdinaryWindowL2 O)
    (D : Fin 4 → X →L[ℝ] OrdinaryWindowL2 O)
    (R : X →L[ℝ] OrdinaryWindowL2 O)
    (hZero : ∀ x, actualRieszFirstBodyValue (read x) = periodize (J x))
    (hSlots : ∀ x i, (read x : ActualFirstBodySpace).ofLp (some i) = periodize (D i x))
    (hSupport : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ K → J x z = 0 ∧ ∀ i, D i x z = 0)
    (hRow : ∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      R x z = (∑ i : Fin 4, Aphys i z (D i x z)) + Bphys z (J x z)) :
    (actualPeriodicFirstBodyOperator Aper hAper Bper hBper).comp read = periodize.comp R := by
  apply ContinuousLinearMap.ext
  intro x
  exact same_supported_physical_row_is_the_original_periodic_differential
    O K hO periodize hPeriodize Aphys Aper Bphys Bper hAper hBper hA hB
    (read x) (J x) (fun i => D i x) (R x) (hZero x) (hSlots x)
    (hSupport x) (hRow x)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPeriodicRowIdentification

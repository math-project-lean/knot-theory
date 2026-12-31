import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open private cubeP cubeP_coeff cubeG cubeG_read cubeG_slot fcRead fcRead_apply
  fcRead_separates modes graph1_mem frequency from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private physicalCoeff fc_eq_repr vectorCore vectorCore_smooth vectorCore_direction
  vectorCap vectorCap_coefficient vectorCap_value scalarCap_coeff modeBox FB from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointIsItsActualPeriodicGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFourierSmoothCores

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The chosen scalar Fourier projection in the original Riesz construction
is the same finite trigonometric sum, on all twelve original components. -/
theorem same_actual_riesz_cube_is_its_twelve_component_fourier_sum
    (R : ℕ) (hR : 0 < R) (f : PeriodicBodyL2) :
    cubeP R hR f = vectorCap f R := by
  apply sub_eq_zero.mp
  apply fcRead_separates
  intro r k
  rw [map_sub]
  apply sub_eq_zero.mpr
  calc
    fcRead r k (cubeP R hR f) =
        if k ∈ modes R then fcRead r k f else 0 := cubeP_coeff R hR f r k
    _ = if k ∈ modeBox R then
        UnitAddTorus.mFourierBasis.repr (physicalCoeff r f) k else 0 := by
      simp only [modes, modeBox, fcRead_apply, fc_eq_repr]
    _ = fcRead r k (vectorCap f R) := by
      rw [fcRead_apply, fc_eq_repr, vectorCap_coefficient, scalarCap_coeff]

/-- A concrete globally smooth physical representative of the original
finite Fourier cube. It has rank-one ASD's original twelve coordinates. -/
def actualBodyFourierSmooth (c : ActualBodyFourierIndex) : Model 4 → BodyValue :=
  vectorCore (actualRieszFirstBodyValue c.2) c.1.val

theorem actualBodyFourierSmooth_smooth (c : ActualBodyFourierIndex) :
    ContDiff ℝ ∞ (actualBodyFourierSmooth c) :=
  vectorCore_smooth (actualRieszFirstBodyValue c.2) c.1.val

/-- This is the literal zero read of the already fixed dense Fourier core,
not a replacement local graph or a new density premise. -/
theorem same_actual_body_fourier_core_has_its_smooth_zero_read
    (c : ActualBodyFourierIndex) :
    (fun z : PeriodicBodyTorus => actualRieszFirstBodyValue (actualBodyFourierCore c) z)
      =ᵐ[(volume : Measure PeriodicBodyTorus)]
        fun z => actualBodyFourierSmooth c (physicalBoxRead z) := by
  change (fun z => actualRieszFirstBodyValue (cubeG c.1.val c.1.property c.2) z) =ᵐ[_] _
  rw [cubeG_read, same_actual_riesz_cube_is_its_twelve_component_fourier_sum]
  exact vectorCap_value (actualRieszFirstBodyValue c.2) c.1.val

/-- All four derivative slots are the derivatives of that same physical
representative, while the original twelve-component Fourier graph is kept. -/
theorem same_actual_body_fourier_core_has_its_smooth_first_reads
    (c : ActualBodyFourierIndex) (j : Fin 4) :
    (fun z : PeriodicBodyTorus =>
      (actualBodyFourierCore c : ActualFirstBodySpace).ofLp (some j) z)
      =ᵐ[(volume : Measure PeriodicBodyTorus)]
        fun z => fderiv ℝ (actualBodyFourierSmooth c) (physicalBoxRead z)
          (EuclideanSpace.single j (1 : ℝ)) := by
  let u0 := actualRieszFirstBodyValue c.2
  let uj := (c.2 : ActualFirstBodySpace).ofLp (some j)
  have hJet (r : Fin 3 × Fin 4) (k : Fin 4 → ℤ) :
      UnitAddTorus.mFourierBasis.repr (physicalCoeff r uj) k =
        (Complex.I * (k j : ℂ)) *
          UnitAddTorus.mFourierBasis.repr (physicalCoeff r u0) k := by
    have h := (graph1_mem c.2.val).mp c.2.property r j k
    have hzero : actualRieszFirstBodyValue c.2 = (c.2 : ActualFirstBodySpace).ofLp none := rfl
    simpa only [fcRead_apply, fc_eq_repr, frequency, FB, u0, uj, hzero] using h
  change (fun z => (cubeG c.1.val c.1.property c.2).val.ofLp (some j) z) =ᵐ[_] _
  rw [cubeG_slot, same_actual_riesz_cube_is_its_twelve_component_fourier_sum]
  filter_upwards [vectorCap_value uj c.1.val] with z hz
  rw [hz]
  exact (vectorCore_direction u0 uj c.1.val j hJet (physicalBoxRead z)).symm

/-- The exact density proof and its concrete smooth representatives are
supplied together. Native membership of a fresh cutoff return is separate. -/
theorem same_actual_body_fourier_dense_core_has_concrete_smooth_representatives :
    DenseRange actualBodyFourierCoefficients ∧
    (∀ c : ActualBodyFourierIndex, ContDiff ℝ ∞ (actualBodyFourierSmooth c)) ∧
    (∀ c : ActualBodyFourierIndex,
      (fun z : PeriodicBodyTorus => actualRieszFirstBodyValue (actualBodyFourierCore c) z)
        =ᵐ[(volume : Measure PeriodicBodyTorus)]
          fun z => actualBodyFourierSmooth c (physicalBoxRead z)) ∧
    ∀ (c : ActualBodyFourierIndex) (j : Fin 4),
      (fun z : PeriodicBodyTorus =>
        (actualBodyFourierCore c : ActualFirstBodySpace).ofLp (some j) z)
        =ᵐ[(volume : Measure PeriodicBodyTorus)]
          fun z => fderiv ℝ (actualBodyFourierSmooth c) (physicalBoxRead z)
            (EuclideanSpace.single j (1 : ℝ)) :=
  ⟨same_actual_body_fourier_coefficients_are_dense,
    actualBodyFourierSmooth_smooth,
    same_actual_body_fourier_core_has_its_smooth_zero_read,
    same_actual_body_fourier_core_has_its_smooth_first_reads⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyFourierSmoothCores

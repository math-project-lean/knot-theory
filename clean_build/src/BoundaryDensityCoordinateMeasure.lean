import BoundaryDensityPhysical
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Lean.Util.CollectAxioms

/-! The original global complement coordinates expressed in native Euclidean
coordinates. The Pi/Euclidean coordinate identification preserves Lebesgue
measure, so no Jacobian or chart-order factor is silently introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
local notation "E3" => KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas.E3

theorem measurableEquiv_map_withDensity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (mu : Measure X) (eta : Measure Y)
    (he : MeasurePreserving e mu eta) (rho : X → ENNReal) (hrho : Measurable rho) :
    Measure.map e (mu.withDensity rho) =
      eta.withDensity (fun y => rho (e.symm y)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hr : Measurable (fun y => rho (e.symm y)) := hrho.comp e.symm.measurable
  have hfe : Measurable (fun x => f (e x)) := hf.comp e.measurable
  rw [lintegral_map hf e.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hrho hfe,
    lintegral_withDensity_eq_lintegral_mul _ hr hf]
  have hi := he.lintegral_comp (hr.mul hf)
  simpa only [Function.comp_apply, Pi.mul_apply, MeasurableEquiv.symm_apply_apply] using hi

def nativeComplementCoordinates (K : Representative) (z₀ : Circle)
    (p : Complement K) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (complementCoordinates K z₀ p)

def nativeCoordinateDensity (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : E3) : ENNReal :=
  patchedConeCoordinateVolumeDensity K nu z₀ ((EuclideanSpace.equiv (Fin 3) ℝ) x)

theorem nativeCoordinateDensity_measurable (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measurable (nativeCoordinateDensity K nu z₀) :=
  (patchedConeCoordinateVolumeDensity_measurable K nu z₀).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable

theorem nativeComplementCoordinates_measurable (K : Representative) (z₀ : Circle) :
    Measurable (nativeComplementCoordinates K z₀) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
    (complementCoordinates_contMDiff K z₀).continuous.measurable

theorem patchedCone_nativeCoordinate_measure (K : Representative) (nu : ℝ) (z₀ : Circle) :
    Measure.map (nativeComplementCoordinates K z₀) (patchedConeMeasure K nu) =
      volume.withDensity (nativeCoordinateDensity K nu z₀) := by
  let e : R3 ≃ᵐ E3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hm := measurableEquiv_map_withDensity e volume volume he
    (patchedConeCoordinateVolumeDensity K nu z₀)
    (patchedConeCoordinateVolumeDensity_measurable K nu z₀)
  rw [← patchedConeMeasure_map_coordinates K nu z₀, Measure.map_map e.measurable
    (complementCoordinates_contMDiff K z₀).continuous.measurable] at hm
  exact hm

theorem nativeCoordinateDensity_at (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    nativeCoordinateDensity K nu z₀ (nativeComplementCoordinates K z₀ p) =
      ENNReal.ofReal (Real.sqrt (patchedConeCoordinateGram K nu z₀ p).det) := by
  have hp := complementCoordinates_mem K z₀ p
  change patchedConeCoordinateVolumeDensity K nu z₀ (complementCoordinates K z₀ p) = _
  rw [patchedConeCoordinateVolumeDensity, dif_pos hp]
  have hi := (complementCoordinateDiffeomorph K z₀).symm_apply_apply p
  change (complementCoordinateDiffeomorph K z₀).symm ⟨complementCoordinates K z₀ p, hp⟩ = p at hi
  rw [hi]

theorem nativeCoordinateDensity_ne_top (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : E3) : nativeCoordinateDensity K nu z₀ x ≠ ∞ := by
  unfold nativeCoordinateDensity patchedConeCoordinateVolumeDensity
  split <;> simp

#print axioms patchedCone_nativeCoordinate_measure
#print axioms nativeCoordinateDensity_at

end P038.BoundaryDensity

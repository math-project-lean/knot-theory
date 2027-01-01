import KnotHolonomy.ContractRevision20261031.ActualClosedScalarModelWeak

/-!
The one required measure direction from the actual Model3 scalar readout
back to the original cone Hilbert representative. The original coordinate
pushforward is used literally; absolute continuity of its proved density
transfers the null set. No reverse measure theorem, regularity premise,
or replacement of the physical scalar is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarAeTransport
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open GaugeGeometry SphereIntegration SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualClosedScalarEuclideanWeak ActualClosedScalarModelWeak

/-- An a.e. scalar constant in the actual volume-preserving Model3 chart
is the same a.e. scalar constant for the original cone measure. -/
theorem native_scalar_ae_constant_of_model3 (K : Representative) (nu : ℝ) (z0 : Circle)
    (f : Complement K → ℝ) (c : ℝ)
    (hf : ∀ᵐ x ∂(volume : Measure (Model 3)).restrict (scalarModelOpen K z0),
      complementCoordinateExtension K z0 f (SphereChart.euclideanCoordinates.symm x) = c) :
    ∀ᵐ p ∂patchedConeMeasure K nu, f p = c := by
  have hmodel : ∀ᵐ x : Model 3,
      x ∈ scalarModelOpen K z0 →
        complementCoordinateExtension K z0 f (SphereChart.euclideanCoordinates.symm x) = c :=
    ae_imp_of_ae_restrict hf
  have hcoord : ∀ᵐ x : R3,
      x ∈ complementCoordinateOpen K z0 → complementCoordinateExtension K z0 f x = c := by
    have h := sourceEuclideanCoordinates_measurePreserving.quasiMeasurePreserving.ae hmodel
    filter_upwards [h] with x hx
    intro hxOpen
    have hxModel : SphereChart.euclideanCoordinates x ∈ scalarModelOpen K z0 := by
      change SphereChart.euclideanCoordinates.symm (SphereChart.euclideanCoordinates x) ∈
        complementCoordinateOpen K z0
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hxOpen
    have he := hx hxModel
    change complementCoordinateExtension K z0 f
      (SphereChart.euclideanCoordinates.symm (SphereChart.euclideanCoordinates x)) = c at he
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using he
  have hdensity : ∀ᵐ x ∂(volume : Measure R3).withDensity
      (patchedConeCoordinateVolumeDensity K nu z0),
      x ∈ complementCoordinateOpen K z0 → complementCoordinateExtension K z0 f x = c :=
    (withDensity_absolutelyContinuous (volume : Measure R3)
      (patchedConeCoordinateVolumeDensity K nu z0)).ae_le hcoord
  rw [← patchedConeMeasure_map_coordinates K nu z0] at hdensity
  have hnative := ae_of_ae_map
    (complementCoordinates_measurableEmbedding K z0).measurable.aemeasurable hdensity
  filter_upwards [hnative] with p hp
  simpa only [complementCoordinateExtension_apply] using hp (complementCoordinates_mem K z0 p)

/-- The literal diagonal physical coordinate is recovered from its real
Hilbert inner-product readout, after the same null set has been transported. -/
theorem actual_diagonal_ae_constant_of_model3 (K : Representative) {nu : ℝ}
    (z0 : Circle) (eta : FixedCone.H K nu) (c : ℝ)
    (hf : ∀ᵐ x ∂(volume : Measure (Model 3)).restrict (scalarModelOpen K z0),
      scalarModelReadout K z0 eta (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))) x = c) :
    ∀ᵐ p ∂patchedConeMeasure K nu, (eta p 0).fst = c := by
  have h := native_scalar_ae_constant_of_model3 K nu z0
    (fun p => inner ℝ (eta p 0) (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))) c hf
  filter_upwards [h] with p hp
  simpa only [WithLp.prod_inner_apply, WithLp.fst, inner_zero_right,
    add_zero, Real.inner_apply, mul_one] using hp

#print axioms native_scalar_ae_constant_of_model3
#print axioms actual_diagonal_ae_constant_of_model3

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarAeTransport

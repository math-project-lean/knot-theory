import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisRadialEnergy
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
The actual normal logarithmic symbol is critical in two real dimensions.
The original global factor has exactly this normal derivative energy in its
original inner uniformizing chart. Polar change of variables and Fubini are
used with their actual Jacobian, not by testing one measure-zero ray.
The transfer to the original physical four-volume/core is a separate step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPlaneEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisLocalProfile
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisRadialEnergy

def planeRadiusSq (p : ℝ × ℝ) : ℝ := p.1^2+p.2^2
def planeLogEnergy (p : ℝ × ℝ) : ℝ :=
  4 / (planeRadiusSq p * (1+planeRadiusSq p)^2)

theorem planeRadiusSq_polar (p : ℝ × ℝ) :
    planeRadiusSq (polarCoord.symm p) = p.1^2 := by
  change (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2
  nlinarith [Real.cos_sq_add_sin_sq p.2]

/-- Nonintegrability on every full two-dimensional normal disk. -/
theorem planeLogEnergy_not_integrable (R : ℝ) (hR : 0 < R) :
    ¬ IntegrableOn planeLogEnergy {p : ℝ × ℝ | planeRadiusSq p < R^2} := by
  intro h
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := fun p hp => ⟨hp.1.1,hp.2⟩
  have himage : polarCoord.symm '' S ⊆ {p : ℝ × ℝ | planeRadiusSq p < R^2} := by
    rintro p ⟨q,hq,rfl⟩
    change planeRadiusSq (polarCoord.symm q) < R^2
    rw [planeRadiusSq_polar]
    nlinarith [hq.1.1,hq.1.2]
  have hpolar := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono hsub) planeLogEnergy).mp (h.mono_set himage)
  have he : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * (2/(p.1*(1+p.1^2)))^2) S := by
    apply hpolar.congr_fun _ hS
    intro p hp
    dsimp only
    rw [det_fderivPolarCoordSymm,abs_of_pos hp.1.1]
    change p.1 * planeLogEnergy (polarCoord.symm p) = _
    rw [planeLogEnergy,planeRadiusSq_polar]
    field_simp [hp.1.1.ne']
    <;> ring
  have hangle : (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi) ≠ 0 := by
    rw [ne_eq,Measure.restrict_eq_zero,Real.volume_Ioo,ENNReal.ofReal_eq_zero]
    linarith [Real.pi_pos]
  rw [IntegrableOn,show S = Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at he
  exact radialLog_energy_not_integrable R hR (he.of_comp_fst hangle)

/-- The same singularity persists on any positive-measure tangential set.
No compactness or integrability assumption is substituted for Fubini. -/
theorem planeLogEnergy_product_not_integrable
    (T : Set (ℝ × ℝ)) (hT : volume T ≠ 0) (R : ℝ) (hR : 0 < R) :
    ¬ IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => planeLogEnergy p.2)
      (T ×ˢ {p : ℝ × ℝ | planeRadiusSq p < R^2}) := by
  intro h
  rw [IntegrableOn,Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ),← Measure.prod_restrict] at h
  exact planeLogEnergy_not_integrable R hR
    (h.of_comp_snd (mt Measure.restrict_eq_zero.mp hT))

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The computed energy is the actual original normal-symbol energy of the
SAME global axis factor, with both original normal tangent directions. -/
theorem globalAxisFactor_normalDerivativeEnergy
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    {innerSq outerSq : ℝ} (hio : innerSq < outerSq) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hinner : actualAxisSquaredDistance c z < innerSq)
    (hoff : ASDGeometry.normalProjection z ≠ 0) :
    (∑ i : Fin 2,
      (fderiv ℝ (fun w : Model 4 => Real.log
        (globalAxisFactor G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C w))) z
        (ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)))^2) =
      4 / (‖ASDGeometry.normalProjection z‖^2 *
        (1+‖ASDGeometry.normalProjection z‖^2)^2) := by
  rw [globalAxisFactor_log_uniformizing_fderiv G nu C c hio z hz hinner hoff]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    actualNormalProjection_normalInclusion,innerSL_apply_apply,
    EuclideanSpace.inner_basisFun_real,smul_eq_mul,mul_pow,← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  have hn : ‖ASDGeometry.normalProjection z‖ ≠ 0 := norm_ne_zero_iff.mpr hoff
  have hd : (1+‖ASDGeometry.normalProjection z‖^2) ≠ 0 := by positivity
  field_simp [hn,hd]
  <;> ring

#print axioms planeLogEnergy_not_integrable
#print axioms planeLogEnergy_product_not_integrable
#print axioms globalAxisFactor_normalDerivativeEnergy
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPlaneEnergy

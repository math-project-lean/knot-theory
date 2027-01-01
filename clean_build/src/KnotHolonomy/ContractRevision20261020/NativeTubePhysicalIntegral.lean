import KnotHolonomy.ContractRevision20261020.NativeTubeCoverMeasure
import KnotHolonomy.ContractRevision20261020.NativeTubeAxisWeakSystem

/-!
Exact transfer of the ORIGINAL patched-cone volume to all genuine tube
cover sheets.  The retained density is speed/nu, derived from the actual
round Jacobian times the actual cone metric volume ratio.  The geometric
full-cover density speed has an additional factor nu; it is not confused
with the pushforward-normalized density.  These nonnegative identities
also apply to squared norms before establishing any integrability.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection

/-- Pullback of the actual nonnegative physical scalar, with the original
measurable zero extension at the removed knot. -/
def nativeTubePulledScalar (K : Representative) (f : Complement K → ℝ≥0∞) (x : R3) : ℝ≥0∞ :=
  complementExtendZero K f (tubeSphereParameter K x)

theorem nativeTubePulledScalar_measurable (K : Representative)
    (f : Complement K → ℝ≥0∞) (hf : Measurable f) :
    Measurable (nativeTubePulledScalar K f) :=
  (complementExtendZero_measurable K f hf).comp (tubeSphereParameter_contMDiff K).continuous.measurable

def nativeTubeConeCartesianDensity (K : Representative) (nu : ℝ) (x : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (tubeLongitudinalSpeed K (Circle.exp (x 0)) / nu)

theorem nativeTubeConeCartesianDensity_measurable (K : Representative) (nu : ℝ) :
    Measurable (nativeTubeConeCartesianDensity K nu) := by
  have h : Continuous (fun x : R3 => tubeLongitudinalSpeed K (Circle.exp (x 0))) :=
    (tubeLongitudinalSpeed_continuous K).comp
      (Circle.exp.continuous.comp (ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ).continuous)
  exact (h.div_const nu).measurable.ennreal_ofReal

/-- The actual inner-tube density formula is integrated against the
unchanged patchedConeMeasure.  The null axis is removed only in the
proved almost-everywhere comparison of coordinate integrands. -/
theorem nativeTubePhysical_lintegral_base
    (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (R : ℝ) (hR : R ≤ innerRadius K)
    (f : Complement K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in complementTubeBall K R, f p ∂patchedConeMeasure K nu) =
      ∫⁻ x in tubeCartesianBase R,
        nativeTubeConeCartesianDensity K nu x * nativeTubePulledScalar K f x := by
  have hRt : R ≤ tubeRadius K :=
    hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  let rho : Complement K → ℝ≥0∞ := fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu 1 p)
  have hrho : Measurable rho := (patchedConeVolumeRatio_continuous K nu 1).measurable.ennreal_ofReal
  have hprod : Measurable (fun p => rho p * f p) := hrho.mul hf
  calc
    _ = ∫⁻ p in complementTubeBall K R, rho p * f p ∂complementMeasure K := by
      rw [patchedConeMeasure_eq_withDensity K nu 1]
      exact setLIntegral_withDensity_eq_setLIntegral_mul _ hrho hf
        (complementTubeBall_isOpen K hRt).measurableSet
    _ = ∫⁻ p in tubeBallImage K R, complementExtendZero K (fun q => rho q * f q) p
        ∂(volume : Measure E4).toSphere :=
      complementMeasure_setLIntegral_extendZero K (tubeBallImage K R)
        (tubeBallImage_isOpen K hRt).measurableSet _ hprod
    _ = ∫⁻ x in tubeCartesianBase R, ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x)) *
        complementExtendZero K (fun q => rho q * f q) (tubeSphereParameter K x) :=
      toSphere_lintegral_tubeCartesian K hRt _ (complementExtendZero_measurable K _ hprod)
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (tubeCartesianBase_measurableSet R),
        ae_restrict_of_ae nativeTubeNormal_ne_zero_ae] with x hx hn
      let q : nativeTubeSourceOpen K := ⟨tubeCartesianSource x, by
        exact ⟨lt_of_lt_of_le hx.2 hRt, hn⟩⟩
      have hq : ‖q.1.2‖ ≤ innerRadius K := hx.2.le.trans hR
      have hp : tubeSphereParameter K x = (nativeTubeParam K q : S3) := rfl
      change ENNReal.ofReal (tubeCartesianJacobian K (tubeCartesianSource x)) *
          complementExtendZero K (fun q => rho q * f q) (tubeSphereParameter K x) =
        nativeTubeConeCartesianDensity K nu x * complementExtendZero K f (tubeSphereParameter K x)
      rw [hp, complementExtendZero_coe, complementExtendZero_coe]
      calc
        _ = (ENNReal.ofReal (patchedConeVolumeRatio K nu 1 (nativeTubeParam K q)) *
            ENNReal.ofReal (tubeCartesianJacobian K (q : Source))) * f (nativeTubeParam K q) := by
          dsimp only [rho, q]
          ac_rfl
        _ = ENNReal.ofReal (patchedConeVolumeRatio K nu 1 (nativeTubeParam K q) *
            tubeCartesianJacobian K (q : Source)) * f (nativeTubeParam K q) := by
          rw [ENNReal.ofReal_mul (patchedConeVolumeRatio_pos K hnu.ne' 1 _).le]
        _ = _ := by
          rw [patchedConeVolumeRatio_mul_tubeJacobian K hnu 1 q hq]
          rfl

theorem nativeTubeCartesianCover_preimage_base (nu : ℕ) (R : ℝ) :
    nativeTubeCartesianCover nu ⁻¹' tubeCartesianBase R = tubeCartesianBase R := by
  ext x
  simp only [Set.mem_preimage, tubeCartesianBase, Set.mem_setOf_eq,
    nativeTubeCartesianCover_normal, NormalCone.coverMap_norm]
  rfl

theorem nativeTubeConeCartesianDensity_cover (K : Representative) (nu : ℕ) (x : R3) :
    nativeTubeConeCartesianDensity K (nu : ℝ) (nativeTubeCartesianCover nu x) =
      nativeTubeConeCartesianDensity K (nu : ℝ) x := rfl

/-- Every sheet of the original finite source cover, with the actual
normalized speed/nu density, integrates to the original physical measure. -/
theorem nativeTubePhysical_lintegral_cover
    (K : Representative) (nu : ℕ) (hnu : 0 < nu)
    (R : ℝ) (hR : R ≤ innerRadius K)
    (f : Complement K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in tubeCartesianBase R, nativeTubeConeCartesianDensity K (nu : ℝ) x *
      nativeTubePulledScalar K f (nativeTubeCartesianCover nu x)) =
        ∫⁻ p in complementTubeBall K R, f p ∂patchedConeMeasure K (nu : ℝ) := by
  have hg := (nativeTubeConeCartesianDensity_measurable K (nu : ℝ)).mul
    (nativeTubePulledScalar_measurable K f hf)
  have h := (nativeTubeCartesianCover_measurePreserving nu hnu).setLIntegral_comp_preimage
    (tubeCartesianBase_measurableSet R) hg
  rw [nativeTubeCartesianCover_preimage_base] at h
  change (∫⁻ x in tubeCartesianBase R,
      nativeTubeConeCartesianDensity K (nu : ℝ) (nativeTubeCartesianCover nu x) *
        nativeTubePulledScalar K f (nativeTubeCartesianCover nu x)) =
    ∫⁻ x in tubeCartesianBase R,
      nativeTubeConeCartesianDensity K (nu : ℝ) x * nativeTubePulledScalar K f x at h
  simp only [nativeTubeConeCartesianDensity_cover] at h
  exact h.trans (nativeTubePhysical_lintegral_base K (by exact_mod_cast hnu) R hR f hf).symm

/-- The genuine smooth product metric on the full cover has density speed.
Its integral has the expected finite-cover degree factor, unlike the
pushforward-normalized density used in the preceding theorem. -/
def nativeTubeFullCartesianDensity (K : Representative) (x : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (tubeLongitudinalSpeed K (Circle.exp (x 0)))

theorem nativeTubeFullCartesianDensity_eq (K : Representative)
    (nu : ℕ) (hnu : 0 < nu) (x : R3) :
    nativeTubeFullCartesianDensity K x =
      (nu : ℝ≥0∞) * nativeTubeConeCartesianDensity K (nu : ℝ) x := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast hnu.ne'
  unfold nativeTubeFullCartesianDensity nativeTubeConeCartesianDensity
  rw [← ENNReal.ofReal_natCast nu, ← ENNReal.ofReal_mul (Nat.cast_nonneg nu)]
  congr 1
  field_simp [hn]

theorem nativeTubePhysical_lintegral_fullCover
    (K : Representative) (nu : ℕ) (hnu : 0 < nu)
    (R : ℝ) (hR : R ≤ innerRadius K)
    (f : Complement K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in tubeCartesianBase R, nativeTubeFullCartesianDensity K x *
      nativeTubePulledScalar K f (nativeTubeCartesianCover nu x)) =
        (nu : ℝ≥0∞) *
          ∫⁻ p in complementTubeBall K R, f p ∂patchedConeMeasure K (nu : ℝ) := by
  simp_rw [nativeTubeFullCartesianDensity_eq K nu hnu, mul_assoc]
  rw [lintegral_const_mul' _ _ (by simp), nativeTubePhysical_lintegral_cover K nu hnu R hR f hf]

end KnotHolonomy.ContractRevision20261020.NativeFredholm

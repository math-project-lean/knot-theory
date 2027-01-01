import KnotHolonomy.ContractRevision20261020.NativeNormalAxisWeakExtension
import KnotHolonomy.ContractRevision20261020.NativeScalarWeakGradientSobolev

/-! The SAME scalar, smooth only away from the original codimension-two
axis, satisfies a local four-dimensional Sobolev inequality as soon as
its actual value and classical partials have finite quadratic energy.
All full-space weak identities are derived by the axis cutoff argument.
No smooth extension, new representative, or weak-derivative premise is
inserted into the scalar statement. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisScalarSobolev
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeNormalCoverAlmostEverywhere NativeNormalAxisWeakExtension NativeWeakH1Sobolev

theorem nativeNormalAxisFunction_aestronglyMeasurable
    {W : Type*} [NormedAddCommGroup W] (f : Model 4 → W)
    (hf : ContinuousOn f {z | ASDGeometry.normalProjection z ≠ 0}) :
    AEStronglyMeasurable f volume := by
  classical
  let U : Set (Model 4) := {z | ASDGeometry.normalProjection z ≠ 0}
  have hU : IsOpen U :=
    (isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous
  have hm : AEStronglyMeasurable f (volume.restrict U) := hf.aestronglyMeasurable hU.measurableSet
  apply ((aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hm).congr
  filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
  exact Set.indicator_of_mem hz f

/-- Values on the actual null axis are retained. Only an auxiliary
piecewise function is used to prove measurability of that same scalar. -/
theorem nativeNormalAxisScalar_aestronglyMeasurable (f : Model 4 → ℝ)
    (hf : ContinuousOn f {z | ASDGeometry.normalProjection z ≠ 0}) :
    AEStronglyMeasurable f volume := by
  classical
  let U : Set (Model 4) := {z | ASDGeometry.normalProjection z ≠ 0}
  have hU : IsOpen U :=
    (isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous
  have hm : Measurable (U.piecewise f (fun _ => (0 : ℝ))) :=
    hf.measurable_piecewise continuousOn_const hU.measurableSet
  apply hm.aestronglyMeasurable.congr
  filter_upwards [actualNormalProjection_ne_zero_ae] with z hz
  exact Set.piecewise_eq_of_mem U f (fun _ => (0 : ℝ)) hz

theorem nativeNormalAxisScalar_partial_aestronglyMeasurable (f : Model 4 → ℝ)
    (hf : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (v : Model 4) :
    AEStronglyMeasurable (fun z => fderiv ℝ f z v) volume := by
  have hU : IsOpen {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
    (isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous
  have hfc : ContDiffOn ℝ ∞ f {z | ASDGeometry.normalProjection z ≠ 0} :=
    fun z hz => (hf z hz).contDiffWithinAt
  exact nativeNormalAxisScalar_aestronglyMeasurable _
    ((hfc.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)

theorem nativeNormalAxisScalar_differential_aestronglyMeasurable (f : Model 4 → ℝ)
    (hf : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    AEStronglyMeasurable (fderiv ℝ f) volume := by
  have hU : IsOpen {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
    (isOpen_ne (x := (0 : Model 2))).preimage ASDGeometry.normalProjection.continuous
  have hfc : ContDiffOn ℝ ∞ f {z | ASDGeometry.normalProjection z ≠ 0} :=
    fun z hz => (hf z hz).contDiffWithinAt
  exact nativeNormalAxisFunction_aestronglyMeasurable _
    (hfc.continuousOn_fderiv_of_isOpen hU (by simp))

/-- Finite quadratic energy is converted to membership for the same
scalar; the measurable value on the normal axis is never postulated. -/
theorem nativeNormalAxisScalar_memLp_of_lintegral (f : Model 4 → ℝ)
    (hf : ContinuousOn f {z | ASDGeometry.normalProjection z ≠ 0})
    (hfinite : (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ)) < ⊤) : MemLp f 2 volume := by
  have hm := nativeNormalAxisScalar_aestronglyMeasurable f hf
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).mpr
  simpa using hfinite

theorem nativeNormalAxisScalar_partial_memLp_of_lintegral (f : Model 4 → ℝ)
    (hf : ∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (v : Model 4)
    (hfinite : (∫⁻ z, ‖fderiv ℝ f z v‖ₑ ^ (2 : ℕ)) < ⊤) :
    MemLp (fun z => fderiv ℝ f z v) 2 volume := by
  have hm := nativeNormalAxisScalar_partial_aestronglyMeasurable f hf v
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hm).mpr
  simpa using hfinite

/-- The fixed compact region supplies its finite constant before the
scalar is chosen. Its actual classical derivatives, with their original
values at every point, supply the right-hand side. -/
theorem nativeNormalAxisScalar_local_L4_bound (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (f : Model 4 → ℝ),
      (∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z) →
      MemLp f 2 volume →
      (∀ i : Fin 4, MemLp (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume) →
      eLpNorm f 4 (volume.restrict Q) ≤
        L * (eLpNorm f 2 volume +
          ∑ i : Fin 4, eLpNorm (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume) := by
  obtain ⟨L,hL,hbound⟩ := nativeScalarCompactTest_L4_compact_bound Q hQ
  refine ⟨L,hL,?_⟩
  intro f hsmooth hf hg
  apply hbound f (fun i z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) hf hg
  exact nativeNormalAxis_full_weak_partials f
    (fun i z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) hf hg hsmooth
    (fun _ _ _ => rfl)

/-- The quadratic energy of the SAME actual scalar and its literal
differential is the only right-hand side. If it is finite, its L2 and
full weak H1 admission are derived; if it is infinite, the extended-real
inequality is automatic. Thus there is no extra H1 or lift premise. -/
theorem nativeNormalAxisScalar_local_energy_bound (Q : Set (Model 4)) (hQ : IsCompact Q) :
    ∃ L : ℝ≥0∞, 0 < L ∧ L < ⊤ ∧ ∀ (f : Model 4 → ℝ),
      (∀ z, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z) →
      (∫⁻ z in Q, ‖f z‖ₑ ^ (4 : ℕ)) ≤
        L * (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) + ‖fderiv ℝ f z‖ₑ ^ (2 : ℕ)) ^ (2 : ℕ) := by
  obtain ⟨L,hL,hbound⟩ := nativeScalarCompactTest_gradient_energy_bound Q hQ
  have hpos : 0 < (1 : ℝ≥0∞)+L := lt_of_lt_of_le (by norm_num) le_self_add
  refine ⟨1+L,hpos,ENNReal.add_lt_top.mpr ⟨by norm_num,hL⟩,?_⟩
  intro f hsmooth
  let E : ℝ≥0∞ := ∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) + ‖fderiv ℝ f z‖ₑ ^ (2 : ℕ)
  by_cases hE : E = ⊤
  · change _ ≤ (1+L)*E ^ (2 : ℕ)
    rw [hE,ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.mul_top hpos.ne']
    exact le_top
  have hEf : (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ)) < ⊤ :=
    (lintegral_mono (fun _ => le_self_add)).trans_lt (lt_top_iff_ne_top.mpr hE)
  have hED : (∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ (2 : ℕ)) < ⊤ :=
    (lintegral_mono (fun _ => le_add_self)).trans_lt (lt_top_iff_ne_top.mpr hE)
  have hf : MemLp f 2 volume := nativeNormalAxisScalar_memLp_of_lintegral f
    (fun z hz => (hsmooth z hz).continuousAt.continuousWithinAt) hEf
  have hmD := nativeNormalAxisScalar_differential_aestronglyMeasurable f hsmooth
  have hD : MemLp (fderiv ℝ f) 2 volume := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hmD).mpr
    simpa using hED
  have hg (i : Fin 4) : MemLp
      (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) 2 volume := by
    apply hD.of_le (nativeNormalAxisScalar_partial_aestronglyMeasurable f hsmooth _)
    exact Eventually.of_forall (fun z => by
      simpa only [(EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i,mul_one] using
        (fderiv ℝ f z).le_opNorm (EuclideanSpace.basisFun (Fin 4) ℝ i))
  have hweak := nativeNormalAxis_full_weak_partials f
    (fun i z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) hf hg hsmooth
    (fun _ _ _ => rfl)
  exact (hbound f (fderiv ℝ f) hf hD hweak).trans
    (_root_.mul_le_mul_left (show L ≤ 1+L from le_add_self) _)

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisScalarSobolev

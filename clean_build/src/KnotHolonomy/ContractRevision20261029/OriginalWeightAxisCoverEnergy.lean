import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPlaneEnergy

/-!
Actual four-dimensional Lebesgue divergence of the SAME global factor on
its ORIGINAL uniformizing source. The normal plane is combined with an
actual positive-measure tangential neighborhood; the deleted axis is null.
The original physical metric-volume/core transfer is still separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisCoverEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPlaneEnergy

def fourCoordinates : Model 4 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).symm |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)) |>.trans
    (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow)

theorem fourCoordinates_apply (z : Model 4) :
    fourCoordinates z = ((z 0,z 1),(z 2,z 3)) := rfl

theorem fourCoordinates_symm_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    fourCoordinates.symm p = WithLp.toLp 2 ![p.1.1,p.1.2,p.2.1,p.2.2] := by
  apply fourCoordinates.injective
  rw [fourCoordinates.apply_symm_apply,fourCoordinates_apply]
  rfl

theorem fourCoordinates_measurePreserving : MeasurePreserving fourCoordinates := by
  exact ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).symm.comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))))

theorem fourCoordinates_symm_continuous : Continuous fourCoordinates.symm := by
  change Continuous (fun p => fourCoordinates.symm p)
  simp_rw [fourCoordinates_symm_apply]
  fun_prop

def normalLogEnergy (z : Model 4) : ℝ :=
  4 / (‖ASDGeometry.normalProjection z‖^2 * (1+‖ASDGeometry.normalProjection z‖^2)^2)

theorem normalProjection_norm_sq (z : Model 4) :
    ‖ASDGeometry.normalProjection z‖^2 = z 2^2+z 3^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,ASDGeometry.normalProjection,
    ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,Fin.sum_univ_two,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem normalLogEnergy_fourCoordinates_symm (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    normalLogEnergy (fourCoordinates.symm p) = planeLogEnergy p.2 := by
  rw [normalLogEnergy,normalProjection_norm_sq,fourCoordinates_symm_apply]
  rfl

theorem planeDisk_subset_ball (R : ℝ) (hR : 0 < R) :
    {p : ℝ × ℝ | planeRadiusSq p < R^2} ⊆ Metric.ball 0 R := by
  intro p hp
  have hx : |p.1| < R := by
    have hs : |p.1|^2 < R^2 := by simpa only [sq_abs] using
      (lt_of_le_of_lt (by dsimp only [planeRadiusSq]; nlinarith [sq_nonneg p.2] : p.1^2 ≤ planeRadiusSq p) hp)
    nlinarith [abs_nonneg p.1]
  have hy : |p.2| < R := by
    have hs : |p.2|^2 < R^2 := by simpa only [sq_abs] using
      (lt_of_le_of_lt (by dsimp only [planeRadiusSq]; nlinarith [sq_nonneg p.1] : p.2^2 ≤ planeRadiusSq p) hp)
    nlinarith [abs_nonneg p.2]
  simpa only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using
    And.intro hx hy

/-- Nonintegrability on every actual four-dimensional neighborhood of an
axis point, proved by the literal volume-preserving ordered coordinates. -/
theorem normalLogEnergy_not_integrableOn_nhds
    (c : Model 4) (hc : ASDGeometry.normalProjection c = 0)
    (U : Set (Model 4)) (hU : U ∈ 𝓝 c) : ¬ IntegrableOn normalLogEnergy U := by
  intro h
  have hpre : fourCoordinates.symm ⁻¹' U ∈ 𝓝 (fourCoordinates c) :=
    fourCoordinates_symm_continuous.continuousAt.preimage_mem_nhds
      (by simpa only [fourCoordinates.symm_apply_apply] using hU)
  have hc0 := (normalProjection_eq_zero_iff c).mp hc
  rw [fourCoordinates_apply,hc0.1,hc0.2] at hpre
  obtain ⟨T,hT,N,hN,hTN⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hprod : T ×ˢ {p : ℝ × ℝ | planeRadiusSq p < R^2} ⊆
      fourCoordinates.symm ⁻¹' U := by
    intro p hp
    exact hTN ⟨hp.1,hball (planeDisk_subset_ball R hR hp.2)⟩
  have htrans := (fourCoordinates_measurePreserving.symm.integrableOn_comp_preimage
    fourCoordinates.symm.measurableEmbedding).mpr h
  apply planeLogEnergy_product_not_integrable T (Measure.measure_pos_of_mem_nhds volume hT).ne' R hR
  simpa only [Function.comp_def,normalLogEnergy_fourCoordinates_symm] using htrans.mono_set hprod

theorem original_axis_volume_zero :
    volume {z : Model 4 | ASDGeometry.normalProjection z = 0} = 0 := by
  apply Measure.addHaar_submodule volume (LinearMap.ker ASDGeometry.normalProjection.toLinearMap)
  rw [ne_eq,LinearMap.ker_eq_top]
  intro h
  have he := congrArg (fun L : Model 4 →ₗ[ℝ] Model 2 =>
    L (ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ 0))) h
  simp only [ContinuousLinearMap.coe_coe,actualNormalProjection_normalInclusion,
    LinearMap.zero_apply] at he
  have h0 := congrArg (fun v : Model 2 => v 0) he
  norm_num [EuclideanSpace.basisFun_apply] at h0

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The SAME global factor has nonintegrable actual normal derivative
energy on the SAME original full uniformizing neighborhood in four variables.
The measure here is explicitly cover Lebesgue volume, not S.measure. -/
theorem globalAxisFactor_normalDerivativeEnergy_not_integrable
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    (hc : ASDGeometry.normalProjection c = 0)
    (hcs : c ∈ ASDGeometry.uniformizingSource G nu C)
    {innerSq outerSq : ℝ} (hi : 0 < innerSq) (hio : innerSq < outerSq) :
    ¬ IntegrableOn (fun z : Model 4 => ∑ i : Fin 2,
      (fderiv ℝ (fun w : Model 4 => Real.log
        (globalAxisFactor G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C w))) z
        (ASDGeometry.normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)))^2)
      (ASDGeometry.uniformizingSource G nu C ∩
        {z : Model 4 | actualAxisSquaredDistance c z < innerSq}) := by
  intro h
  let U := ASDGeometry.uniformizingSource G nu C ∩
        {z : Model 4 | actualAxisSquaredDistance c z < innerSq}
  have hU : IsOpen U := (ASDGeometry.uniformizingSource_isOpen G nu C).inter
    (isOpen_lt (actualAxisSquaredDistance_contDiff c).continuous continuous_const)
  have hcU : c ∈ U := by
    refine ⟨hcs,?_⟩
    change actualAxisSquaredDistance c c < innerSq
    rw [actualAxisSquaredDistance_eq_norm_sub_sq c c hc]
    simpa using hi
  have hoff : ∀ᵐ z : Model 4, ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using original_axis_volume_zero
  apply normalLogEnergy_not_integrableOn_nhds c hc U (hU.mem_nhds hcU)
  apply h.congr
  filter_upwards [ae_restrict_mem hU.measurableSet,ae_restrict_of_ae hoff] with z hz hzn
  exact globalAxisFactor_normalDerivativeEnergy G nu C c hio z hz.1 hz.2 hzn

#print axioms fourCoordinates_measurePreserving
#print axioms normalLogEnergy_not_integrableOn_nhds
#print axioms original_axis_volume_zero
#print axioms globalAxisFactor_normalDerivativeEnergy_not_integrable
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisCoverEnergy

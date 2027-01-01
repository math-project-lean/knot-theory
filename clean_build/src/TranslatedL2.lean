import CurvatureBand
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalCoreLimit
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalBesselNorm
/-! Adapted from the recovered ActualTranslatedCurvatureLocalL2. The
measurable end field is now the actual E21 regular representative.
Only its scalar norm is used in the measure comparison. -/
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8192
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BesselPotentialSpace SchwartzMap BigOperators ENNReal
namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse NativeTranslatedCoverGradient
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalAEPullback ActualTranslatedNormalCoreLimit
open ActualEndTensorCoreLimit ActualWeakCurvatureFirstJet ActualNormalJetGraphEstimate
open ActualElectricKernelProjection ActualElectricHilbertTimeL2
open KnotHolonomy.ContractRevision20261030
open ActualWeakEndProductEnergy
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence (nativeTensorCoefficient)
open Grid

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hS hQ hsub hend ht in
/-- The existing pushforward bound restricts to every measurable region
containing the literal same translated off-axis image. -/
theorem actualTranslatedNormalBase_map_le_restrict_uniform :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (A : Set (ASDGeometry.Complement S.completion)), MeasurableSet A →
      (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val∈Q → nativeTranslatedCoverBase S side anchor c hc q₀ s z.val∈A) →
      (volume.restrict Q).map (nativeTranslatedCoverBase S side anchor c hc q₀ s) ≤
        L • S.measure.restrict A := by
  obtain ⟨L,hL,hmap⟩ := actualTranslatedNormalBase_map_le_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨L,hL,?_⟩
  intro c hc A hA himage
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  have hF := actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc
  have hae : ∀ᵐ z ∂volume.restrict Q, F z∈A := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    exact himage ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
      (S.atlas.charts s).chart z (hsub hz) hn⟩ hz
  have hs : ((volume.restrict Q).map F).restrict A=(volume.restrict Q).map F :=
    Measure.restrict_eq_self_of_ae_mem ((mem_ae_map_iff hF hA).mpr hae)
  have hb : ((volume.restrict Q).map F).restrict A ≤ (L • S.measure).restrict A :=
    Measure.restrict_mono_measure (hmap c hc) A
  rw [hs,Measure.restrict_smul] at hb
  exact hb

include hQ hsub hend ht in
/-- Rough actual curvature on the fixed normal compact patch is
controlled by its SAME metric coefficient on the physical image region.
Original completion is used only to discharge measurability internally. -/
theorem actualTranslatedCurvature_physical_restricted_L2_uniform :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
        (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
        (c : ℝ) (hc : 0 ≤ c) (A : Set (ASDGeometry.Complement S.completion)),
        MeasurableSet A →
        (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          z.val∈Q → nativeTranslatedCoverBase S side anchor c hc q₀ s z.val∈A) →
        eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s
          (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)) 2 (volume.restrict Q) ≤
          C*eLpNorm (actualWeakCurvatureNorm S hS u) 2 (S.measure.restrict A) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hpoint⟩ := actualTranslatedNormalTensor_new_coefficient_norm_bound S hS s Q hQ
  obtain ⟨L,hL,hmap⟩ := actualTranslatedNormalBase_map_le_restrict_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  let A₀ : NNReal := ⟨B^2,pow_nonneg hB.le _⟩
  let R : ℝ≥0∞ := L^(1/(2 : ℝ≥0∞)).toReal
  have hR : R < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hL.ne
  obtain ⟨C₀,hC₀,hphysical⟩ := originalPhysical_translatedNormal_compact_L2_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht 2 2
  refine ⟨(A₀ : ℝ≥0∞)*R,ENNReal.mul_lt_top (by simp) hR,?_⟩
  intro hAbelian u c hc A hA himage
  let T : CovariantTensor S.bundle 2 := fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap
  let F := nativeTranslatedCoverBase S side anchor c hc q₀ s
  let N := actualWeakCurvatureNorm S hS u
  have hf := (hphysical c hc (actualCurvatureSobolevTwo S hS hAbelian u) T
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u)).1
  have hN := (actualWeakCurvatureNorm_memLp_two S hS hAbelian u).restrict A
  have hineq : ∀ᵐ z ∂volume.restrict Q,
      ‖actualTranslatedNormalTensor S side anchor c hc q₀ s T z‖₊ ≤ A₀*‖(N ∘ F) z‖₊ := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    have hv : ‖(N ∘ F) z‖ = ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T (F z)‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul,coe_nnnorm,coe_nnnorm,hv]
    exact hpoint 2 side anchor c hc q₀ T zz hz (hend zz hz) (ht zz hz)
  have hb := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable hineq 2
  have hb' : eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s T) 2 (volume.restrict Q) ≤
      (A₀ : ℝ≥0∞)*eLpNorm (N ∘ F) 2 (volume.restrict Q) := by
    simpa only [ENNReal.smul_def,smul_eq_mul] using hb
  have hm := hN.aestronglyMeasurable.mono_ac
    (Measure.absolutelyContinuous_of_le_smul (hmap c hc A hA himage))
  rw [← eLpNorm_map_measure hm
    (actualTranslatedNormalBase_aemeasurable S side anchor q₀ s Q hQ hsub hend c hc)] at hb'
  have hNb : eLpNorm N 2 ((volume.restrict Q).map F) ≤
      R*eLpNorm N 2 (S.measure.restrict A) := by
    simpa only [R,ENNReal.smul_def,smul_eq_mul] using
      (eLpNorm_le_of_measure_le_smul (f := N) (p := 2) (hmap c hc A hA himage))
  exact hb'.trans ((mul_le_mul le_rfl hNb bot_le bot_le).trans_eq (mul_assoc _ _ _).symm)

include hQ hsub hend ht in
/-- Direct restricted normal-to-electric connector. The same E21
physical curvature norm contributes exactly the already proved factor 2. -/
theorem actualTranslatedCurvature_electric_band_L2_uniform (z0 : Circle) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
        (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
        (c : ℝ) (hc : 0 ≤ c) (J : Set Completion.PositiveTime), MeasurableSet J →
        (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
          z.val∈Q → nativeTranslatedCoverBase S side anchor c hc q₀ s z.val∈actualPhysicalEndTimeBand S side J) →
        eLpNorm (actualTranslatedNormalTensor S side anchor c hc q₀ s
          (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)) 2 (volume.restrict Q) ≤
          C*eLpNorm (actualNativeElectricSliceHilbert S hS u z0 side) 2
            (nativeEndTailTimeMeasure.restrict J) := by
  obtain ⟨C,hC,hbound⟩ := actualTranslatedCurvature_physical_restricted_L2_uniform S hS
    side anchor q₀ s Q hQ hsub hend ht
  refine ⟨C*2,ENNReal.mul_lt_top hC (by norm_num),?_⟩
  intro hAbelian u c hc J hJ himage
  have he := hbound hAbelian u c hc (actualPhysicalEndTimeBand S side J)
    (actualPhysicalEndTimeBand_measurable S side J hJ) himage
  rw [curvature_band S hS hAbelian u z0 side J hJ] at he
  simpa only [mul_assoc] using he


#print axioms actualTranslatedNormalBase_map_le_restrict_uniform
#print axioms actualTranslatedCurvature_physical_restricted_L2_uniform
#print axioms actualTranslatedCurvature_electric_band_L2_uniform
end Knot036.Bands
end

import KnotHolonomy.ContractRevision20261031.ActualClosedScalarEuclideanWeak

/-!
Local L2 of the actual scalar coordinate readouts is proved from the same
original L2 element. On each compact subset of the actual coordinate image,
the genuine metric density has a strictly positive lower bound. This
justifies the Lebesgue weak-partial and product-rule route without assuming
local regularity of the rough representative. The final Model3 conversion
is the existing volume-preserving continuous linear equivalence.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarLocalL2
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualClosedScalarEuclideanWeak

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem nativeCoordinateExtension_continuousOn (K : Representative) (z0 : Circle)
    (f : Complement K → V) (hf : Continuous f) :
    ContinuousOn (complementCoordinateExtension K z0 f) (complementCoordinateOpen K z0) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (fun x : complementCoordinateOpen K z0 => complementCoordinateExtension K z0 f x) =
      fun x => f ((complementCoordinateDiffeomorph K z0).symm x) := by
    funext x
    exact Subtype.val_injective.extend_apply _ _ x
  change Continuous (fun x : complementCoordinateOpen K z0 => complementCoordinateExtension K z0 f x)
  rw [he]
  exact hf.comp (complementCoordinateDiffeomorph K z0).symm.continuous

def realCoordinateDensity (K : Representative) (nu : ℝ) (z0 : Circle) : R3 → ℝ :=
  complementCoordinateExtension K z0 (nativeConeCoordinateDensity K nu z0)

theorem realCoordinateDensity_continuousOn (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z0 : Circle) :
    ContinuousOn (realCoordinateDensity K nu z0) (complementCoordinateOpen K z0) :=
  nativeCoordinateExtension_continuousOn K z0 _
    (nativeConeCoordinateDensity_contMDiff K hnu z0).continuous

theorem realCoordinateDensity_measurable (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z0 : Circle) : Measurable (realCoordinateDensity K nu z0) := by
  apply (MeasurableEmbedding.subtype_coe (complementCoordinateOpen K z0).isOpen.measurableSet).measurable_extend
  · exact ((nativeConeCoordinateDensity_contMDiff K hnu z0).continuous.comp
      (complementCoordinateDiffeomorph K z0).symm.continuous).measurable
  · exact measurable_const

theorem realCoordinateDensity_pos (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z0 : Circle) (x : R3) (hx : x ∈ complementCoordinateOpen K z0) :
    0 < realCoordinateDensity K nu z0 x := by
  let p := (complementCoordinateDiffeomorph K z0).symm ⟨x, hx⟩
  have hp : complementCoordinates K z0 p = x :=
    congrArg Subtype.val ((complementCoordinateDiffeomorph K z0).apply_symm_apply ⟨x, hx⟩)
  rw [← hp, realCoordinateDensity, complementCoordinateExtension_apply]
  exact nativeConeCoordinateDensity_pos K hnu z0 p

theorem realCoordinateDensity_ofReal (K : Representative) (nu : ℝ) (z0 : Circle) (x : R3) :
    ENNReal.ofReal (realCoordinateDensity K nu z0 x) =
      patchedConeCoordinateVolumeDensity K nu z0 x := by
  by_cases hx : x ∈ complementCoordinateOpen K z0
  · let p := (complementCoordinateDiffeomorph K z0).symm ⟨x, hx⟩
    have hp : complementCoordinates K z0 p = x :=
      congrArg Subtype.val ((complementCoordinateDiffeomorph K z0).apply_symm_apply ⟨x, hx⟩)
    rw [← hp, realCoordinateDensity, complementCoordinateExtension_apply,
      patchedConeCoordinateVolumeDensity_eq, complementCoordinateExtension_apply]
    exact ENNReal.ofReal_mul (chartDensity_pos _).le
  · rw [realCoordinateDensity, complementCoordinateExtension_zero K z0 _ hx,
      patchedConeCoordinateVolumeDensity, dif_neg hx, ENNReal.ofReal_zero]

/-- The actual positive metric density supplies every local coordinate
L2 claim; it is not an extra lower-bound assumption. -/
theorem nativeL2_coordinate_local (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (f : Complement K → V) (hf : MemLp f 2 (patchedConeMeasure K nu))
    (C : Set R3) (hC : IsCompact C) (hCU : C ⊆ complementCoordinateOpen K z0) :
    MemLp (complementCoordinateExtension K z0 f) 2 (volume.restrict C) := by
  have hm : MemLp (complementCoordinateExtension K z0 f) 2
      (Measure.map (complementCoordinates K z0) (patchedConeMeasure K nu)) := by
    apply (complementCoordinates_measurableEmbedding K z0).memLp_map_measure_iff.mpr
    simpa only [Function.comp_def, complementCoordinateExtension_apply] using hf
  rw [patchedConeMeasure_map_coordinates] at hm
  have hd : patchedConeCoordinateVolumeDensity K nu z0 =
      fun x => ENNReal.ofReal (realCoordinateDensity K nu z0 x) :=
    funext (fun x => (realCoordinateDensity_ofReal K nu z0 x).symm)
  rw [hd] at hm
  obtain ⟨epsilon, hepsilon, hbound⟩ := hC.exists_forall_le'
    ((realCoordinateDensity_continuousOn K hnu z0).mono hCU)
    (fun x hx => realCoordinateDensity_pos K hnu z0 x (hCU hx))
  have hmeas := (realCoordinateDensity_measurable K hnu z0).ennreal_ofReal
  have hpoint : ∀ᵐ x ∂volume.restrict C,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal epsilon⁻¹ * ENNReal.ofReal (realCoordinateDensity K nu z0 x) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    have he : (1 : ℝ) ≤ epsilon⁻¹ * realCoordinateDensity K nu z0 x := by
      calc
        (1 : ℝ) = epsilon⁻¹ * epsilon := (inv_mul_cancel₀ hepsilon.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbound x hx) (inv_pos.mpr hepsilon).le
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hepsilon).le]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
  have hmeasure : (volume : Measure R3).restrict C ≤
      ENNReal.ofReal epsilon⁻¹ •
        ((volume : Measure R3).withDensity
          (fun x => ENNReal.ofReal (realCoordinateDensity K nu z0 x))).restrict C := by
    rw [restrict_withDensity hC.measurableSet]
    calc
      _ = (volume.restrict C).withDensity (fun _ => (1 : ℝ≥0∞)) :=
        (withDensity_one (μ := volume.restrict C)).symm
      _ ≤ (volume.restrict C).withDensity (fun x =>
          ENNReal.ofReal epsilon⁻¹ * ENNReal.ofReal (realCoordinateDensity K nu z0 x)) :=
        withDensity_mono hpoint
      _ = _ := withDensity_smul (ENNReal.ofReal epsilon⁻¹) hmeas
  exact (hm.restrict C).of_measure_le_smul ENNReal.ofReal_ne_top hmeasure

/-- The original Euclidean model is entered through the exact existing
volume-preserving coordinate equivalence, with no change of norm claimed. -/
theorem nativeL2_model3_local (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (f : Complement K → ℝ) (hf : MemLp f 2 (patchedConeMeasure K nu)) :
    LocallyL2 (SphereChart.euclideanCoordinates.symm ⁻¹' (complementCoordinateOpen K z0))
      (fun x => complementCoordinateExtension K z0 f (SphereChart.euclideanCoordinates.symm x)) := by
  intro C hC hCU
  let P : Set R3 := SphereChart.euclideanCoordinates.symm '' C
  have hP : IsCompact P := hC.image SphereChart.euclideanCoordinates.symm.continuous
  have hPU : P ⊆ complementCoordinateOpen K z0 := by
    rintro x ⟨y, hy, rfl⟩
    exact hCU hy
  have hLp := nativeL2_coordinate_local K hnu z0 f hf P hP hPU
  have hp := sourceEuclideanCoordinates_symm_measurePreserving.restrict_preimage hP.measurableSet
  have hh := hLp.comp_measurePreserving hp
  have he : SphereChart.euclideanCoordinates.symm ⁻¹' P = C :=
    Set.preimage_image_eq _ SphereChart.euclideanCoordinates.symm.injective
  simpa only [he, Function.comp_def] using hh

theorem actual_scalar_readout_model3_local (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (eta : FixedCone.H K nu) (X : HilbertSU2) :
    LocallyL2 (SphereChart.euclideanCoordinates.symm ⁻¹' (complementCoordinateOpen K z0))
      (fun x => scalarCoordinateReadout K z0 eta X (SphereChart.euclideanCoordinates.symm x)) := by
  let P : RealForm →L[ℝ] HilbertSU2 := PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0
  have hetaLp : MemLp (fun p : Complement K => eta p) 2 (patchedConeMeasure K nu) :=
    Lp.memLp eta
  have hzero : MemLp (fun p : Complement K => eta p 0) 2 (patchedConeMeasure K nu) :=
    P.comp_memLp' hetaLp
  have hscalar : MemLp (fun p : Complement K => inner ℝ (eta p 0) X) 2
      (patchedConeMeasure K nu) := hzero.inner_const (𝕜 := ℝ) X
  exact nativeL2_model3_local K hnu z0 (fun p => inner ℝ (eta p 0) X) hscalar

#print axioms nativeL2_coordinate_local
#print axioms nativeL2_model3_local
#print axioms actual_scalar_readout_model3_local

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarLocalL2

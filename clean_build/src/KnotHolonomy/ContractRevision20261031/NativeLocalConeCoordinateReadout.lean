import KnotHolonomy.ContractRevision20261031.ActualClosedScalarModelWeak

/-!
The necessary local C0/AE direction from the ORIGINAL cone field to the
same ordinary Model3 readouts. The finite original coframe is kept, and
the reverse AE transport uses the actual strictly positive sqrt(det g)
on the original coordinate image. No regularity outside that image or
unproved measure equivalence is inserted.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold Topology
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261031.NativeLocalConeCoordinateReadout
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualClosedScalarEuclideanWeak ActualClosedScalarModelWeak

def nativeConeModelCoordinates (K : Representative) (z0 : Circle) (p : Complement K) : Model 3 :=
  SphereChart.euclideanCoordinates (complementCoordinates K z0 p)

theorem nativeConeModelCoordinates_isOpenEmbedding (K : Representative) (z0 : Circle) :
    IsOpenEmbedding (nativeConeModelCoordinates K z0) := by
  have hcoord : IsOpenEmbedding (complementCoordinates K z0) :=
    (complementCoordinateOpen K z0).isOpen.isOpenEmbedding_subtypeVal.comp
      (complementCoordinateDiffeomorph K z0).toHomeomorph.isOpenEmbedding
  exact SphereChart.euclideanCoordinates.toHomeomorph.isOpenEmbedding.comp hcoord

def nativeConeModelScalarReadout (K : Representative) (z0 : Circle)
    (f : Complement K → ℝ) (x : Model 3) : ℝ :=
  complementCoordinateExtension K z0 f (SphereChart.euclideanCoordinates.symm x)

theorem nativeConeModelScalarReadout_apply (K : Representative) (z0 : Circle)
    (f : Complement K → ℝ) (p : Complement K) :
    nativeConeModelScalarReadout K z0 f (nativeConeModelCoordinates K z0 p) = f p := by
  simp only [nativeConeModelScalarReadout,nativeConeModelCoordinates,
    ContinuousLinearEquiv.symm_apply_apply,complementCoordinateExtension_apply]

theorem nativeConeModelScalarReadout_continuousOn (K : Representative) (z0 : Circle)
    (W : Set (Complement K)) (hW : IsOpen W) (f : Complement K → ℝ)
    (hf : ContinuousOn f W) :
    ContinuousOn (nativeConeModelScalarReadout K z0 f) (nativeConeModelCoordinates K z0 '' W) := by
  rintro x ⟨p,hp,rfl⟩
  have he : nativeConeModelScalarReadout K z0 f ∘ nativeConeModelCoordinates K z0 = f :=
    funext (nativeConeModelScalarReadout_apply K z0 f)
  have hc : ContinuousAt (nativeConeModelScalarReadout K z0 f ∘ nativeConeModelCoordinates K z0) p := by
    rw [he]
    exact (hf p hp).continuousAt (hW.mem_nhds hp)
  exact ((nativeConeModelCoordinates_isOpenEmbedding K z0).continuousAt_iff.mp hc).continuousWithinAt

theorem nativeConeModelScalarReadout_ae (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (W : Set (Complement K)) (hW : IsOpen W)
    (f g : Complement K → ℝ) (hae : f =ᵐ[(patchedConeMeasure K nu).restrict W] g) :
    nativeConeModelScalarReadout K z0 f =ᵐ[volume.restrict (nativeConeModelCoordinates K z0 '' W)]
      nativeConeModelScalarReadout K z0 g := by
  let C := complementCoordinates K z0
  have hC := complementCoordinates_measurableEmbedding K z0
  have hn : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ W → f p = g p := ae_imp_of_ae_restrict hae
  have hpush : ∀ᵐ x ∂Measure.map C (patchedConeMeasure K nu), x ∈ C '' W →
      complementCoordinateExtension K z0 f x = complementCoordinateExtension K z0 g x := by
    apply hC.ae_map_iff.mpr
    filter_upwards [hn] with p hp hx
    obtain ⟨q,hq,hqp⟩ := hx
    have he : q = p := hC.injective hqp
    subst q
    simpa only [C,complementCoordinateExtension_apply] using hp hq
  change ∀ᵐ x ∂Measure.map (complementCoordinates K z0) (patchedConeMeasure K nu),
    x ∈ C '' W → complementCoordinateExtension K z0 f x =
      complementCoordinateExtension K z0 g x at hpush
  rw [patchedConeMeasure_map_coordinates] at hpush
  have hd := (ae_withDensity_iff (patchedConeCoordinateVolumeDensity_measurable K nu z0)).mp hpush
  have hpos (p : Complement K) : patchedConeCoordinateVolumeDensity K nu z0 (C p) ≠ 0 := by
    rw [patchedConeCoordinateVolumeDensity_eq,complementCoordinateExtension_apply]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (chartDensity_pos (C p))).ne'
      (ENNReal.ofReal_pos.mpr (patchedConeVolumeRatio_pos K hnu z0 p)).ne'
  have hcoord : ∀ᵐ x : R3, x ∈ C '' W →
      complementCoordinateExtension K z0 f x = complementCoordinateExtension K z0 g x := by
    filter_upwards [hd] with x hx hxu
    obtain ⟨p,hp,rfl⟩ := hxu
    exact hx (hpos p) ⟨p,hp,rfl⟩
  have hmodel := sourceEuclideanCoordinates_symm_measurePreserving.quasiMeasurePreserving.ae hcoord
  have hU := (nativeConeModelCoordinates_isOpenEmbedding K z0).isOpenMap W hW
  rw [Filter.EventuallyEq,ae_restrict_iff' hU.measurableSet]
  filter_upwards [hmodel] with x hx hxU
  obtain ⟨p,hp,rfl⟩ := hxU
  apply hx
  change SphereChart.euclideanCoordinates.symm
    (SphereChart.euclideanCoordinates (complementCoordinates K z0 p)) ∈ C '' W
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨p,hp,rfl⟩

theorem nativeContinuousCoframeReadout (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z0 : Circle) (W : Set (Complement K)) (g : Complement K → RealForm)
    (hg : ContinuousOn g W) (v : R3) (X : HilbertSU2) :
    ContinuousOn (fun p => inner ℝ
      ((fiberReconstruct K nu z0 p (g p)).2 (complementCoordinateFrame K z0 p v)) X) W := by
  have he : ContinuousOn (fun p =>
      (fiberReconstruct K nu z0 p (g p)).2 (complementCoordinateFrame K z0 p v)) W := by
    simp only [fiberReconstruct,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
    apply continuousOn_finsetSum
    intro i hi
    have hc := ((patchedConeCoframe_contMDiff K hnu z0 i).comp
      (complementCoordinateFrame_contMDiff K z0 v)).continuous
    exact hc.continuousOn.smul
      ((PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) i.succ :
        RealForm →L[ℝ] HilbertSU2).continuous.comp_continuousOn hg)
  exact he.inner continuousOn_const

#print axioms nativeConeModelCoordinates_isOpenEmbedding
#print axioms nativeConeModelScalarReadout_apply
#print axioms nativeConeModelScalarReadout_continuousOn
#print axioms nativeConeModelScalarReadout_ae
#print axioms nativeContinuousCoframeReadout
end KnotHolonomy.ContractRevision20261031.NativeLocalConeCoordinateReadout
end

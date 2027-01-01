import P053OutgoingFixedSheetGeometry

/-! The actual outgoing fixed original sheet supplies the off-axis
isometry on the whole puncture. Precomposition with its original initial
frame puts it in the common adjoint model. The full native extension,
inverse smoothness and all four connection directions follow from the
actual GG16 supplier, with no requested frame or PDE assumption. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryActualNormalIsometry
open Geometry.GG13 Geometry.GG13CoverNative Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P037SameWitness P053OriginalDeepEnd
open KnotHolonomy.P002I02
open _root_.P053.ParallelMetricExtension4D

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (L : FullLift S.completion (S.atlas.charts c).chart true n b)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)

#check "P053OutgoingDeepEndAxisExtension_ACTUAL_FIXED_SHEET_BEGIN"
include pos in
theorem actual_fixed_sheet_axis_extension
    (a : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (haxis : normalProjection a = 0)
    (ha : a ∈ fixedSheetNativeDomain x d n R cap S c b L) :
    ∃ r : ℝ, ∃ hr : 0 < r,
    ∃ hsub : box canonicalSplit a r ⊆ fixedSheetNativeDomain x d n R cap S c b L,
    ∃ p : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime,
    ∃ H : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      (∀ z (hz : z ∈ box canonicalSplit a r)
        (hoff : z ∈ OffAxisSource n (S.atlas.charts c).chart),
        ((p z).1.val,(p z).2) =
          fixedSheetNativeParameter x d n R cap a₀ S c b L ⟨z,hsub hz⟩) ∧
      (∀ v z (hz : z ∈ box canonicalSplit a r)
        (hoff : z ∈ OffAxisSource n (S.atlas.charts c).chart),
        HEq (((S.atlas.charts c).fiberIsometry ⟨z,hoff⟩).symm (H z v))
          (outgoingFibre x d n S hn anchor w hS hAb (p z).1 (p z).2
            (initialFrame S hS hAb anchor v))) ∧
      (∀ v z, z ∈ box canonicalSplit a r → ∀ e,
        fderiv ℝ (fun y => H y v) z e +
          actualReferenceCoverCoefficients S hS c z e (H z v) = 0) := by
  let V := fixedSheetNativeDomain x d n R cap S c b L
  have hVU : (V : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ⊆ uniformizingSource S.completion n (S.atlas.charts c).chart :=
    fun z hz => L.target_uniform hz.1
  have hstrict : a ∈ actualStrictTail S c := by
    refine ⟨hVU ha,?_⟩
    change 1 < actualAttachedTime d.disk
      (uniformizingMap S.completion n (S.atlas.charts c).chart a)
    rw [fixedSheetNativeParameter_physical x d n R cap a₀ S c b L ⟨a,ha⟩,
      actualAttachedTime_openEnd_all]
    exact fixedSheetNativeParameter_time x d n R cap a₀ S c b L ⟨a,ha⟩
  obtain ⟨z₀,hz₀⟩ := fixedSheetNativePuncture_nonempty x d n R cap S c b L a ha
  obtain ⟨γ,hoff,p,J,hγ,hparam,hpoint,hread,hJs,hJp⟩ :=
    fixed_sheet_whole_punctured_frame x d n hn R cap a₀ S c b L anchor w hS hAb pos z₀ hz₀
  let G : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
    fun z => (initialFrame S hS hAb anchor).trans (J z)
  have hGs : ContDiffOn ℝ ∞
      (fun z => (G z).toContinuousLinearEquiv.toContinuousLinearMap)
      ((V : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ∩ OffAxisSource n (S.atlas.charts c).chart) := by
    change ContDiffOn ℝ ∞
      (fun z => (J z).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap) _
    exact hJs.clm_comp contDiffOn_const
  have hGp (v : AdjointModel) (z)
      (hz : z ∈ (V : Set (_root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) ∩ OffAxisSource n (S.atlas.charts c).chart) (e : _root_.KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :
      fderiv ℝ (fun y => G y v) z e +
        actualReferenceCoverCoefficients S hS c z e (G z v) = 0 :=
    hJp (initialFrame S hS hAb anchor v) z hz e
  obtain ⟨r,hr,hsub,H,hs,hsi,hH,hHp⟩ :=
    P053OriginalNativeParallel.local_parallel_isometry_extension S hS hAb c a hstrict haxis
      V V.isOpen ha hVU G hGs hGp
  refine ⟨r,hr,hsub,p,H,hs,hsi,?_,?_,hHp⟩
  · intro z hz hoffz
    exact hparam z ⟨hsub hz,hoffz⟩
  · intro v z hz hoffz
    have he := hread (initialFrame S hS hAb anchor v) z
    have hγz : γ z = z := hγ z ⟨hsub hz,hoffz⟩
    have hzsub : (⟨γ z,hoff z⟩ : OffAxisSource n (S.atlas.charts c).chart) =
        ⟨z,hoffz⟩ := Subtype.ext hγz
    have hcast (p q : OffAxisSource n (S.atlas.charts c).chart) (hpq : p = q)
        (u : AdjointModel) :
        HEq (((S.atlas.charts c).fiberIsometry p).symm u)
          (((S.atlas.charts c).fiberIsometry q).symm u) := by
      cases hpq
      rfl
    rw [hH z hz hoffz]
    exact (hcast _ _ hzsub (J z (initialFrame S hS hAb anchor v))).symm.trans he

#print axioms actual_fixed_sheet_axis_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

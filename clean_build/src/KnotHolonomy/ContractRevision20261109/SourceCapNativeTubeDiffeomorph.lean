import KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothNormalTube
import KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube
import KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel

/-!
Smoothness of the SAME positive/native normal tube. All open-submanifold
carriers below are literally the previously constructed source and image
sets with their original subtype topologies. The forward and inverse are
the old tube maps, not newly postulated collar identifications.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapInteriorLocalDiffeomorph
open SourceActualCapOpenNormalTube SourceActualCapPositiveNormalCoordinates
open SourceActualCapSmoothNormalTube SourceActualBallSmoothAtlas
open SourceActualCapLocalNativeTube SourceActualCapContractibleCharts SourceCapHalfspaceModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capSmoothPositiveSource : TopologicalSpace.Opens (CapNormalSource x) :=
  ⟨capPositiveOpenNormalDomain x d,capPositiveOpenNormalDomain_isOpen x d⟩

def capSmoothNativeSource : TopologicalSpace.Opens (CapSurface x × E2) :=
  ⟨capNativeNormalDomain x d,capNativeNormalDomain_isOpen x d⟩

instance capNativeNormalDomain_chartedSpace :
    ChartedSpace NativeCapHalfspace (capNativeNormalDomain x d) :=
  inferInstanceAs (ChartedSpace NativeCapHalfspace (capSmoothNativeSource x d))

def capPositiveDomainDiffeomorph :
    Diffeomorph CapNormalModel CapNormalModel
      (capSmoothPositiveSource x d) (capSmoothNormalSource x d) ∞ where
  toEquiv := (capPositiveOpenDomainHomeomorph x d).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalSource x d) _).mp
    exact (capPositiveNormalDiffeomorph x d).contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothPositiveSource x d) _).mp
    exact (capPositiveNormalDiffeomorph x d).symm.contMDiff.comp contMDiff_subtype_val

def capNativePairDomainDiffeomorph :
    Diffeomorph NativeCapProductModel CapNormalModel
      (capSmoothNativeSource x d) (capSmoothPositiveSource x d) ∞ where
  toEquiv := (capNativeNormalDomainHomeomorph x d).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothPositiveSource x d) _).mp
    exact (contMDiff_fst.prodMk
      (nativeNormalPair.contDiff.contMDiff.comp contMDiff_snd)).comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothNativeSource x d) _).mp
    exact (contMDiff_fst.prodMk
      (nativeNormalPair.symm.contDiff.contMDiff.comp contMDiff_snd)).comp contMDiff_subtype_val

def capNativeTubeDiffeomorph :
    Diffeomorph NativeCapProductModel (𝓡∂ 4)
      (capSmoothNativeSource x d) (capSmoothNormalImage x d) ∞ :=
  ((capNativePairDomainDiffeomorph x d).trans (capPositiveDomainDiffeomorph x d)).trans
    (capSmoothNormalDiffeomorph x d)

theorem capNativeTubeDiffeomorph_actual (q : capSmoothNativeSource x d) :
    (capNativeTubeDiffeomorph x d q).val=capNativeNormalForward x d q := rfl

def capSmoothSurfaceOpen (p : CapSurface x) : TopologicalSpace.Opens (CapSurface x) :=
  ⟨capContractibleChart x d p,capContractibleChart_isOpen x d p⟩

def capSmoothNormalDisk : TopologicalSpace.Opens E2 :=
  ⟨Metric.ball 0 (capLocalNativeRadius x d),Metric.isOpen_ball⟩

instance capContractibleChart_chartedSpace (p : CapSurface x) :
    ChartedSpace (EuclideanHalfSpace 2) (capContractibleChart x d p) :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (capSmoothSurfaceOpen x d p))

instance capNativeDisk_chartedSpace :
    ChartedSpace E2 (Metric.ball (0 : E2) (capLocalNativeRadius x d)) :=
  inferInstanceAs (ChartedSpace E2 (capSmoothNormalDisk x d))

instance capContractibleChart_isManifold (p : CapSurface x) :
    IsManifold boundaryModel ∞ (capContractibleChart x d p) :=
  inferInstanceAs (IsManifold boundaryModel ∞ (capSmoothSurfaceOpen x d p))

instance capNativeDisk_isManifold :
    IsManifold 𝓘(ℝ,E2) ∞ (Metric.ball (0 : E2) (capLocalNativeRadius x d)) :=
  inferInstanceAs (IsManifold 𝓘(ℝ,E2) ∞ (capSmoothNormalDisk x d))

abbrev CapSmoothFullDomain (p : CapSurface x) :=
  capSmoothSurfaceOpen x d p × capSmoothNormalDisk x d

theorem capLocalNativeParameter_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (capLocalNativeParameter x d p : CapSmoothFullDomain x d p → capSmoothNativeSource x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capSmoothNativeSource x d) _).mp
  exact ((contMDiff_subtype_val (U := capSmoothSurfaceOpen x d p)).comp contMDiff_fst).prodMk
    ((contMDiff_subtype_val (U := capSmoothNormalDisk x d)).comp contMDiff_snd)

theorem capLocalNativeTube_smooth (p : CapSurface x) :
    ContMDiff NativeCapProductModel (𝓡∂ 4) ∞
      (capLocalNativeTube x d p : CapSmoothFullDomain x d p → ClosedBall4) :=
  contMDiff_subtype_val.comp ((capNativeTubeDiffeomorph x d).contMDiff.comp
    (capLocalNativeParameter_smooth x d p))

def capSmoothLocalTubeImage (p : CapSurface x) : TopologicalSpace.Opens ClosedBall4 :=
  ⟨range (capLocalNativeTube x d p),(capLocalNativeTube_isOpenEmbedding x d p).isOpen_range⟩

def capSmoothLocalTubeHomeomorph (p : CapSurface x) :
    CapSmoothFullDomain x d p ≃ₜ capSmoothLocalTubeImage x d p :=
  (capLocalNativeTube_isOpenEmbedding x d p).isEmbedding.toHomeomorph

def capLocalTubeToGlobalImage (p : CapSurface x) (y : capSmoothLocalTubeImage x d p) :
    capSmoothNormalImage x d :=
  ⟨y.val,by
    obtain ⟨a,ha⟩ := y.property
    rw [←ha]
    exact (capNativeTubeDiffeomorph x d (capLocalNativeParameter x d p a)).property⟩

theorem capLocalTubeToGlobalImage_smooth (p : CapSurface x) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capLocalTubeToGlobalImage x d p) := by
  apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalImage x d) _).mp
  exact contMDiff_subtype_val

theorem capSmoothLocalTube_inverse_value (p : CapSurface x) (y : capSmoothLocalTubeImage x d p) :
    (((capSmoothLocalTubeHomeomorph x d p).symm y).1.val,
      ((capSmoothLocalTubeHomeomorph x d p).symm y).2.val)=
      ((capNativeTubeDiffeomorph x d).symm (capLocalTubeToGlobalImage x d p y)).val := by
  have hf : capLocalNativeTube x d p ((capSmoothLocalTubeHomeomorph x d p).symm y)=y.val :=
    congrArg Subtype.val ((capSmoothLocalTubeHomeomorph x d p).apply_symm_apply y)
  have he : capNativeTubeDiffeomorph x d
      (capLocalNativeParameter x d p ((capSmoothLocalTubeHomeomorph x d p).symm y))=
      capLocalTubeToGlobalImage x d p y := Subtype.ext hf
  have hi := congrArg (capNativeTubeDiffeomorph x d).symm he
  rw [Diffeomorph.symm_apply_apply] at hi
  exact congrArg Subtype.val hi

theorem capSmoothLocalTube_inverse_smooth (p : CapSurface x) :
    ContMDiff (𝓡∂ 4) NativeCapProductModel ∞ (capSmoothLocalTubeHomeomorph x d p).symm := by
  have hv : ContMDiff (𝓡∂ 4) NativeCapProductModel ∞
      (fun y : capSmoothLocalTubeImage x d p =>
        (((capSmoothLocalTubeHomeomorph x d p).symm y).1.val,
          ((capSmoothLocalTubeHomeomorph x d p).symm y).2.val)) := by
    have h := contMDiff_subtype_val.comp ((capNativeTubeDiffeomorph x d).symm.contMDiff.comp
      (capLocalTubeToGlobalImage_smooth x d p))
    exact h.congr (fun y => capSmoothLocalTube_inverse_value x d p y)
  apply ContMDiff.prodMk
  · apply (ContMDiff.subtypeVal_comp_iff (capSmoothSurfaceOpen x d p) _).mp
    exact contMDiff_fst.comp hv
  · apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalDisk x d) _).mp
    exact contMDiff_snd.comp hv

def capLocalNativeTubeDiffeomorph (p : CapSurface x) :
    Diffeomorph NativeCapProductModel (𝓡∂ 4)
      (CapSmoothFullDomain x d p) (capSmoothLocalTubeImage x d p) ∞ where
  toEquiv := (capSmoothLocalTubeHomeomorph x d p).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (capSmoothLocalTubeImage x d p) _).mp
    (capLocalNativeTube_smooth x d p)
  contMDiff_invFun := capSmoothLocalTube_inverse_smooth x d p

#print axioms capNativeTubeDiffeomorph
#print axioms capSmoothLocalTube_inverse_smooth
#print axioms capLocalNativeTubeDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceCapNativeTubeDiffeomorph

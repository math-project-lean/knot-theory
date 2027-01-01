import KnotHolonomy.ContractRevision20261109.SourceActualCapOpenNormalTube
import KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothBoundaryInverse

/-!
The original open normal tube is a genuine diffeomorphism onto its SAME
open image in the original closed ball. The inverse is supplied locally
by the proved interior inverse charts or the actual prescribed relative
boundary tube. Its smoothness is not assumed from a homeomorphism.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothNormalTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapRelativeNormalMap
open SourceActualCapInteriorLocalDiffeomorph SourceActualCapBoundaryRelativeTube
open SourceActualCapOpenNormalTube SourceActualCapSmoothBoundaryInverse
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capSmoothNormalSource : TopologicalSpace.Opens (CapNormalSource x) :=
  ⟨capOpenNormalDomain x d,capOpenNormalDomain_isOpen x d⟩

def capSmoothNormalImage : TopologicalSpace.Opens ClosedBall4 :=
  ⟨capOpenNormalImage x d,capOpenNormalImage_isOpen x d⟩

def capSmoothNormalHomeomorph : capSmoothNormalSource x d ≃ₜ capSmoothNormalImage x d :=
  capOpenNormalHomeomorph x d

def capSmoothNormalInverse (y : capSmoothNormalImage x d) : CapNormalSource x :=
  ((capSmoothNormalHomeomorph x d).symm y).val

theorem capSmoothNormalInverse_continuous : Continuous (capSmoothNormalInverse x d) :=
  continuous_subtype_val.comp (capSmoothNormalHomeomorph x d).symm.continuous

theorem capSmoothNormalInverse_value (y : capSmoothNormalImage x d) :
    capRelativeNormalFunction x d (capSmoothNormalInverse x d y)=y.val.val :=
  congrArg (fun z : capSmoothNormalImage x d => z.val.val)
    ((capSmoothNormalHomeomorph x d).apply_symm_apply y)

theorem capSmoothNormalInverse_smooth :
    ContMDiff (𝓡∂ 4) CapNormalModel ∞ (capSmoothNormalInverse x d) := by
  intro y
  let q := capSmoothNormalInverse x d y
  have hq : q∈capOpenNormalDomain x d := ((capSmoothNormalHomeomorph x d).symm y).property
  have hyval : capRelativeNormalFunction x d q=y.val.val := capSmoothNormalInverse_value x d y
  have hincl : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞
      (Subtype.val : capSmoothNormalImage x d → ClosedBall4) y :=
    contMDiff_subtype_val.contMDiffAt
  rcases hq.1 with hi|hb
  · rcases hi.1 with ⟨e,he,heq⟩
    have hye : e q=y.val.val := (heq he).symm.trans hyval
    have hyt : y.val.val∈e.target := by
      rw [←hye]
      exact e.map_source he
    have hs := (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hyt)).comp y
      (actualBallSubtype_contMDiff.contMDiffAt.comp y hincl)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(capSmoothNormalInverse_continuous x d).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he)] with z hz
    change capSmoothNormalInverse x d z=e.symm z.val.val
    rw [←capSmoothNormalInverse_value x d z,heq hz]
    exact (e.left_inv hz).symm
  · have hf : capBoundaryTubeForward x d ⟨q,hb⟩=y.val := Subtype.ext hyval
    have hyb : y.val∈capBoundaryRelativeRange x d := by
      rw [←hf]
      exact capBoundaryTubeForward_mem x d ⟨q,hb⟩
    have hs := (capBoundaryTubeInverse_smoothAt x d y.val hyb).comp y hincl
    apply hs.congr_of_eventuallyEq
    filter_upwards [(capSmoothNormalInverse_continuous x d).continuousAt.preimage_mem_nhds
      ((capBoundaryTubeDomain_isOpen x d).mem_nhds hb)] with z hz
    change capSmoothNormalInverse x d z=capBoundaryTubeInverse x d z.val
    have hfz : capBoundaryTubeForward x d ⟨capSmoothNormalInverse x d z,hz⟩=z.val :=
      Subtype.ext (capSmoothNormalInverse_value x d z)
    have hl := capBoundaryTubeInverse_left x d ⟨capSmoothNormalInverse x d z,hz⟩
    rw [hfz] at hl
    exact hl.symm

def capSmoothNormalDiffeomorph :
    Diffeomorph CapNormalModel (𝓡∂ 4)
      (capSmoothNormalSource x d) (capSmoothNormalImage x d) ∞ where
  toEquiv := (capSmoothNormalHomeomorph x d).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalImage x d) _).mp
    apply (actualBall_contMDiff_iff_ambient CapNormalModel _).mpr
    exact (capRelativeNormalMap_smooth x d).comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (capSmoothNormalSource x d) _).mp
    exact capSmoothNormalInverse_smooth x d

theorem capSmoothNormalDiffeomorph_actual (q : capSmoothNormalSource x d) :
    ((capSmoothNormalDiffeomorph x d q).val : E4)=capRelativeNormalFunction x d q.val := rfl

theorem capSmoothNormalDiffeomorph_inverse_actual (y : capSmoothNormalImage x d) :
    ((capSmoothNormalDiffeomorph x d).symm y).val=
      ((capOpenNormalHomeomorph x d).symm y).val := rfl

#print axioms capSmoothNormalInverse_smooth
#print axioms capSmoothNormalDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceActualCapSmoothNormalTube

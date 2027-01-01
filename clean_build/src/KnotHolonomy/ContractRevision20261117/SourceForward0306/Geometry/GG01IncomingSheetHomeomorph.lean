import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingRadialComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingRadialHomeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def nativeRootChart (n : ℕ) (hn : 0<n) : E2 ≃ₜ ℂ :=
  (incomingRadialHomeomorph (n:ℝ)⁻¹ (inv_pos.mpr (by exact_mod_cast hn))).trans
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toHomeomorph

theorem nativeRootChart_apply (n : ℕ) (hn : 0<n) (v : E2) :
    nativeRootChart n hn v = incomingRootCoordinate n v := by
  change normalComplexCLM ((‖v‖ ^ (n:ℝ)⁻¹) • radialUnit v) = _
  rw [map_smul]
  rfl

instance incomingNativeSeamTopology (n : ℕ) : TopologicalSpace (IncomingNativeFilledSeam x d n) := by
  unfold IncomingNativeFilledSeam
  infer_instance

instance incomingFrameRootTopology (n : ℕ) : TopologicalSpace (IncomingFrameRootSeam x d n) := by
  unfold IncomingFrameRootSeam
  infer_instance

def incomingFrameRootToNative (n : ℕ) (hn : 0<n) (z : IncomingFrameRootSeam x d n) :
    IncomingNativeFilledSeam x d n := by
  refine ⟨(z.val.1,(nativeRootChart n hn).symm z.val.2),?_⟩
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (coverMap n ((nativeRootChart n hn).symm z.val.2)) =
    normalComplexCLM (unknotNormalReadout (incomingAttachmentCapPoint x d z.val.1).val)
  rw [←incomingRootCoordinate_pow n hn,←nativeRootChart_apply n hn,Homeomorph.apply_symm_apply]
  exact z.property

def incomingFilledSheetHomeomorph (n : ℕ) (hn : 0<n) :
    IncomingNativeFilledSeam x d n ≃ₜ IncomingFrameRootSeam x d n where
  toFun := incomingNativeToFrameRoot x d n hn
  invFun := incomingFrameRootToNative x d n hn
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact (congrArg (nativeRootChart n hn).symm (nativeRootChart_apply n hn z.val.2).symm).trans
      ((nativeRootChart n hn).symm_apply_apply z.val.2)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact (nativeRootChart_apply n hn _).symm.trans ((nativeRootChart n hn).apply_symm_apply z.val.2)
  continuous_toFun := by
    have hc : Continuous (incomingRootCoordinate n) := by
      rw [show incomingRootCoordinate n = (nativeRootChart n hn : E2 → ℂ) from
        funext fun v => (nativeRootChart_apply n hn v).symm]
      exact (nativeRootChart n hn).continuous
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (hc.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      ((nativeRootChart n hn).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem incomingSheetHomeomorph_deck_readback (n : ℕ) (hn : 0<n) (a : ℂ) (ha : ‖a‖=1)
    (z z' : IncomingNativeFilledSeam x d n) (hdeck : z'.val.2=nativeNormalRotation a z.val.2) :
    (incomingFilledSheetHomeomorph x d n hn z').val.2 =
      a*(incomingFilledSheetHomeomorph x d n hn z).val.2 := by
  change incomingRootCoordinate n z'.val.2 = a*incomingRootCoordinate n z.val.2
  rw [hdeck,incomingRootCoordinate_rotation n a ha]
def incomingNativeRootAction (n : ℕ) (a : ℂ) (ha : ‖a‖=1) (hpow : a^n=1)
    (z : IncomingNativeFilledSeam x d n) : IncomingNativeFilledSeam x d n :=
  ⟨(z.val.1,nativeNormalRotation a z.val.2),by
    change coverMap n (nativeNormalRotation a z.val.2) = _
    rw [actualAngleCover_native_rotation n a ha,hpow,nativeNormalRotation_one,z.property]⟩

theorem incomingFilledSheetHomeomorph_deck (n : ℕ) (hn : 0<n) (a : ℂ) (ha : ‖a‖=1)
    (hpow : a^n=1) (z : IncomingNativeFilledSeam x d n) :
    (incomingFilledSheetHomeomorph x d n hn (incomingNativeRootAction x d n a ha hpow z)).val =
      (z.val.1,a*(incomingFilledSheetHomeomorph x d n hn z).val.2) :=
  Prod.ext rfl (incomingRootCoordinate_rotation n a ha z.val.2)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingFilledSheetHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingSheetHomeomorph_deck_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingFilledSheetHomeomorph_deck

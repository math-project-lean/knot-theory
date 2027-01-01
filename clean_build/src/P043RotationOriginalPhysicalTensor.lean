import P043RotationOrdinaryDescent
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The actual physical one-form obtained from the full compact SOURCE.
The frame is the once-chosen original frame and every tangent slot is
the true manifold tangent.  No chart extension is postulated here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalPhysicalTensor
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P037OriginalSourceSections P026FullFamilyGroupoid
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  (D : Family x d n S hn A.beta)
  (s : SourceSection x d n S hn A.beta D (Normalized809Index x d n S) id)
  (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
    (G : Arrow x d n S hn A.beta (.inr (.inr i)) (.inr (.inr j))) z,
    D.E G z=G.noncap.transition z)

def tensor : CovariantTensor S.bundle 1 := fun p =>
  (actualOriginalFrame S.bundle p).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm
      (physicalValue x d n S hn A D s p))

theorem tensor_apply (p : Complement S.completion) (v : Fin 1→E4) :
    tensor x d n S hn A D s p v=
      actualOriginalFrame S.bundle p (physicalValue x d n S hn A D s p (v 0)) := by
  exact congrArg (actualOriginalFrame S.bundle p)
    (continuousMultilinearCurryFin1_symm_apply _ _)

include g D5 hD in
theorem ordinary_read (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain)
    (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    (actualOriginalFrame S.bundle (ordinaryPoint x d S q a z)).symm
      (tensor x d n S hn A D s (ordinaryPoint x d S q a z)
        (fun _=>mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v))=
      s.one (index x d n S q a) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [tensor_apply,LinearIsometryEquiv.symm_apply_apply,
    physicalValue_read x d n S hn A g D5 D s hD q a z hz]
  change s.one (index x d n S q a) z
    ((tangent x d n S q a A.beta z hz).symm
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v))=_
  rw [←tangent_value x d n S q a A.beta z hz v,
    ContinuousLinearEquiv.symm_apply_apply]

def normalIndex (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) : Normalized809Index x d n S :=
  .inr (.inr (.inl ⟨p,a⟩))

include g D5 hD in
theorem normal_arrow_read (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain)
    (G : Arrow x d n S hn A.beta (normalIndex x d n S p a) (index x d n S q b))
    (z : E4) (hz : z∈G.base.source) (v : E4) :
    let w := G.noncap.roArrow.sourcePoint z hz
    (S.atlas.charts p).fiberIsometry w
      (tensor x d n S hn A D s (coverPoint n (S.atlas.charts p).chart w)
        (fun _=>coverTangent n (S.atlas.charts p).chart w
          (G.noncap.roArrow.sourceGauge.symm v)))=
      s.one (normalIndex x d n S p a) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let w := G.noncap.roArrow.sourcePoint z hz
  have hp := G.noncap.roArrow.point_eq z hz
  have ht := P026RetainedOrdinaryDifferential.true_point_derivative
    G.noncap.roArrow z hz v
  have ho := ordinary_read x d n S hn A g D5 D s hD q b (G.base z)
    (G.target (G.base.map_source hz)) (fderiv ℝ G.base z v)
  have hc := s.one_compatible (normalIndex x d n S p a) (index x d n S q b) G z hz v
  have hc' : s.one (index x d n S q b) (G.base z) (fderiv ℝ G.base z v)=
      G.noncap.roArrow.transition z (s.one (normalIndex x d n S p a) z v) :=
    hc.trans (congrArg
      (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>E (s.one (normalIndex x d n S p a) z v))
      (hD G z))
  have hv := ho.trans hc'
  have hp' : coverPoint n (S.atlas.charts p).chart w=ordinaryPoint x d S q b (G.base z) := hp
  have ht' : mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q b) (G.base z)
      (fderiv ℝ G.base z v)=coverTangent n (S.atlas.charts p).chart w
        (G.noncap.roArrow.sourceGauge.symm v) := ht
  rw [ht',←hp'] at hv
  have hf := actualRetainedFrame_inverse_read S.bundle (S.atlas.charts p) w
    (s.one (normalIndex x d n S p a) z v)
  have he := congrArg (actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart w)) hv
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  have he' := he.trans hf
  exact (congrArg ((S.atlas.charts p).fiberIsometry w) he').trans
    (((S.atlas.charts p).fiberIsometry w).apply_symm_apply
      (s.one (normalIndex x d n S p a) z v))

include g D5 hD in
theorem normal_read_of_projection (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (z : E4)
    (hz : z∈(retained809NormalizedChart x d n S hn A.beta p a).domain)
    (w : OffAxisSource n (S.atlas.charts p).chart)
    (hw : w.val=(retained950NativeGauge (retained984Weight x d n S p a.val)).symm z)
    (hp : coverPoint n (S.atlas.charts p).chart w∈region x d n S hn A)
    (hproj : (retained809NormalizedChart x d n S hn A.beta p a).projection z=
      rightInclusion (actualTwoCapOverlap x d S.completion)
        ⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩)
    (v : E4) :
    (S.atlas.charts p).fiberIsometry w
      (tensor x d n S hn A D s (coverPoint n (S.atlas.charts p).chart w)
        (fun _=>coverTangent n (S.atlas.charts p).chart w
          ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm v)))=
      s.one (normalIndex x d n S p a) z v := by
  let r := representative x d n S hn A (coverPoint n (S.atlas.charts p).chart w) hp
  obtain ⟨q,hq,hqr⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S A.beta
    r.1 r.2.1 r.2.2.val r.2.2.property.1
  have hq' : q=⟨(coverPoint n (S.atlas.charts p).chart w).val,hp.1⟩ :=
    Subtype.ext (hq.trans (congrArg Subtype.val r.2.2.property.2))
  have hprojection :
      (retained809NormalizedChart x d n S hn A.beta p a).projection z=
      (retained809OrdinaryNormalizedChart x d n S A.beta r.1 r.2.1).projection r.2.2.val := by
    rw [hqr,hq']
    exact hproj
  obtain ⟨G,hG,hr⟩ := normalized_native_lift A g D5
    (normalIndex x d n S p a) (index x d n S r.1 r.2.1) z r.2.2.val hz r.2.2.property.1 hprojection
  have hw' : G.noncap.roArrow.sourcePoint z hG=w := Subtype.ext hw.symm
  have h := normal_arrow_read x d n S hn A g D5 D s hD p a r.1 r.2.1 G z hG v
  let P : OffAxisSource n (S.atlas.charts p).chart→Prop := fun u=>
    (S.atlas.charts p).fiberIsometry u
      (tensor x d n S hn A D s (coverPoint n (S.atlas.charts p).chart u)
        (fun _=>coverTangent n (S.atlas.charts p).chart u
          ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm v)))=
      s.one (normalIndex x d n S p a) z v
  have h' : P (G.noncap.roArrow.sourcePoint z hG) := h
  exact Eq.mp (congrArg P hw') h'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOriginalPhysicalTensor

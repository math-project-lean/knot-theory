import P043OriginalIncomingCylinderTensor
import P043OriginalIncomingLocalParallel
import P043OriginalIncomingInverseFrameRead

/-! The regular cylinder tensor reads in a literal original normal lift.
Every time and every covariant slot uses the true inverse lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingActiveRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037OpenPartial P026Ordinary P043RotationPhysicalCutoff
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalIncomingCylinderTensor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (U : TopologicalSpace.Opens (Model 4)) (hU : (U:Set (Model 4))⊆L.chart.target)
  (hreg : (U:Set (Model 4))⊆OffAxisSource n (S.atlas.charts p).chart)
  (tau : capAttachmentTimeOpen x d) (z0 : U)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "VT" => Model 3×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "inc" => P043OriginalIncomingReferenceParameter.localInclusion U z0

theorem inverse_active_offaxis (z : Model 4) (hz : z∈L.chart.target)
    (hp : L.chart.symm z∈active) : z∈OffAxisSource n (S.atlas.charts p).chart := by
  have hdom := L.maps (L.chart.map_target hz)
  rw [L.chart.right_inv hz] at hdom
  refine ⟨hdom,?_⟩
  have he : (point x d n S ⟨L.chart.symm z,hp⟩).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z :=
    (inverse_physical L z hz).symm
  rw [←he]
  exact (point x d n S ⟨L.chart.symm z,hp⟩).property

def activePoint (z : U) : active :=
  ⟨((P043OriginalIncomingReferenceParameter.nativeBoundary x d n S L U hU hreg z).val,
      (P043OriginalIncomingReferenceParameter.nativeTime x d n S L U hU z).val),
    (P043OriginalIncomingReferenceParameter.nativeBoundary x d n S L U hU hreg z).property,
    (P043OriginalIncomingReferenceParameter.nativeTime x d n S L U hU z).property⟩

theorem activePoint_value (z : U) : (activePoint x d n S p L U hU hreg z).val=L.chart.symm z.val := rfl

theorem activePoint_smooth : ContMDiff (𝓡 4) J ∞ (activePoint x d n S p L U hU hreg) := by
  apply (ContMDiff.subtypeVal_comp_iff active _).mp
  intro z
  exact (L.chart.symm.contMDiffOn_toFun.contMDiffAt
    (L.chart.open_target.mem_nhds (hU z.property))).comp z contMDiff_subtype_val.contMDiffAt

def activeOn (z : Model 4) : active := activePoint x d n S p L U hU hreg ((inc).symm z)

theorem activeOn_smooth (z : Model 4) (hz : z∈U) :
    ContMDiffAt (𝓡 4) J ∞ (activeOn x d n S p L U hU hreg z0) z := by
  have hi : z∈(inc).target := by
    rw [P043OriginalIncomingReferenceParameter.localInclusion,P037OpenPartial.inclusion_target]
    exact hz
  exact (activePoint_smooth x d n S p L U hU hreg).contMDiffAt.comp z
    ((inc).symm.contMDiffOn_toFun.contMDiffAt ((inc).open_target.mem_nhds hi))

theorem activeOn_value (z : Model 4) (hz : z∈U) :
    (activeOn x d n S p L U hU hreg z0 z).val=L.chart.symm z := by
  have hi : z∈(inc).target := by
    rw [P043OriginalIncomingReferenceParameter.localInclusion,P037OpenPartial.inclusion_target]
    exact hz
  exact congrArg L.chart.symm ((inc).right_inv hi)

theorem activeOn_derivative (z : Model 4) (hz : z∈U) :
    (mfderiv (𝓡 4) J (activeOn x d n S p L U hU hreg z0) z : Model 4→L[ℝ]VT)=
      mfderiv (𝓡 4) J L.chart.symm z := by
  have he : (Subtype.val ∘ activeOn x d n S p L U hU hreg z0)=ᶠ[𝓝 z] L.chart.symm := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact activeOn_value x d n S p L U hU hreg z0 y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=J)
  rw [mfderiv_comp z
    ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active)
      (activeOn x d n S p L U hU hreg z0 z)).mdifferentiableAt (by simp))
    ((activeOn_smooth x d n S p L U hU hreg z0 z hz).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity] at hd
  exact hd

theorem point_activeOn :
    point x d n S ∘ activeOn x d n S p L U hU hreg z0=
      P043OriginalIncomingReferenceParameter.actualPointOn x d n S L U hU hreg z0 := rfl

theorem reference_activeOn (z : Model 4) :
    reference x d tau (activeOn x d n S p L U hU hreg z0 z)=
      P043OriginalIncomingReferenceParameter.referenceOn x d n S L U hU hreg tau z0 z := rfl

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

theorem regularTensor_normal (z : Model 4) (hz : z∈U) (v : Fin r→Model 4) :
    regularTensor x d n S hS hAb anchor hR tau R s (activeOn x d n S p L U hU hreg z0 z)
      (fun a=>mfderiv (𝓡 4) J L.chart.symm z (v a))=
    (P043OriginalIncomingLocalParallel.regularFrame x d n S hS hAb anchor hR p L U hU hreg tau z0
      ⟨z,hz⟩).symm (s.val (.inl p) z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let A := activeOn x d n S p L U hU hreg z0
  let P := P043OriginalIncomingReferenceParameter.actualPointOn x d n S L U hU hreg z0
  have hd := mfderiv_comp z (((point_smooth x d n S) (A z)).mdifferentiableAt
    (by simp)) ((activeOn_smooth x d n S p L U hU hreg z0 z hz).mdifferentiableAt (by simp))
  change (mfderiv (𝓡 4) (𝓡 4) (point x d n S ∘ A) z : Model 4→L[ℝ]Model 4)=
    (mfderiv J (𝓡 4) (point x d n S) (A z)).comp (mfderiv (𝓡 4) J A z) at hd
  rw [point_activeOn x d n S p L U hU hreg z0,
    activeOn_derivative x d n S p L U hU hreg z0 z hz] at hd
  have hv : (fun a=>mfderiv J (𝓡 4) (point x d n S) (A z)
      (mfderiv (𝓡 4) J L.chart.symm z (v a)))=
      (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ (v a)) := by
    funext a
    exact (congrArg (fun D : Model 4→L[ℝ]Model 4=>D (v a)) hd).symm.trans
      (P043OriginalIncomingLocalParallel.tangent_eq x d n S p L U hU hreg z0 z hz (v a))
  have hpoint := P043OriginalIncomingLocalParallel.point_eq x d n S p L U hU hreg z0 z hz
  rw [regularTensor_apply x d n S hS hAb anchor hR tau R s,hv]
  change initialFrame S hS hAb anchor
    (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb
      (reference x d tau (A z))
      (actualGlobalToEndFrame S.bundle false (P z)
        ((actualOriginalFrame S.bundle (P z)).symm
          (physicalTensor S R s (P z)
            (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ (v a))))))=_
  rw [reference_activeOn x d n S p L U hU hreg tau z0 z]
  have hphysical := congrArg
    (fun q : Complement S.completion =>
      initialFrame S hS hAb anchor
        (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb
          (P043OriginalIncomingReferenceParameter.referenceOn x d n S L U hU hreg tau z0 z)
          (actualGlobalToEndFrame S.bundle false q
            ((actualOriginalFrame S.bundle q).symm
              (physicalTensor S R s q
                (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ (v a))))))) hpoint
  exact hphysical.trans (P043OriginalIncomingInverseFrameRead.normal_inverse_tensor x d S hS hAb anchor hR p
    ⟨z,hreg hz⟩ (P043OriginalIncomingReferenceParameter.original_mem x d n S L U hU hreg z0 z hz)
    (P043OriginalIncomingReferenceParameter.referenceOn x d n S L U hU hreg tau z0 z) R s v).symm

#print axioms regularTensor_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingActiveRead

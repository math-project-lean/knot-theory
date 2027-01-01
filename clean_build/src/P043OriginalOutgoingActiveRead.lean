import P043OriginalOutgoingInverseFrameRead
import P043OriginalOutgoingLocalPosting


/-! Exact regular readback of the outgoing physical tensor in a genuine
full-axis original normal lift. The actual pulled end posting fixes the
colour frame and the actual inverse lift fixes every tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingActiveRead
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037OpenPartial P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalOutgoingCylinderTensor
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
local notation "VT" => BoundaryCoord×ℝ
variable (p : Completion.Surface d.disk)
  (L : ReferenceLift S 𝓘(ℝ,BoundaryCoord) (fun y : (OutgoingBoundary x d n)=>y.val.2) true p)
  (U : TopologicalSpace.Opens (Model 4)) (hU : (U:Set (Model 4))⊆L.chart.target)
  (hreg : (U:Set (Model 4))⊆OffAxisSource n (S.atlas.charts p).chart)
  (z0 : U)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

def inclusion := P037OpenPartial.inclusion (𝓡 4) U ⟨z0⟩
local notation "inc" => inclusion U z0

theorem inverse_active_offaxis (z : Model 4) (hz : z∈L.chart.target)
    (hp : L.chart.symm z∈active x d n) : z∈OffAxisSource n (S.atlas.charts p).chart := by
  have hdom := L.maps (L.chart.map_target hz)
  rw [L.chart.right_inv hz] at hdom
  refine ⟨hdom,?_⟩
  have he : (point x d n S ⟨L.chart.symm z,hp⟩).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart z := by
    rw [point_eq_source]
    exact (inverse_physical L z hz).symm
  rw [←he]
  exact (point x d n S ⟨L.chart.symm z,hp⟩).property

def activePoint (z : U) : active x d n :=
  ⟨L.chart.symm z.val,
    inverse_regular L z.val (hU z.property) (hreg z.property),
    L.positive _ (L.chart.map_target (hU z.property))⟩

theorem activePoint_value (z : U) : (activePoint x d n S p L U hU hreg z).val=L.chart.symm z.val := rfl

theorem activePoint_smooth : ContMDiff (𝓡 4) J ∞ (activePoint x d n S p L U hU hreg) := by
  apply (ContMDiff.subtypeVal_comp_iff (active x d n) _).mp
  intro z
  exact (L.chart.symm.contMDiffOn_toFun.contMDiffAt
    (L.chart.open_target.mem_nhds (hU z.property))).comp z contMDiff_subtype_val.contMDiffAt

def activeOn (z : Model 4) : active x d n := activePoint x d n S p L U hU hreg ((inc).symm z)

theorem activeOn_smooth (z : Model 4) (hz : z∈U) :
    ContMDiffAt (𝓡 4) J ∞ (activeOn x d n S p L U hU hreg z0) z := by
  have hi : z∈(inc).target := by rw [inclusion,P037OpenPartial.inclusion_target];exact hz
  exact (activePoint_smooth x d n S p L U hU hreg).contMDiffAt.comp z
    ((inc).symm.contMDiffOn_toFun.contMDiffAt ((inc).open_target.mem_nhds hi))

theorem activeOn_value (z : Model 4) (hz : z∈U) :
    (activeOn x d n S p L U hU hreg z0 z).val=L.chart.symm z := by
  have hi : z∈(inc).target := by rw [inclusion,P037OpenPartial.inclusion_target];exact hz
  exact congrArg L.chart.symm ((inc).right_inv hi)

theorem activeOn_derivative (z : Model 4) (hz : z∈U) :
    (mfderiv (𝓡 4) J (activeOn x d n S p L U hU hreg z0) z : Model 4→L[ℝ]VT)=
      mfderiv (𝓡 4) J L.chart.symm z := by
  have he : (Subtype.val ∘ activeOn x d n S p L U hU hreg z0)=ᶠ[𝓝 z] L.chart.symm := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact activeOn_value x d n S p L U hU hreg z0 y hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=J)
  rw [mfderiv_comp z
    ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active x d n)
      (activeOn x d n S p L U hU hreg z0 z)).mdifferentiableAt (by simp))
    ((activeOn_smooth x d n S p L U hU hreg z0 z hz).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity] at hd
  exact hd

theorem posting_activeOn (z : Model 4) (hz : z∈U) :
    posting x d n S (activeOn x d n S p L U hU hreg z0 z)=
      P043OriginalOutgoingLocalPosting.posting x d n S L U hU hreg ⟨z,hz⟩ := by
  have hp : activeOn x d n S p L U hU hreg z0 z=activePoint x d n S p L U hU hreg ⟨z,hz⟩ :=
    Subtype.ext (activeOn_value x d n S p L U hU hreg z0 z hz)
  rw [hp]
  rfl

theorem point_eq (z : Model 4) (hz : z∈U) :
    point x d n S (activeOn x d n S p L U hU hreg z0 z)=
      coverPoint n (S.atlas.charts p).chart ⟨z,hreg hz⟩ := by
  apply Subtype.ext
  change (posting x d n S (activeOn x d n S p L U hU hreg z0 z)).val.2.val.val=_
  rw [posting_activeOn x d n S p L U hU hreg z0 z hz]
  exact P043OriginalOutgoingLocalPosting.posting_read x d n S L U hU hreg ⟨z,hz⟩

theorem tangent_eq (z : Model 4) (hz : z∈U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) (point x d n S ∘ activeOn x d n S p L U hU hreg z0) z v=
      coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let A := activeOn x d n S p L U hU hreg z0
  let P := point x d n S ∘ A
  have he : P =ᶠ[𝓝 z] Geometry.GG13CoverNative.coverBaseExtension S p (P z) := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact (point_eq x d n S p L U hU hreg z0 y hy).trans
      (Geometry.GG13CoverNative.coverBaseExtension_apply S p (P z) ⟨y,hreg hy⟩).symm
  exact (congrArg (fun M : Model 4→L[ℝ]Model 4=>M v)
    (he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4))).trans
      (Geometry.GG13CoverNative.coverBaseExtension_mfderiv_apply S p (P z) ⟨z,hreg hz⟩ v)

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

theorem regularTensor_normal (z : Model 4) (hz : z∈U) (v : Fin r→Model 4) :
    regularTensor x d n S hS hAb anchor R s (activeOn x d n S p L U hU hreg z0 z)
      (fun a=>mfderiv (𝓡 4) J L.chart.symm z (v a))=
    (P043OriginalParallelFrame.postedFrame x d S hS hAb anchor p U
      (P043OriginalOutgoingLocalPosting.posting x d n S L U hU hreg)
      (P043OriginalOutgoingLocalPosting.posting_original x d n S L U hU hreg)
      ⟨z,hz⟩).symm (s.val (.inl p) z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let A := activeOn x d n S p L U hU hreg z0
  have hd := mfderiv_comp z (((point_smooth x d n S) (A z)).mdifferentiableAt
    (by simp)) ((activeOn_smooth x d n S p L U hU hreg z0 z hz).mdifferentiableAt (by simp))
  change (mfderiv (𝓡 4) (𝓡 4) (point x d n S ∘ A) z : Model 4→L[ℝ]Model 4)=
    (mfderiv J (𝓡 4) (point x d n S) (A z)).comp (mfderiv (𝓡 4) J A z) at hd
  rw [activeOn_derivative x d n S p L U hU hreg z0 z hz] at hd
  have hv : (fun a=>mfderiv J (𝓡 4) (point x d n S) (A z)
      (mfderiv (𝓡 4) J L.chart.symm z (v a)))=
      (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ (v a)) := by
    funext a
    exact (congrArg (fun D : Model 4→L[ℝ]Model 4=>D (v a)) hd).symm.trans
      (tangent_eq x d n S p L U hU hreg z0 z hz (v a))
  rw [regularTensor_apply x d n S hS hAb anchor R s,hv]
  change (actualCanonicalPhysicalFrame x d S hS hAb anchor (posting x d n S (A z))).symm
    (physicalTensor S R s (posting x d n S (A z)).val.2.val
      (fun a=>coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ (v a)))=_
  rw [posting_activeOn x d n S p L U hU hreg z0 z hz]
  exact (P043OriginalOutgoingInverseFrameRead.normal_inverse_tensor x d S hS hAb anchor R s p
    ⟨z,hreg hz⟩ (P043OriginalOutgoingLocalPosting.posting x d n S L U hU hreg ⟨z,hz⟩)
    (Subtype.ext (P043OriginalOutgoingLocalPosting.posting_read x d n S L U hU hreg ⟨z,hz⟩)) v).symm

#print axioms regularTensor_normal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingActiveRead

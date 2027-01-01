import P043RotationOrdinaryDescent
import P043RotationFullOrderedSection

/-! All-rank actual original physical descent, reusing the checked
ordinary coordinate representative and every true tangent slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorDescent
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open P026Ordinary GG28Construction P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open P043RotationOrdinaryParameter P043RotationOrdinaryDescent
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  (D : Family x d n S hn A.beta) {r : ℕ}
  (s : P043RotationFullOrderedSection.Data D r)

def value (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain) :
    NativeOrdered 4 r AdjointModel :=
  (s.value (index x d n S q a) z).compContinuousLinearMap
    (fun _=>(tangent x d n S q a A.beta z hz).symm.toContinuousLinearMap)

variable (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
  (G : Arrow x d n S hn A.beta (.inr (.inr i)) (.inr (.inr j))) z,
  D.E G z=G.noncap.transition z)

include hD in
theorem value_arrow (q q' : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S q').domain)
    (G : Arrow x d n S hn A.beta (index x d n S q a) (index x d n S q' b))
    (z : E4) (hz : z∈G.base.source) :
    value x d n S hn A D s q a z (G.source hz)=
      value x d n S hn A D s q' b (G.base z) (G.target (G.base.map_source hz)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := tangent x d n S q a A.beta z (G.source hz)
  let M := tangent x d n S q' b A.beta (G.base z) (G.target (G.base.map_source hz))
  have he (v : E4) : M.symm v=fderiv ℝ G.base z (L.symm v) := by
    have hd0 : mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (L.symm v)=
        mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q' b) (G.base z)
          (fderiv ℝ G.base z (L.symm v)) :=
      congrArg (fun T : E4→L[ℝ]E4=>T (L.symm v)) (G.noncap.ooArrow.point_derivative z hz)
    have hd : L (L.symm v)=M (fderiv ℝ G.base z (L.symm v)) :=
      (tangent_value x d n S q a A.beta z (G.source hz) (L.symm v)).trans
        (hd0.trans (tangent_value x d n S q' b A.beta (G.base z)
          (G.target (G.base.map_source hz)) (fderiv ℝ G.base z (L.symm v))).symm)
    apply M.injective
    rw [M.apply_symm_apply]
    exact (L.apply_symm_apply v).symm.trans hd
  apply ContinuousMultilinearMap.ext
  intro v
  have hc := s.covariant G z hz (fun j=>L.symm (v j))
  have hc' : s.value (index x d n S q' b) (G.base z)
      (fun j=>fderiv ℝ G.base z (L.symm (v j)))=
      s.value (index x d n S q a) z (fun j=>L.symm (v j)) :=
    hc.trans (congrArg (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
      E (s.value (index x d n S q a) z (fun j=>L.symm (v j)))) (hD G z))
  have hv : (fun j=>M.symm (v j))=(fun j=>fderiv ℝ G.base z (L.symm (v j))) := funext (fun j=>he (v j))
  change s.value (index x d n S q a) z (fun j=>L.symm (v j))=
    s.value (index x d n S q' b) (G.base z) (fun j=>M.symm (v j))
  rw [hv]
  exact hc'.symm

include g D5 hD in
theorem value_independent (q q' : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S q').domain) (z w : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain)
    (hw : w∈(retained809OrdinaryNormalizedChart x d n S A.beta q' b).domain)
    (hp : ordinaryPoint x d S q a z=ordinaryPoint x d S q' b w) :
    value x d n S hn A D s q a z hz=value x d n S hn A D s q' b w hw := by
  have he := P043OrdinaryPhysicalCoverage.projection_eq_of_point_eq x d n S A.beta q q' a b z w hz hw hp
  obtain ⟨G,hG,hv⟩ := normalized_native_lift A g D5
    (index x d n S q a) (index x d n S q' b) z w hz hw he
  subst w
  exact value_arrow x d n S hn A D s hD q q' a b G z hG

def physicalValue (p : Complement S.completion) : NativeOrdered 4 r AdjointModel := by
  classical
  exact if hp : p∈region x d n S hn A then
    let q := representative x d n S hn A p hp
    value x d n S hn A D s q.1 q.2.1 q.2.2.val q.2.2.property.1
  else 0

include g D5 hD in
theorem physicalValue_read (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain) :
    physicalValue x d n S hn A D s (ordinaryPoint x d S q a z)=value x d n S hn A D s q a z hz := by
  have hp := point_region x d n S hn A q a z hz
  rw [physicalValue,dif_pos hp]
  exact value_independent x d n S hn A g D5 D s hD _ q _ a _ z _ hz
    (representative x d n S hn A _ hp).2.2.property.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationTensorDescent

import P043RotationOrdinaryParameter
import P043OrdinaryPhysicalCoverage
import P043RotationOriginalSourceBase
import P037OriginalSourceDomain

/-! Actual ordinary SOURCE fields descend to the unchanged original
physical tangent bundle. Choice independence follows from the original
ordinary transition and its true tangent derivative. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryDescent
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG02.OriginalBeta809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceTruncatedCollarGluing
open SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary GG28Construction P026FullBundle P037OriginalSourceSections P026FullFamilyGroupoid
open P043RotationOrdinaryParameter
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

def index (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) : Normalized809Index x d n S :=
  .inr (.inr (.inr ⟨q,a⟩))

def value (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain) :
    E4→L[ℝ]AdjointModel :=
  (s.one (index x d n S q a) z).comp
    (tangent x d n S q a A.beta z hz).symm.toContinuousLinearMap

variable (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
  (G : Arrow x d n S hn A.beta (.inr (.inr i)) (.inr (.inr j))) z,
  D.E G z=G.noncap.transition z)

include hD in
theorem value_arrow
    (q r : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S r).domain)
    (G : Arrow x d n S hn A.beta (index x d n S q a) (index x d n S r b))
    (z : E4) (hz : z∈G.base.source) :
    value x d n S hn A D s q a z (G.source hz)=
      value x d n S hn A D s r b (G.base z) (G.target (G.base.map_source hz)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := tangent x d n S q a A.beta z (G.source hz)
  let M := tangent x d n S r b A.beta (G.base z) (G.target (G.base.map_source hz))
  apply ContinuousLinearMap.ext
  intro v
  have hd := congrArg (fun T : E4→L[ℝ]E4=>T (L.symm v))
    (G.noncap.ooArrow.point_derivative z hz)
  have hd0 : mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (L.symm v)=
      mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S r b) (G.base z)
        (fderiv ℝ G.base z (L.symm v)) := hd
  have hd' : L (L.symm v)=M (fderiv ℝ G.base z (L.symm v)) :=
    (tangent_value x d n S q a A.beta z (G.source hz) (L.symm v)).trans
      (hd0.trans (tangent_value x d n S r b A.beta (G.base z)
        (G.target (G.base.map_source hz)) (fderiv ℝ G.base z (L.symm v))).symm)
  have he : M.symm v=fderiv ℝ G.base z (L.symm v) := by
    apply M.injective
    rw [M.apply_symm_apply]
    exact (L.apply_symm_apply v).symm.trans hd'
  have hc := s.one_compatible (index x d n S q a) (index x d n S r b) G z hz (L.symm v)
  have hc' : s.one (index x d n S r b) (G.base z) (fderiv ℝ G.base z (L.symm v))=
      s.one (index x d n S q a) z (L.symm v) := by
    exact hc.trans (congrArg (fun E : AdjointModel≃ₗᵢ[ℝ]AdjointModel=>
      E (s.one (index x d n S q a) z (L.symm v))) (hD G z))
  change s.one (index x d n S q a) z (L.symm v)=s.one (index x d n S r b) (G.base z) (M.symm v)
  rw [he]
  exact hc'.symm

include g D5 hD in
theorem value_independent
    (q r : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S r).domain) (z w : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain)
    (hw : w∈(retained809OrdinaryNormalizedChart x d n S A.beta r b).domain)
    (hp : ordinaryPoint x d S q a z=ordinaryPoint x d S r b w) :
    value x d n S hn A D s q a z hz=value x d n S hn A D s r b w hw := by
  have he := P043OrdinaryPhysicalCoverage.projection_eq_of_point_eq x d n S A.beta q r a b z w hz hw hp
  obtain ⟨G,hG,hv⟩ := normalized_native_lift A g D5
    (index x d n S q a) (index x d n S r b) z w hz hw he
  subst w
  exact value_arrow x d n S hn A D s hD q r a b G z hG

def region : Set (Complement S.completion) :=
  {p | p.val∈capAttachmentOriginalPiece x d S.completion ∧ p.val∈cutOpen S.completion (1+A.beta)}

abbrev Representative (p : Complement S.completion) :=
  Σ q : capAttachmentOriginalPiece x d S.completion,
    Σ a : (retained949RegularChart x d n S q).domain,
      {z : E4 // z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain ∧
        ordinaryPoint x d S q a z=p}

def representative (p : Complement S.completion) (hp : p∈region x d n S hn A) :
    Representative x d n S hn A p := Classical.choice (by
  obtain ⟨q,a,z,hz,hp⟩ := P043OrdinaryPhysicalCoverage.regular_coverage x d n S A.beta p hp.1 hp.2
  exact ⟨⟨q,a,z,hz,hp⟩⟩)

theorem point_region (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S A.beta q a).domain) :
    ordinaryPoint x d S q a z∈region x d n S hn A := by
  obtain ⟨p,hp,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S A.beta q a z hz
  refine ⟨hp ▸ p.property,?_⟩
  have hb : (retained809OrdinaryNormalizedChart x d n S A.beta q a).projection z∈
      actual950RetainedBetaImage x d S.completion A.beta := hz.2.1
  rw [hproj] at hb
  have h := (actual950_retained_beta_readback x d S.completion A.beta p).mp hb
  exact hp ▸ h

def physicalValue (p : Complement S.completion) : E4→L[ℝ]AdjointModel := by
  classical
  exact if hp : p∈region x d n S hn A then
    let r := representative x d n S hn A p hp
    value x d n S hn A D s r.1 r.2.1 r.2.2.val r.2.2.property.1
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

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryDescent

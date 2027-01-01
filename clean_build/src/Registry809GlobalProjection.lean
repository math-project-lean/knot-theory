import Registry809OpenProjection
import Registry809Extension
import Registry809Deck
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GG02
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C

open SourceNormalDeckAlgebra
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809

def retained949Projection (b:retained949Domain x d n S p) : Model 4→ActualTwoCapAttachment x d S.completion :=
 native949Extend (retained949Map x d n S p) b

theorem retained949_deck_mem (a:ZMod n) (z:Model 4) (hz:z∈retained949Domain x d n S p) :
 retained949Deck n a z∈retained949Domain x d n S p := by
 change deckCoordinates n (a.val:ℤ) z∈retained949Domain x d n S p
 exact ⟨(S.atlas.charts p).deck_source _ _ hz.1,by
  change uniformizingMap S.completion n C (deckCoordinates n (a.val:ℤ) z)∈(capAttachmentOriginalPiece x d S.completion : Set _)
  rw [(S.atlas.charts p).deck_base _ _ hz.1]
  exact hz.2⟩

theorem retained949_deck_projection (b:retained949Domain x d n S p)
 (a:ZMod n) (z:Model 4) (hz:z∈retained949Domain x d n S p) :
 retained949Projection x d n S p b (retained949Deck n a z)=retained949Projection x d n S p b z := by
 have hm:=retained949_deck_mem x d n S p a z hz
 change native949Extend _ b (⟨_,hm⟩:retained949Domain x d n S p)=native949Extend _ b (⟨z,hz⟩:retained949Domain x d n S p)
 rw [native949_extend_apply,native949_extend_apply]
 apply congrArg (rightInclusion (actualTwoCapOverlap x d S.completion))
 apply Subtype.ext
 exact (S.atlas.charts p).deck_base (a.val:ℤ) z hz.1

include hn in
theorem retained949_projection_fibres (b:retained949Domain x d n S p)
 (z w:Model 4) (hz:z∈retained949Domain x d n S p) (hw:w∈retained949Domain x d n S p) :
 retained949Projection x d n S p b z=retained949Projection x d n S p b w ↔
 ∃a:ZMod n,retained949Deck n a z=w := by
 constructor
 · intro eq
   have ep : retained949Map x d n S p ⟨z,hz⟩=retained949Map x d n S p ⟨w,hw⟩ := by
    change native949Extend _ b (⟨z,hz⟩:retained949Domain x d n S p)=native949Extend _ b (⟨w,hw⟩:retained949Domain x d n S p) at eq
    exact (native949_extend_apply _ b ⟨z,hz⟩).symm.trans (eq.trans (native949_extend_apply _ b ⟨w,hw⟩))
   have he := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective ep
   apply retained949_full_normal_fibre n hn z w
   apply (C).chart.injOn hw.1 hz.1
   exact (congrArg Subtype.val he).symm
 · rintro ⟨a,rfl⟩
   exact (retained949_deck_projection x d n S p b a z hz).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809

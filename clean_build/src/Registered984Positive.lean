import Retained983OpenPositiveV2
import Registry809Chart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry984
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

open GG06.Rescue809 GG02.Reentry981 GG02.Reentry982 GG02.Reentry983
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
def retained984Weight (p:Completion.Surface d.disk) (z:Model 4):ℝ :=
  normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
    (normalUniformizingCoordinates n z)
theorem retained984_weight_deck (p:Completion.Surface d.disk) (a:ZMod n)
    (z:Model 4) (hz:z∈retained949Domain x d n S p) :
    retained984Weight x d n S p (retained949Deck n a z)=retained984Weight x d n S p z := by
  have hm := (S.atlas.charts p).deck_source (a.val:ℤ) z hz.1
  have eq := (S.atlas.charts p).deck_base (a.val:ℤ) z hz.1
  have normal := (S.atlas.charts p).chart.chart.injOn hm hz.1 eq
  exact congrArg (normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart) normal

def retained984SignOpen (p:Completion.Surface d.disk) (a:ℝ):Set (Model 4) :=
  retained949Domain x d n S p ∩ {z | 0<axis953Sign a * retained984Weight x d n S p z}

theorem retained984_sign_open (p:Completion.Surface d.disk) (a:ℝ):
    IsOpen (retained984SignOpen x d n S p a) := by
  have cw:ContinuousOn (retained984Weight x d n S p) (retained949Domain x d n S p) :=
    (GG06.Reentry981.source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart).1.mono inter_subset_left
  exact (continuousOn_const.mul cw).isOpen_inter_preimage
    (retained949Domain_open x d n S p) isOpen_Ioi

theorem retained984_sign_deck_mem (p:Completion.Surface d.disk) (a:ℝ) (k:ZMod n)
    (z:Model 4) (hz:z∈retained984SignOpen x d n S p a):
    retained949Deck n k z∈retained984SignOpen x d n S p a := by
  refine ⟨retained949_deck_mem x d n S p k z hz.1,?_⟩
  change 0<axis953Sign a * retained984Weight x d n S p (retained949Deck n k z)
  rw [retained984_weight_deck x d n S p k z hz.1]
  exact hz.2
#print axioms retained984_weight_deck
#print axioms retained984_sign_open
#print axioms retained984_sign_deck_mem

/-- Actual registered same-X lifts admit sign-safe, raw-positive normalized retained transitions. -/
theorem registered984_positive_overlap (hn:0<n) (p q:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (bq:retained949Domain x d n S q)
    (z:retained949Domain x d n S p) (w:retained949Domain x d n S q)
    (same:(retained949Chart x d n hn S p bp).projection z.val =
      (retained949Chart x d n hn S q bq).projection w.val) :
    ∃ (F:OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q)) (V:Set (Model 4)),
      IsOpen V ∧ z.val∈V ∧ V⊆retained949Domain x d n S p ∩ F.change.source ∧
      F.change z.val=w.val ∧
      (∀v∈V, 0<(fderiv ℝ (retained950NativeNormalized F
        (retained984Weight x d n S p z.val) (retained984Weight x d n S q w.val))
        (retained950NativeGauge (retained984Weight x d n S p z.val) v)).det) ∧
      ∀v∈V, F.change v∈retained949Domain x d n S q ∧
        (retained949Chart x d n hn S q bq).projection (F.change v)=
          (retained949Chart x d n hn S p bp).projection v := by
  change native949Extend _ bp (z:Model 4)=native949Extend _ bq (w:Model 4) at same
  rw [native949_extend_apply,native949_extend_apply] at same
  obtain ⟨F,hz,value,_,keep⟩:=retained982_actual_sameX_overlap x d n S p q z w same
  let U:=retained949Domain x d n S p ∩ F.change.source
  obtain ⟨V,op,mem,sub,pos⟩:=retained983_open_positive F z.val
    ((retained949Domain_open x d n S p).inter F.change.open_source)
    (show z.val∈U from ⟨z.property,hz⟩) inter_subset_right
  refine ⟨F,V,op,mem,sub,value,?_,?_⟩
  · simpa only [retained984Weight,value] using pos
  · intro v hv
    obtain ⟨ht,eq⟩:=keep ⟨v,(sub hv).1⟩ (sub hv).2
    refine ⟨ht,?_⟩
    change native949Extend _ bq (⟨F.change v,ht⟩:retained949Domain x d n S q)=
      native949Extend _ bp (⟨v,(sub hv).1⟩:retained949Domain x d n S p)
    rw [native949_extend_apply,native949_extend_apply]
    exact eq
#print axioms registered984_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry984

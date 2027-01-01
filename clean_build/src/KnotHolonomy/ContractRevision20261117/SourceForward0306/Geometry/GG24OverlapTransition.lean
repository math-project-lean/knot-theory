import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24OverlapGram
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z w : Model 4) (hz : z∈actualStrictTail S p) (hw : w∈actualStrictTail S p)

def actualOverlapTransition (x : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (actualFlatMetricFrame S hS hAb p w hw x hx.2).trans
    (actualFlatMetricFrame S hS hAb p z hz x hx.1).symm

theorem actualOverlapTransition_glue (x : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw) (a : AdjointModel) :
    actualFlatMetricFrame S hS hAb p z hz x hx.1
      (actualOverlapTransition S hS hAb p z w hz hw x hx a)=
      actualFlatMetricFrame S hS hAb p w hw x hx.2 a := by
  simp only [actualOverlapTransition,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem actualOverlapTransition_constant (x y : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw)
    (hy : y∈actualFrameOverlap S hS hAb p z w hz hw) :
    actualOverlapTransition S hS hAb p z w hz hw x hx=
      actualOverlapTransition S hS hAb p z w hz hw y hy := by
  apply LinearIsometryEquiv.ext
  intro a
  apply ext_inner_left ℝ
  intro b
  have h := actualOverlapGram_constant S hS hAb p z w hz hw b a x y hx hy
  change inner ℝ (actualFlatMetricFrame S hS hAb p z hz x hx.1 b)
      (actualFlatMetricFrame S hS hAb p w hw x hx.2 a)=
    inner ℝ (actualFlatMetricFrame S hS hAb p z hz y hy.1 b)
      (actualFlatMetricFrame S hS hAb p w hw y hy.2 a) at h
  rw [← (actualFlatMetricFrame S hS hAb p z hz x hx.1).inner_map_map b
      (actualOverlapTransition S hS hAb p z w hz hw x hx a),
    ← (actualFlatMetricFrame S hS hAb p z hz y hy.1).inner_map_map b
      (actualOverlapTransition S hS hAb p z w hz hw y hy a)]
  simpa only [actualOverlapTransition_glue] using h

theorem actualOverlapTransition_bracket (x : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw) (a b : AdjointModel) :
    actualOverlapTransition S hS hAb p z w hz hw x hx (actualModelBracket a b)=
      actualModelBracket (actualOverlapTransition S hS hAb p z w hz hw x hx a)
        (actualOverlapTransition S hS hAb p z w hz hw x hx b) := by
  simp only [actualOverlapTransition,LinearIsometryEquiv.trans_apply,
    actualFlatMetricFrame_bracket,actualFlatMetricFrame_inverse_bracket]

theorem actualOverlapTransition_volume (x : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw) (a b c : AdjointModel) :
    originalNativeVolume (actualOverlapTransition S hS hAb p z w hz hw x hx a)
      (actualOverlapTransition S hS hAb p z w hz hw x hx b)
      (actualOverlapTransition S hS hAb p z w hz hw x hx c)=originalNativeVolume a b c := by
  have h1 := (GG16Data.ofActual S hS hAb p z hz).volume x hx.1
    (actualOverlapTransition S hS hAb p z w hz hw x hx a)
    (actualOverlapTransition S hS hAb p z w hz hw x hx b)
    (actualOverlapTransition S hS hAb p z w hz hw x hx c)
  change originalNativeVolume
      (actualFlatMetricFrame S hS hAb p z hz x hx.1 _)
      (actualFlatMetricFrame S hS hAb p z hz x hx.1 _)
      (actualFlatMetricFrame S hS hAb p z hz x hx.1 _)=_ at h1
  rw [actualOverlapTransition_glue,actualOverlapTransition_glue,actualOverlapTransition_glue] at h1
  exact h1.symm.trans ((GG16Data.ofActual S hS hAb p w hw).volume x hx.2 a b c)

theorem actualOverlapTransition_constant_glue (x y : Model 4)
    (hx : x∈actualFrameOverlap S hS hAb p z w hz hw)
    (hy : y∈actualFrameOverlap S hS hAb p z w hz hw) (a : AdjointModel) :
    actualFlatMetricFrame S hS hAb p z hz y hy.1
      (actualOverlapTransition S hS hAb p z w hz hw x hx a)=
      actualFlatMetricFrame S hS hAb p w hw y hy.2 a := by
  rw [actualOverlapTransition_constant S hS hAb p z w hz hw x y hx hy]
  exact actualOverlapTransition_glue S hS hAb p z w hz hw y hy a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapTransition_constant
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapTransition_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapTransition_volume
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24Overlap.actualOverlapTransition_constant_glue

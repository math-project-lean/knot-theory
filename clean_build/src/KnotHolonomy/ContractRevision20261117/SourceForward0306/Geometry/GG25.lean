import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24AxisExtensionLaws
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG24Overlap
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry

/-- Literal native off-axis set; no alternate full cover or normal axis. -/
def puncturedNativeBox (z : Model 4) (r : ℝ) : Set (Model 4) :=
  fixedNativeBox z r ∩ {x | normalProjection x≠0}

theorem nativeBox_subset_closure_punctured (z : Model 4) (r : ℝ) :
    fixedNativeBox z r ⊆ closure (puncturedNativeBox z r) :=
  actualNormalComplement_dense.open_subset_closure_inter (fixedNativeBox_isOpen z r)

theorem nativeOverlap_subset_closure_punctured (z w : Model 4) (r s : ℝ) :
    fixedNativeBox z r ∩ fixedNativeBox w s ⊆
      closure ((fixedNativeBox z r ∩ fixedNativeBox w s) ∩ {x | normalProjection x≠0}) :=
  actualNormalComplement_dense.open_subset_closure_inter
    ((fixedNativeBox_isOpen z r).inter (fixedNativeBox_isOpen w s))

/-- Internal uniqueness law used after the ACTUAL global punctured frame has
been compared. It cannot manufacture that missing global comparison. -/
theorem fullNativeExtensions_unique {F : Type*} [TopologicalSpace F] [T2Space F]
    (f g : Model 4 → F) (z w : Model 4) (r s : ℝ)
    (hf : ContinuousOn f (fixedNativeBox z r ∩ fixedNativeBox w s))
    (hg : ContinuousOn g (fixedNativeBox z r ∩ fixedNativeBox w s))
    (he : EqOn f g ((fixedNativeBox z r ∩ fixedNativeBox w s) ∩ {x | normalProjection x≠0})) :
    EqOn f g (fixedNativeBox z r ∩ fixedNativeBox w s) :=
  he.of_subset_closure hf hg (fun _ hx => hx.1)
    (nativeOverlap_subset_closure_punctured z w r s)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z w : Model 4) (hz : z∈actualStrictTail S p) (hw : w∈actualStrictTail S p)

theorem actualAxisExtendedFrame_bracket (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a b : AdjointModel) :
    actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx (actualModelBracket a b)=
      actualModelBracket (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx a)
        (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx b) := by
  simp only [actualAxisExtendedFrame,LinearIsometryEquiv.trans_apply,
    actualOverlapTransition_bracket,actualFlatMetricFrame_bracket]

theorem actualAxisExtendedFrame_inverse_bracket (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a b : AdjointModel) :
    (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx).symm (actualModelBracket a b)=
      actualModelBracket ((actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx).symm a)
        ((actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx).symm b) := by
  apply (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualAxisExtendedFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem actualAxisExtendedFrame_volume (x0 : Model 4)
    (hx0 : x0 ∈ actualFrameOverlap S hS hAb p z w hz hw)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a b c : AdjointModel) :
    originalNativeVolume (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx a)
      (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx b)
      (actualAxisExtendedFrame S hS hAb p z w hz hw x0 hx0 x hx c)=originalNativeVolume a b c := by
  change originalNativeVolume (actualFlatMetricFrame S hS hAb p z hz x hx _)
    (actualFlatMetricFrame S hS hAb p z hz x hx _) (actualFlatMetricFrame S hS hAb p z hz x hx _)=_
  exact ((GG16Data.ofActual S hS hAb p z hz).volume x hx _ _ _).trans
    (actualOverlapTransition_volume S hS hAb p z w hz hw x0 hx0 a b c)
#print axioms nativeBox_subset_closure_punctured
#print axioms fullNativeExtensions_unique
#print axioms actualAxisExtendedFrame_bracket
#print axioms actualAxisExtendedFrame_inverse_bracket
#print axioms actualAxisExtendedFrame_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Axis

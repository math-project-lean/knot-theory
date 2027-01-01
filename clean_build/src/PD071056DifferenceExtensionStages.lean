import PD071056EndpointNestedSquare
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem pairLeftUnion_extension_stage (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (p : SupportPairIndex Y U V) (x : AmbientDiagramStage Y U q (supportPairLeft Y U V p)) :
    pairUnionIntrinsicEquiv Y U V hU hV q
      (pairEndpointOf Y U V (U ∪ V) q (supportPairUnion Y U V) p
        (pairDifference Y U V q p (pairInl Y U V q p x))) =
    (openSupportExtension Y (show U ⊆ U ∪ V from Set.subset_union_left) hU (hU.union hV) q
      (pairLeftIntrinsicEquiv Y U V hU q (pairEndpointOf Y U V U q (supportPairLeft Y U V) p x))) := by
  have h := pairEndpoint_nested_square Y U V U (U ∪ V) Set.subset_union_left
    hU (hU.union hV) q (supportPairLeft Y U V) (supportPairUnion Y U V)
    (fun K => ⟨(K,⟨⟨∅,isCompact_empty⟩,Set.empty_subset V⟩),le_rfl⟩) (supportPairUnion_cofinal Y U V hU hV) p
    (show _ from Set.subset_union_left) x
  have hx := LinearMap.congr_fun (pairDifference_inl Y U V q p) x
  have he := congrArg (fun y => pairUnionIntrinsicEquiv Y U V hU hV q
    (pairEndpointOf Y U V (U ∪ V) q (supportPairUnion Y U V) p y)) hx
  exact he.trans h.symm

theorem pairRightUnion_extension_stage (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (p : SupportPairIndex Y U V) (x : AmbientDiagramStage Y V q (supportPairRight Y U V p)) :
    pairUnionIntrinsicEquiv Y U V hU hV q
      (pairEndpointOf Y U V (U ∪ V) q (supportPairUnion Y U V) p
        (pairDifference Y U V q p (pairInr Y U V q p x))) =
    -(openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q
      (pairRightIntrinsicEquiv Y U V hV q (pairEndpointOf Y U V V q (supportPairRight Y U V) p x))) := by
  have h := pairEndpoint_nested_square Y U V V (U ∪ V) Set.subset_union_right
    hV (hU.union hV) q (supportPairRight Y U V) (supportPairUnion Y U V)
    (fun K => ⟨(⟨⟨∅,isCompact_empty⟩,Set.empty_subset U⟩,K),le_rfl⟩) (supportPairUnion_cofinal Y U V hU hV) p
    (show _ from Set.subset_union_right) x
  have hx := LinearMap.congr_fun (pairDifference_inr Y U V q p) x
  have he := congrArg (fun y => pairUnionIntrinsicEquiv Y U V hU hV q
    (pairEndpointOf Y U V (U ∪ V) q (supportPairUnion Y U V) p y)) hx
  simp only [LinearMap.neg_apply,map_neg] at he
  exact he.trans (congrArg Neg.neg h.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

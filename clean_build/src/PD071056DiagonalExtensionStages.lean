import PD071056EndpointNestedSquare
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

theorem pairInterLeft_extension_stage (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (p : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y (U ∩ V) q (supportPairInter Y U V p)) :
    openSupportExtension Y (show U ∩ V ⊆ U from Set.inter_subset_left) (hU.inter hV) hU q
      (pairInterIntrinsicEquiv Y U V hU hV q (pairEndpointOf Y U V (U ∩ V) q (supportPairInter Y U V) p x)) =
    pairLeftIntrinsicEquiv Y U V hU q
      (pairEndpointOf Y U V U q (supportPairLeft Y U V) p
        (pairFst Y U V q p (pairDiagonal Y U V q p x))) := by
  have h := pairEndpoint_nested_square Y U V (U ∩ V) U Set.inter_subset_left
    (hU.inter hV) hU q (supportPairInter Y U V) (supportPairLeft Y U V)
    (supportPairInter_cofinal Y U V) (fun K => ⟨(K,⟨⟨∅,isCompact_empty⟩,Set.empty_subset V⟩),le_rfl⟩) p
    (show _ from Set.inter_subset_left) x
  have hx := LinearMap.congr_fun (pairDiagonal_fst Y U V q p) x
  exact h.trans (congrArg (fun y => pairLeftIntrinsicEquiv Y U V hU q
    (pairEndpointOf Y U V U q (supportPairLeft Y U V) p y)) hx.symm)

theorem pairInterRight_extension_stage (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
    (p : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y (U ∩ V) q (supportPairInter Y U V p)) :
    openSupportExtension Y (show U ∩ V ⊆ V from Set.inter_subset_right) (hU.inter hV) hV q
      (pairInterIntrinsicEquiv Y U V hU hV q (pairEndpointOf Y U V (U ∩ V) q (supportPairInter Y U V) p x)) =
    pairRightIntrinsicEquiv Y U V hV q
      (pairEndpointOf Y U V V q (supportPairRight Y U V) p
        (pairSnd Y U V q p (pairDiagonal Y U V q p x))) := by
  have h := pairEndpoint_nested_square Y U V (U ∩ V) V Set.inter_subset_right
    (hU.inter hV) hV q (supportPairInter Y U V) (supportPairRight Y U V)
    (supportPairInter_cofinal Y U V) (fun K => ⟨(⟨⟨∅,isCompact_empty⟩,Set.empty_subset U⟩,K),le_rfl⟩) p
    (show _ from Set.inter_subset_right) x
  have hx := LinearMap.congr_fun (pairDiagonal_snd Y U V q p) x
  exact h.trans (congrArg (fun y => pairRightIntrinsicEquiv Y U V hV q
    (pairEndpointOf Y U V V q (supportPairRight Y U V) p y)) hx.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

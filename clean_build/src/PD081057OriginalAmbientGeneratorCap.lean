import PD081057LocalGradedCompactReadback

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- Read the already defined compact cap on the actual ambient diagram
generator. Its finite support is exactly K; the preimage witness is used
only to read back inverse excision, not to choose a new support. -/
theorem actual_local_graded_cap_ambient_generator
    (Y : TopCat.{0}) [T2Space Y] (W : Set Y) (hW : IsOpen W) (p q : ℕ)
    (v : (awQChains Y).homology (p+q)) (K : AmbientSupportIndex Y W)
    (x : AmbientDiagramStage Y W p K) :
    actualLocalGradedCompactCap Y W hW p q v
      ((intrinsicAmbientDiagramEquiv Y W hW p).symm (ambientDiagramOf Y W p K x)) =
    (actualLocalGradedSupportClass Y K.val.val W K.val.property.isClosed hW K.property p q x).hom v := by
  have hK : ∃ L : CompactSupportIndex (TopCat.of W), ambientSupportImage Y W L = K :=
    ⟨ambientSupportPreimage Y W K, ambientSupportImage_preimage Y W K⟩
  obtain ⟨L,rfl⟩ := hK
  let z : SupportStage (TopCat.of W) coeff p L := (intrinsicRestriction Y W L p).hom x
  have hx := ConcreteCategory.congr_hom (intrinsic_restrict_extension Y W hW L p) x
  change (intrinsicCompactExtension Y W hW L p).hom z = x at hx
  let E := intrinsicAmbientDiagramEquiv Y W hW p
  have hE : E (compactSupportOf (TopCat.of W) coeff p L z) =
      ambientDiagramOf Y W p (ambientSupportImage Y W L) x := by
    calc
      E (compactSupportOf (TopCat.of W) coeff p L z) =
          ambientImageOf Y W p L ((intrinsicCompactExtension Y W hW L p).hom z) :=
        intrinsicAmbientDiagramEquiv_image Y W hW p L z
      _ = ambientImageOf Y W p L x := congrArg (ambientImageOf Y W p L) hx
      _ = ambientDiagramOf Y W p (ambientSupportImage Y W L) x := rfl
  have hre : E.symm (ambientDiagramOf Y W p (ambientSupportImage Y W L) x) =
      compactSupportOf (TopCat.of W) coeff p L z := by
    apply E.injective
    exact (E.apply_symm_apply _).trans hE.symm
  change actualLocalGradedCompactCap Y W hW p q v
    (E.symm (ambientDiagramOf Y W p (ambientSupportImage Y W L) x)) = _
  rw [hre, actual_local_graded_compact_representative, hx]
  rfl

/-- Exact cofinal endpoint readback; the pair index and its chosen union or
intersection support are unchanged. -/
theorem actual_local_graded_cap_pair_generator
    (Y : TopCat.{0}) [T2Space Y] (U V W : Set Y) (hW : IsOpen W) (p q : ℕ)
    (v : (awQChains Y).homology (p+q))
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W)
    (hφ : ∀ K, ∃ i, K ≤ φ i) (i : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y W p (φ i)) :
    actualLocalGradedCompactCap Y W hW p q v
      (pairEndpointIntrinsicEquiv Y U V W hW p φ hφ (pairEndpointOf Y U V W p φ i x)) =
    (actualLocalGradedSupportClass Y (φ i).val.val W (φ i).val.property.isClosed hW
      (φ i).property p q x).hom v := by
  rw [pairEndpointIntrinsicEquiv_of]
  exact actual_local_graded_cap_ambient_generator Y W hW p q v (φ i) x

/-- The actual compact-support connecting map sends the original union
generator to the corresponding intersection generator of the same pair. -/
theorem actual_open_graded_boundary_pair_generator
    (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (p : ℕ) (i : SupportPairIndex Y U V)
    (x : AmbientDiagramStage Y (U ∪ V) p (supportPairUnion Y U V i)) :
    openMVBoundary Y U V hU hV p
      (pairUnionIntrinsicEquiv Y U V hU hV p
        (pairEndpointOf Y U V (U ∪ V) p (supportPairUnion Y U V) i x)) =
    pairInterIntrinsicEquiv Y U V hU hV (p+1)
      (pairEndpointOf Y U V (U ∩ V) (p+1) (supportPairInter Y U V) i
        (pairBoundary Y U V p i x)) := by
  let g := pairEndpointOf Y U V (U ∪ V) p (supportPairUnion Y U V) i x
  let E := pairUnionIntrinsicEquiv Y U V hU hV p
  let F := pairInterIntrinsicEquiv Y U V hU hV (p+1)
  change F (pairLimitBoundary Y U V p (E.symm (E g))) = _
  rw [E.symm_apply_apply]
  exact congrArg F (pairLimitBoundary_of Y U V p i x)

#print axioms actual_local_graded_cap_ambient_generator
#print axioms actual_local_graded_cap_pair_generator
#print axioms actual_open_graded_boundary_pair_generator

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

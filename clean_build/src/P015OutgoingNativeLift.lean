import P015OutgoingFullProduct

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceCapFilledCompact
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement
open GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- Any continuous native cap lift of this actual physical cap-flow path,
starting at the same literal original filled boundary point, equals our
full outgoing product graph. This includes the branch locus. -/
theorem outgoingFullProduct_eq_of_physicalPath (z : OutgoingProductCollar x d n)
    (K : C(unitInterval, CapFilledCarrier x d n))
    (h0 : K 0 = z.1.val.1)
    (hproj : ∀ t : unitInterval, (capBranchedProjection x d n (K t)).val =
      capSphereTimeMap x d (z.1.val.2, (t : ℝ) * z.2.val)) :
    (outgoingFullProductMap x d n z).val.2 = K 1 := by
  classical
  by_cases hq : z.1.val.2 ∈ range d.representative
  · apply capProjection_axis_fiber_unique x d n
    · rw [(outgoingFullProductMap x d n z).property, outgoingFullProductMap_parameter]
      exact outgoingCapPoint_axis x d _ hq
    · rw [(outgoingFullProductMap x d n z).property, outgoingFullProductMap_parameter]
      change capSphereTimeMap x d (z.1.val.2,z.2.val) = _
      exact (by simpa only [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul] using (hproj 1).symm)
  · let b : trueCapParam x d := (⟨z.1.val.2,hq⟩,z.2)
    let a := (outgoingRegularBoundaryEquiv x d n).symm ⟨z.1,hq⟩
    let i := outgoingRegularInitialReorder x d n (a,z.2)
    let cov := capCyclicCoverProjection_isCovering x d n
    let L := GG41CoverTransport.liftedHomotopy (capCyclicCoverProjection x d n) cov
      (actualCollarToBoundary x d)
    have hi : i.val.1 = b := by
      apply Prod.ext
      · apply Subtype.ext
        exact outgoingRegularBoundaryEquiv_symm_base x d n ⟨z.1,hq⟩
      · rfl
    have hinc : capCoverInclusion x d n a.val.1 = z.1.val.1 :=
      congrArg (fun q : OutgoingRegularBoundary x d n => q.val.val.1)
        ((outgoingRegularBoundaryEquiv x d n).apply_symm_apply ⟨z.1,hq⟩)
    have hnot (t : unitInterval) : (capBranchedProjection x d n (K t)).val ∉ sourceCapDivisor x d := by
      rw [hproj]
      exact (actualCollarTrace x d (t,b)).property
    have hrecon (t : unitInterval) :
        capCoverInclusion x d n (capCoverReadback x d n (K t)) = K t :=
      capCoverReadback_reconstruct x d n (K t) (hnot t)
    have cr : Continuous (fun t : unitInterval => capCoverReadback x d n (K t)) := by
      apply (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
      change Continuous (fun t : unitInterval => capCoverInclusion x d n (capCoverReadback x d n (K t)))
      simp only [hrecon]
      exact K.continuous
    have hrproj (t : unitInterval) : capCyclicCoverProjection x d n (capCoverReadback x d n (K t)) =
        actualCollarTrace x d (t,b) := by
      apply Subtype.ext
      apply Subtype.ext
      calc
        (capCyclicCoverProjection x d n (capCoverReadback x d n (K t))).val.val =
            (capBranchedProjection x d n (capCoverInclusion x d n (capCoverReadback x d n (K t)))).val := rfl
        _ = (capBranchedProjection x d n (K t)).val := congrArg (fun c => (capBranchedProjection x d n c).val) (hrecon t)
        _ = (actualCollarTrace x d (t,b)).val.val := hproj t
    have hLproj (t : unitInterval) : capCyclicCoverProjection x d n (L (t,i)) = actualCollarTrace x d (t,b) := by
      rw [show capCyclicCoverProjection x d n (L (t,i)) =
        actualCollarToBoundary x d (t,i.val.1) from
          GG41CoverTransport.liftedHomotopy_projection (capCyclicCoverProjection x d n) cov
            (actualCollarToBoundary x d) t i]
      rw [hi]
      rfl
    have hinit : capCoverReadback x d n (K 0) = L (0,i) := by
      rw [show L (0,i) = i.val.2 from
        GG41CoverTransport.liftedHomotopy_zero (capCyclicCoverProjection x d n) cov
          (actualCollarToBoundary x d) i]
      apply capCoverInclusion_injective x d n
      exact (hrecon 0).trans (h0.trans hinc.symm)
    have he := cov.eq_of_comp_eq cr
      (show Continuous (fun t : unitInterval => L (t,i)) by fun_prop)
      (funext (fun t => (hrproj t).trans (hLproj t).symm)) (0 : unitInterval) hinit
    have hf : (outgoingFullProductMap x d n z).val.2 = capCoverInclusion x d n (L (1,i)) := by
      rw [outgoingFullProductMap, dif_neg hq]
      rfl
    rw [hf, ← congrFun he 1]
    exact hrecon 1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

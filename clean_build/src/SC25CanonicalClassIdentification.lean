import SC25BoundaryUniqueness
import SC25OriginalThreeNonzero
import SC25CanonicalOutwardComparison
import SC25CorrectedGeneratorNormalization

/-! Canonical point coordinates can be used to evaluate the retained
original class only after this equality is proved from the same outward
boundary normalization. The public fundamental class is never replaced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem exists_original_canonicalComparison :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    ∃ i : GC01.ActualAuxiliaryDouble x d n hn → GC01.ActualDoubleGenerator x d n hn,
      let a := fun q => correctedGeneratorChart x d n hn
        (canonicalDoubleGenerators x d n hn) (canonicalDoubleGenerators_laws x d n hn) (i q) q
      ∃ ac : ∀ q, q ∈ (a q).source,
      ∃ v : PD06.AbsoluteH (GC01.ActualAuxiliaryDouble x d n hn) 4,
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac)
          ((PD06.absoluteToUnivSupport (GC01.ActualAuxiliaryDouble x d n hn) 4).hom.hom v) ∧
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac)
          ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
            (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom v) ∧
        rationalFundamental x d n hn =
          (PD06.clipToRelative x d n hn 4).hom
            ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
              (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom v) := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  obtain ⟨i,ac,v,full,pos,out⟩ := exists_canonicalOutwardComparison x d n hn
  refine ⟨i,ac,v,full,pos,?_⟩
  apply original_clip_eq_of_outward x d n hn originalThreeClass_rational_ne_zero
  obtain ⟨r,hr,f,G,hf,hc,hbottom,W,hi,hread⟩ := out (GC11.originalBoundaryAxisPoint x d n hn)
  exact ⟨r,hr,f,hf,hc,W.T,hi,hread⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

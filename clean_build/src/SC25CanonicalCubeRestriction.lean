import SC25CorrectedGeneratorNormalization
import SC25CanonicalCollar
import SC25IntegralSupportPush

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

 theorem generator_cube_support_restriction
    (Gen : GC01.ActualDoubleGenerator x d n hn →
      OpenPartialHomeomorph (GC01.ActualAuxiliaryDouble x d n hn) PD05.RawDoubleCoords)
    (law : GC01.ProducedGeneratorOrientationLaws x d n hn Gen (GC01.actualGC01Data x d n hn).atlas)
    (i : GC01.ActualAuxiliaryDouble x d n hn → GC01.ActualDoubleGenerator x d n hn)
    (ac : ∀ q, q ∈ (correctedGeneratorChart x d n hn
      Gen law (i q) q).source)
    (C : Set (GC01.ActualAuxiliaryDouble x d n hn))
    (cf : C ⊆ range (GC01.inclusion (GC01.actualBoundary x d n hn) true))
    (q : C) (j : GC01.ActualDoubleGenerator x d n hn)
    (hj : q.val ∈ (Gen j).source)
    (g : C(PD04.V 4,GC01.ActualAuxiliaryDouble x d n hn))
    (hg : MapsTo (⇑g) PD06.wall Cᶜ) (hgp : MapsTo (⇑g) PD06.wall {q.val}ᶜ)
    (s : ℤ)
    (inj : Function.Injective (PD05.supportRestriction 4
      (show ({q.val} : Set (GC01.ActualAuxiliaryDouble x d n hn)) ⊆ C from
        singleton_subset_iff.mpr q.property)))
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))) :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    PD05.positiveReadback 4 (PD05.trueFourPointOrientation
      (fun p => correctedGeneratorChart x d n hn Gen law (i p) p) ac) z →
    PD05.physicalChartToZero 4
      (correctedGeneratorChart x d n hn Gen law j q.val) q.val
      (correctedGeneratorChart_mem x d n hn Gen law j q.val hj)
      (integralRelativeHomologyMap 4 g hgp (s • PD06.wallCubeClass)) = PD04.literalFourClass →
    PD05.supportRestriction 4 cf z =
      (DG01.RationalCap.integerToRationalRelativeH Cᶜ 4).hom
        (integralRelativeHomologyMap 4 g hg (s • PD06.wallCubeClass)) := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  intro pos correct
  let a := fun p => correctedGeneratorChart x d n hn Gen law (i p) p
  have hi : q.val ∈ (Gen (i q.val)).source := by
    simpa [correctedGeneratorChart,PD05.signedNativePointChart,PD05.convertChartModel]
      using ac q.val
  have heq := correctedGeneratorChart_normalization_eq x d n hn Gen law
    (i q.val) j q.val hi hj
  apply PD06.originalPositiveRestriction_from_onePoint a ac cf q inj z pos
    (integralRelativeHomologyMap 4 g hg (s • PD06.wallCubeClass))
  have hpush := integralSupportRestriction_push 4 PD06.wall C q g hg hgp
    (s • PD06.wallCubeClass)
  rw [hpush]
  exact (congrArg (fun L => L
    (integralRelativeHomologyMap 4 g hgp (s • PD06.wallCubeClass))) heq).trans correct

/-- The canonical specialization is an application of the proved general
same-generator theorem, preserving all native maps and hypotheses. -/
abbrev canonical_cube_support_restriction :=
  generator_cube_support_restriction x d n hn
    (canonicalDoubleGenerators x d n hn) (canonicalDoubleGenerators_laws x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

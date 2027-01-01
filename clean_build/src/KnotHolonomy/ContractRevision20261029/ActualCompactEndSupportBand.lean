import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch

/-! A compact ambient band contains the physical support of an original
compact time cutoff. The full sphere, including its knot, is used, so
the band is closed in the actual completed ambient manifold. No end
properness hypothesis or altered physical support is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualCompactEndSupportBand
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

theorem exists_actualCompactCutoffEndBand
    (side : Bool) (chi : ℝ → ℝ) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    ∃ C : Set (Completion.Ambient disk), IsCompact C ∧
      (∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
        (nativeProductEndPoint S.completion side p).val ∈ C) ∧
      (∀ q : ASDGeometry.Complement S.completion, q.val ∈ C → q ∈ actualPhysicalTailSet S side) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI : CompactSpace (tsupport chi) := isCompact_iff_compactSpace.mp hc.isCompact
  let t : tsupport chi → Completion.PositiveTime := fun x => ⟨x.val,by
    change (0 : ℝ) < x.val
    exact lt_trans zero_lt_one (hs x.property)⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  let f : UnitS3 × tsupport chi → Completion.Ambient disk :=
    fun p => ASDGeometry.openEndMap (d := disk) side (p.1,t p.2)
  have hf : Continuous f := (actualOpenEnd_isOpenEmbedding S.completion side).continuous.comp
    (continuous_fst.prodMk (ht.comp continuous_snd))
  refine ⟨range f,isCompact_range hf,?_,?_⟩
  · intro p hp
    refine ⟨(p.1.val,⟨p.2.val,hp⟩),?_⟩
    rfl
  · intro q hq
    obtain ⟨p,hp⟩ := hq
    let pp : UnitS3 × Completion.PositiveTime := (p.1,t p.2)
    have hpp : ASDGeometry.openEndMap (d := disk) side pp = q.val := hp
    have hoff : ASDGeometry.openEndMap (d := disk) side pp ∉ range (Completion.surfaceMap disk) := by
      rw [hpp]
      exact q.property
    let bp := ASDGeometry.endBoundaryPoint S.completion side pp hoff
    refine ⟨(bp,pp.2),hs p.2.property,?_⟩
    apply Subtype.ext
    exact hpp

#print axioms exists_actualCompactCutoffEndBand
end KnotHolonomy.ContractRevision20261029.ActualCompactEndSupportBand
end

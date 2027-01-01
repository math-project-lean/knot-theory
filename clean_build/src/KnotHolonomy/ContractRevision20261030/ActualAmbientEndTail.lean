import KnotHolonomy.ContractRevision20261029.ActualCompactEndSupportBand

/-!
The original open end tail as an open subset of the COMPLETED ambient
manifold, including its knot axis.  Its restriction to the original
complement is exactly the already used actualPhysicalTailSet.

The compact-band companion retains the literal UnitS3 times compact time
support witness from ActualCompactEndSupportBand and additionally records
that the entire ambient band, including the axis, lies in this open tail.
No properness, changed end map, or new geometric condition is introduced.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension

variable {K : Representative} {disk : ImmersedDisk K}

/-- The same original tail, with the ambient knot retained. -/
def actualAmbientEndTail (G : Completion.Geometry disk) (side : Bool) :
    Set (Completion.Ambient disk) :=
  ASDGeometry.openEndMap (d := disk) side ''
    {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val}

theorem actualAmbientEndTail_isOpen (G : Completion.Geometry disk) (side : Bool) :
    IsOpen (actualAmbientEndTail G side) := by
  apply (actualOpenEnd_isOpenEmbedding G side).isOpenMap
  exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega)

theorem mem_actualAmbientEndTail_iff
    (side : Bool) (q : ASDGeometry.Complement S.completion) :
    q.val ∈ actualAmbientEndTail S.completion side ↔ q ∈ actualPhysicalTailSet S side := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hoff : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
      rw [he]
      exact q.property
    let bp := ASDGeometry.endBoundaryPoint S.completion side p hoff
    refine ⟨(bp,p.2),hp,?_⟩
    apply Subtype.ext
    exact he
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1.val,p.2),hp,rfl⟩

/-- The same compact full-sphere band used previously, now with its
ambient tail containment retained for the normal-axis Green patch. -/
theorem exists_actualCompactCutoffAmbientEndBand
    (side : Bool) (chi : ℝ → ℝ) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    ∃ C : Set (Completion.Ambient disk), IsCompact C ∧
      (∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
        (nativeProductEndPoint S.completion side p).val ∈ C) ∧
      C ⊆ actualAmbientEndTail S.completion side ∧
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
  have htail : range f ⊆ actualAmbientEndTail S.completion side := by
    rintro q ⟨p,rfl⟩
    exact ⟨(p.1,t p.2),hs p.2.property,rfl⟩
  refine ⟨range f,isCompact_range hf,?_,htail,?_⟩
  · intro p hp
    exact ⟨(p.1.val,⟨p.2.val,hp⟩),rfl⟩
  · intro q hq
    exact (mem_actualAmbientEndTail_iff S side q).mp (htail hq)

#print axioms actualAmbientEndTail_isOpen
#print axioms mem_actualAmbientEndTail_iff
#print axioms exists_actualCompactCutoffAmbientEndBand
end KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail
end

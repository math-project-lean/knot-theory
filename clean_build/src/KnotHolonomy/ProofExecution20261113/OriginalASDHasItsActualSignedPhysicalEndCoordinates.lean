import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports

noncomputable section
open Set MeasureTheory Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
universe u

def ExpectedOriginalASDHasItsActualSignedPhysicalEndCoordinates : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    ∃ (signedR : P → ℝ) (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      Measurable signedR ∧
      (∀ e, Continuous (r e) ∧ Measurable (r e)) ∧
      (∀ e p, r e p = actualCompletedHeight disk p.val) ∧
      (∀ e, IsOpen (endRegion e)) ∧
      Disjoint (endRegion false) (endRegion true) ∧
      (∀ e p, p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) ∧
      (∀ e (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) ∧
      (∀ e p, p ∈ endRegion e → signedR p = ASDGeometry.endTimeSign e * r e p) ∧
      (∀ p, p ∉ endRegion false → p ∉ endRegion true → signedR p = 0) ∧
      (∀ (e : Bool) (a b : ℝ), IsOpen (endRegion e ∩ (r e) ⁻¹' Ioo a b)) ∧
      (∀ (e : Bool) (R : ℝ), IsOpen (endRegion e ∩ (r e) ⁻¹' Ioi R))

/-- Two positive representatives of one attached point have the same boundary
point. The inner and outer collars cannot furnish that same point. -/
private theorem actual_open_end_ranges_disjoint {K : Representative} (disk : ImmersedDisk K) :
    Disjoint (range (ASDGeometry.openEndMap (d := disk) false))
      (range (ASDGeometry.openEndMap (d := disk) true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨inner, rfl⟩ ⟨outer, h⟩
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at h
  have hPositive : (0 : ℝ) < outer.2.val := outer.2.property
  have hRepresentative := positive_attachment_representative_is_unique
    (Completion.AmbientBoundary disk) (Quotient.exact h) hPositive
  have hBoundary : Completion.outerBoundary disk outer.1 = Completion.innerBoundary disk inner.1 :=
    congrArg Prod.fst (Sum.inr.inj hRepresentative)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint disk))
    ⟨(outer.1, globalCollarTimeZero disk), rfl⟩
    ⟨(inner.1, globalCollarTimeZero disk), (congrArg Subtype.val hBoundary).symm⟩

/-- The signed function reads the original outward height on each actual end
past time one, with the original sign of that end. -/
theorem the_original_asd_has_its_actual_signed_physical_end_coordinates :
    ExpectedOriginalASDHasItsActualSignedPhysicalEndCoordinates.{u} := by
  intro K disk ν omega S
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let r : Bool → P → ℝ := fun _ p => actualCompletedHeight disk p.val
  let endRegion : Bool → Set P := fun e =>
    (Subtype.val : P → Completion.Ambient disk) ⁻¹'
      (ASDGeometry.openEndMap (d := disk) e ''
        {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
  let signedR : P → ℝ := fun p =>
    if p ∈ endRegion false then ASDGeometry.endTimeSign false * r false p
    else if p ∈ endRegion true then ASDGeometry.endTimeSign true * r true p
    else 0
  have hEmbedding (e : Bool) :
      Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hOpen (e : Bool) : IsOpen (endRegion e) :=
    ((hEmbedding e).isOpenMap _
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).preimage
      continuous_subtype_val
  have hRead (e : Bool) (p : P) : p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p := by
    constructor
    · rintro ⟨z, ht, hp⟩
      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) :=
        fun h => p.property (hp ▸ h)
      exact ⟨z, hz, ht, Subtype.ext hp⟩
    · rintro ⟨z, hz, ht, rfl⟩
      exact ⟨z, ht, rfl⟩
  have hDisjoint : Disjoint (endRegion false) (endRegion true) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨inner, _, hInner⟩ ⟨outer, _, hOuter⟩
    exact (Set.disjoint_left.mp (actual_open_end_ranges_disjoint disk))
      ⟨inner, hInner⟩ ⟨outer, hOuter⟩
  have hContinuous (e : Bool) : Continuous (r e) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hMeasurable (e : Bool) : Measurable (r e) := (hContinuous e).measurable
  have hSignedBranch (e : Bool) :
      Measurable (fun p : P => ASDGeometry.endTimeSign e * r e p) :=
    measurable_const.mul (hMeasurable e)
  have hSigned : Measurable signedR :=
    Measurable.ite (hOpen false).measurableSet (hSignedBranch false)
      (Measurable.ite (hOpen true).measurableSet (hSignedBranch true) measurable_const)
  refine ⟨signedR, endRegion, r, hSigned, fun e => ⟨hContinuous e, hMeasurable e⟩,
    fun _ _ => rfl, hOpen, hDisjoint, hRead, ?_, ?_, ?_, ?_, ?_⟩
  · intro e z _ _
    exact actualCompletedHeight_openEnd disk e z
  · intro e p hp
    cases e
    · exact ite_eq_left hp
    · have hOff : p ∉ endRegion false := fun h => Set.disjoint_left.mp hDisjoint h hp
      exact (ite_eq_right hOff).trans (ite_eq_left hp)
  · intro p hFalse hTrue
    exact (ite_eq_right hFalse).trans (ite_eq_right hTrue)
  · intro e a b
    exact (hOpen e).inter (isOpen_Ioo.preimage (hContinuous e))
  · intro e R
    exact (hOpen e).inter (isOpen_Ioi.preimage (hContinuous e))

end KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates

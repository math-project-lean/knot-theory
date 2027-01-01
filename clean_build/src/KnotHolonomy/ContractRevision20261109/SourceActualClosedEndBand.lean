import KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification

/-!
Actual compact positive-time bands in the unchanged completed ambient and
singular surface. Compactness uses the literal end parametrization on the
compact sphere/circle times a closed real interval. No compactness of the
punctured end, arbitrary normal-chart inverse image, or maximal flow is
asserted. These are the full-axis geometric compact sets for finite covers.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261109.SourceActualClosedEndBand
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceActualCollarIdentification

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (side : Bool) (a b : ℝ)

def positiveTimeBand : Set Completion.PositiveTime :=
  {t | t.val ∈ Icc a b}

theorem positiveTimeBand_isCompact (ha : 0 < a) :
    IsCompact (positiveTimeBand a b) := by
  let f : Icc a b → Completion.PositiveTime :=
    fun t => ⟨t.val,lt_of_lt_of_le ha t.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have heq : range f = positiveTimeBand a b := by
    ext t
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro ht
      exact ⟨⟨t.val,ht⟩,Subtype.ext rfl⟩
  rw [← heq]
  exact isCompact_range hf

/-- Literal complete ambient band, with the singular circle included. -/
def actualClosedEndBand : Set (Completion.Ambient disk) :=
  ASDGeometry.openEndMap (d := disk) side ''
    (univ ×ˢ positiveTimeBand a b)

include G in
theorem actualClosedEndBand_isCompact (ha : 0 < a) :
    IsCompact (actualClosedEndBand (disk := disk) side a b) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (isCompact_univ.prod (positiveTimeBand_isCompact a b ha)).image
    (actualOpenEnd_isImmersion G side).contMDiff.continuous

theorem mem_actualClosedEndBand_iff (q : Completion.Ambient disk) :
    q ∈ actualClosedEndBand (disk := disk) side a b ↔
      q ∈ actualEndOpen G side ∧ actualAttachedTime disk q ∈ Icc a b := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨⟨p,rfl⟩,?_⟩
    rw [actualAttachedTime_openEnd_all]
    exact hp.2
  · rintro ⟨⟨p,hp⟩,ht⟩
    refine ⟨p,⟨mem_univ _,?_⟩,hp⟩
    rw [← hp,actualAttachedTime_openEnd_all] at ht
    exact ht

/-- Literal compact piece of the original singular end, parametrized by
its original Circle and the same closed positive-time interval. -/
def actualClosedSurfaceEndBand : Set (Completion.Surface disk) :=
  actualOpenSurfaceEnd disk side '' (univ ×ˢ positiveTimeBand a b)

include G in
theorem actualClosedSurfaceEndBand_isCompact (ha : 0 < a) :
    IsCompact (actualClosedSurfaceEndBand (disk := disk) side a b) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (isCompact_univ.prod (positiveTimeBand_isCompact a b ha)).image
    (actualOpenSurfaceEnd_contMDiff G side).continuous

theorem actualClosedSurfaceEndBand_mapsTo :
    MapsTo (Completion.surfaceMap disk)
      (actualClosedSurfaceEndBand (disk := disk) side a b)
      (actualClosedEndBand (disk := disk) side a b) := by
  rintro x ⟨p,hp,rfl⟩
  rw [actualOpenSurfaceEnd_ambient]
  exact ⟨((if side then K p.1 else unknotRepresentative p.1),p.2),
    ⟨mem_univ _,hp.2⟩,rfl⟩

include G in
/-- Every prescribed open neighborhood of the actual compact singular
band admits a finite subcover. This is the genuine full surface carrier,
not a finite list postulated as an extra input. -/
theorem actualClosedSurfaceEndBand_finite_subcover (ha : 0 < a)
    {ι : Type*} (U : ι → Set (Completion.Surface disk))
    (hU : ∀ i, IsOpen (U i))
    (hcover : actualClosedSurfaceEndBand (disk := disk) side a b ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, actualClosedSurfaceEndBand (disk := disk) side a b ⊆ ⋃ i ∈ t, U i :=
  (actualClosedSurfaceEndBand_isCompact G side a b ha).elim_finite_subcover U hU hcover

universe u
variable {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} disk nu omega)

/-- Actual physical target of one of the original normal charts, restricted
back to the same embedded singular surface. -/
def actualChartSurfacePatch (s : Completion.Surface disk) : Set (Completion.Surface disk) :=
  Completion.surfaceMap disk ⁻¹' (S.atlas.charts s).chart.chart.target

theorem actualChartSurfacePatch_isOpen (s : Completion.Surface disk) :
    IsOpen (actualChartSurfacePatch S s) := by
  letI := S.completion.ambientCharts
  letI := S.completion.surfaceCharts
  exact (S.atlas.charts s).chart.chart.open_target.preimage
    S.completion.surfaceEmbedding.contMDiff.continuous

theorem mem_actualChartSurfacePatch_self (s : Completion.Surface disk) :
    s ∈ actualChartSurfacePatch S s := S.atlas.covers_surface s

/-- The original atlas itself supplies the finite cover of the actual
closed singular band. No finite-chart cover is promoted to an input. -/
theorem actualClosedSurfaceEndBand_exists_finite_original_charts (ha : 0 < a) :
    ∃ t : Finset (Completion.Surface disk),
      actualClosedSurfaceEndBand (disk := disk) side a b ⊆
        ⋃ s ∈ t, actualChartSurfacePatch S s := by
  apply actualClosedSurfaceEndBand_finite_subcover S.completion side a b ha
    (actualChartSurfacePatch S) (actualChartSurfacePatch_isOpen S)
  intro s _hs
  exact mem_iUnion.mpr ⟨s,mem_actualChartSurfacePatch_self S s⟩

#print axioms positiveTimeBand_isCompact
#print axioms actualClosedEndBand_isCompact
#print axioms actualClosedSurfaceEndBand_isCompact
#print axioms actualClosedSurfaceEndBand_finite_subcover
#print axioms actualClosedSurfaceEndBand_exists_finite_original_charts
end KnotHolonomy.ContractRevision20261109.SourceActualClosedEndBand
end

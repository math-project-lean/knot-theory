import P015OutgoingBoundaryProductDensity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG41Original GG41Product GG41ProductMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- The unchanged original cap volume pulled back by the actual whole accepted
product collar, including all filled axes and sheets. -/
def outgoingPulledCollarMeasure : Measure (OutgoingBoundary x d n × outgoingSmallTime B.gamma) :=
  Measure.comap (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le) B.sigma

theorem outgoingPulledCollarMeasure_apply
    (Q : Set (OutgoingBoundary x d n × outgoingSmallTime B.gamma)) :
    outgoingPulledCollarMeasure x d n S hn anchor B Q =
      B.sigma (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le '' Q) :=
  (outgoingAcceptedProductCap_isOpenEmbedding x d n hn B.gamma B.gamma_lt_width.le).measurableEmbedding.comap_apply
    B.sigma Q

variable
    (hrect : ∀ (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord)
      (A : Set (outgoingSmallTime B.gamma)), MeasurableSet U → MeasurableSet A →
      U ⊆ (outgoingFixedBoundaryChart x d n hn i).target →
      outgoingPulledCollarMeasure x d n S hn anchor B
        (((outgoingFixedBoundaryChart x d n hn i).symm '' U) ×ˢ A) =
      sameOutgoingBoundaryMeasure x d n S hn anchor B
        ((outgoingFixedBoundaryChart x d n hn i).symm '' U) * outgoingAcceptedRawTimeMeasure B.gamma A)

include hrect

theorem outgoingPulledCollarMeasure_restrict_fixed
    (i : OutgoingChartIndex x d n hn) :
    (outgoingPulledCollarMeasure x d n S hn anchor B).restrict
      ((outgoingFixedBoundaryChart x d n hn i).source ×ˢ univ) =
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).restrict
        (outgoingFixedBoundaryChart x d n hn i).source).prod (outgoingAcceptedRawTimeMeasure B.gamma) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  symm
  apply Measure.prod_eq
  intro A T hA hT
  let e := outgoingFixedBoundaryChart x d n hn i
  let U := e '' (A∩e.source)
  have hU : MeasurableSet U :=
    measurableSet_partialChart_image e _ (hA.inter e.open_source.measurableSet) inter_subset_right
  have hUt : U⊆e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_source hy.2
  have hY : e.symm '' U=A∩e.source := by
    ext y
    constructor
    · rintro ⟨q,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv hz.2] using hz
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv hy.2⟩
  rw [Measure.restrict_apply (hA.prod hT),Measure.restrict_apply hA]
  have hset : (A ×ˢ T) ∩ (e.source ×ˢ univ)=(A∩e.source) ×ˢ T := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_univ,and_true]
    tauto
  change outgoingPulledCollarMeasure x d n S hn anchor B ((A ×ˢ T) ∩ (e.source ×ˢ univ)) = _
  rw [hset,← hY]
  exact hrect i U T hU hT hUt

theorem outgoingPulledCollarMeasure_eq_product_of_rectangles :
    outgoingPulledCollarMeasure x d n S hn anchor B =
      (sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma) := by
  classical
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  let U := fun i : OutgoingChartIndex x d n hn => (outgoingFixedBoundaryChart x d n hn i).source ×ˢ
    (univ : Set (outgoingSmallTime B.gamma))
  have hlocal : ∀ i, (outgoingPulledCollarMeasure x d n S hn anchor B).restrict (U i) =
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)).restrict (U i) := by
    intro i
    rw [show U i = (outgoingFixedBoundaryChart x d n hn i).source ×ˢ
      (univ : Set (outgoingSmallTime B.gamma)) from rfl,
      ← Measure.prod_restrict,Measure.restrict_univ]
    exact outgoingPulledCollarMeasure_restrict_fixed x d n S hn anchor B hrect i
  have hcover : (⋃ i, U i)=univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨i,hi⟩ := outgoingFixedBoundaryChart_cover x d n hn p.1
    exact mem_iUnion.mpr ⟨i,hi,mem_univ p.2⟩
  have h := Measure.restrict_iUnion_congr.mpr hlocal
  simpa only [hcover,Measure.restrict_univ] using h

theorem sameOutgoingMetricVolume_product_pushforward_of_rectangles :
    Measure.map (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma)) =
    B.sigma.restrict (range (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le)) := by
  rw [← outgoingPulledCollarMeasure_eq_product_of_rectangles x d n S hn anchor B hrect,
    outgoingPulledCollarMeasure,
    (outgoingAcceptedProductCap_isOpenEmbedding x d n hn B.gamma B.gamma_lt_width.le).measurableEmbedding.map_comap]

#print axioms sameOutgoingMetricVolume_product_pushforward_of_rectangles

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure

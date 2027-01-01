import Original1049SameC0
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G

open Geometry.GG01

open Geometry.GG06.Rescue809
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

/-- The original finite native atlas has a measurable, pairwise disjoint
refinement subordinate to its literal projected open chart images. -/
theorem selected1103_actual_finite_atlas_borel_refinement
    (hn : 0 < n) (D : GG07Data x d n S hn) :
    ∃ F : Fin D.charts.finite.size → Set (ActualTwoCapAttachment x d S.completion),
      (∀ i, MeasurableSet (F i)) ∧
      (∀ i, F i ⊆ (D.charts.chart i).projection '' (D.charts.chart i).domain) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (⋃ i, F i) = univ := by
  classical
  let I := Fin D.charts.finite.size
  let O (i : I) := (D.charts.chart i).projection '' (D.charts.chart i).domain
  let Prev (i j : I) : Set (ActualTwoCapAttachment x d S.completion) :=
    if j < i then O j else ∅
  let F (i : I) := O i \ ⋃ j, Prev i j
  have o (i : I) : IsOpen (O i) :=
    (D.charts.chart i).projection_open _ (D.charts.chart i).domain_open (Subset.rfl)
  have prev (i j : I) : MeasurableSet (Prev i j) := by
    by_cases e : j < i
    · simpa only [Prev, ite_eq_left e] using (o j).measurableSet
    · simpa only [Prev, ite_eq_right e] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set (ActualTwoCapAttachment x d S.completion)))
  have sub (i : I) : F i ⊆ O i := fun _ hy => hy.1
  have separated (i j : I) (lt : i < j) : Disjoint (F i) (F j) := by
    refine Set.disjoint_left.mpr ?_
    intro y hyi hyj
    have hp : y ∈ Prev j i := by
      rw [show Prev j i = O i from ite_eq_left lt]
      exact sub i hyi
    exact hyj.2 (mem_iUnion.mpr ⟨i,hp⟩)
  refine ⟨F,fun i => (o i).measurableSet.diff (MeasurableSet.iUnion (prev i)),sub,?_,?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact separated i j lt
    · exact (separated j i gt).symm
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨i,v,hv,hvY⟩ := D.charts.covers y
    have ex : ∃ n : ℕ, ∃ j : I, j.val = n ∧ y ∈ O j :=
      ⟨i.val,i,rfl,⟨v,hv,hvY⟩⟩
    obtain ⟨j,hj,hy⟩ := Nat.find_spec ex
    refine mem_iUnion.mpr ⟨j,hy,?_⟩
    intro hu
    obtain ⟨l,hl⟩ := mem_iUnion.mp hu
    by_cases hlt : l < j
    · have hlO : y ∈ O l := by
        rwa [show Prev j l = O l from ite_eq_left hlt] at hl
      have hmin : Nat.find ex ≤ l.val := Nat.find_min' ex ⟨l,rfl,hlO⟩
      have hlv : l.val < j.val := hlt
      rw [hj] at hlv
      exact (Nat.not_lt_of_ge hmin) hlv
    · rw [show Prev j l = ∅ from ite_eq_right hlt] at hl
      exact hl

#print axioms selected1103_actual_finite_atlas_borel_refinement
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P012WholeGlobalParallelFrame
import P012IncomingClockDomain
import P012IncomingAxisFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG26CanonicalFibre
open Geometry.GG14 Geometry.GG16
open Window812
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  (g : ∀ _z : CapFilledCarrier x d n,KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 →L[ℝ] ℝ)
  (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


variable (s : Completion.Surface d.disk) {a : axisPlane} {δ : ℝ}
  {L : C(axisBox a δ,IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a δ L)

local instance p012WholePhysicalRegularity_endNorm : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance p012WholePhysicalRegularity_endSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace

/-- Ambient representative of the actual whole physical frame in the original
native coordinates. Its claims are on the original open beta-collar domain. -/
def incomingWholePhysicalRepresentative (v : V S hS hAb anchor) (t : Model 4) : AdjointModel := by
  classical
  exact if ht : t∈Metric.ball (a : Model 4) D.radius then
    if below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β then
      (D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
        x d S hS anchor hR hAb
        (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
          (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩) v)
    else 0
  else 0

theorem incomingWholePhysicalRepresentative_read (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D v t=
      D.X t ((initialFrame S hS hAb anchor).symm v) := by
  classical
  simp only [incomingWholePhysicalRepresentative,dif_pos ht,dif_pos below]
  exact GG27WholeOriginalFrame_incoming_original_X x d S hS hAb hPositive anchor D20 g β D5 hR s D t ht below v

theorem incomingWholePhysicalRepresentative_germ (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D v
      =ᶠ[𝓝 t] (fun y => D.X y ((initialFrame S hS hAb anchor).symm v)) := by
  filter_upwards [D.originalClockDomain_germ x d S hS anchor hR hAb s β t ht below] with y hy
  obtain ⟨hy,hb⟩ := hy
  exact incomingWholePhysicalRepresentative_read x d S hS hAb hPositive anchor D20 g β D5 hR s D y hy hb v

/-- Parallelism differentiates the actual whole physical frame's coordinate
representative, for every real tangent direction in the original beta-domain. -/
theorem GG27WholeOriginalFrame_incoming_physical_all_slots (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (w : Model 4) (v : V S hS hAb anchor) :
    fderiv ℝ (incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D v) t w +
      referenceCoverCoefficients S hS s t w
        (incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D v t)=0 := by
  have same := incomingWholePhysicalRepresentative_germ x d S hS hAb hPositive anchor D20 g β D5 hR s D t ht below v
  rw [same.fderiv_eq,incomingWholePhysicalRepresentative_read x d S hS hAb hPositive anchor D20 g β D5 hR s D t ht below v]
  exact D.referencePDE t ht w _

theorem incomingWholePhysicalRepresentative_joint_germ (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    (fun z : Model 4 × V S hS hAb anchor =>
      incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1)
      =ᶠ[𝓝 (t,v)] (fun z => D.X z.1 ((initialFrame S hS hAb anchor).symm z.2)) := by
  have neigh := ((D.originalClockDomain_isOpen x d S hS anchor hR hAb s β).prod isOpen_univ).mem_nhds
    (show (t,v)∈D.originalClockDomain x d S hS anchor hR hAb s β ×ˢ (univ : Set (V S hS hAb anchor)) from
      ⟨⟨ht,below⟩,mem_univ _⟩)
  filter_upwards [neigh] with z hz
  obtain ⟨hy,hb⟩ := hz.1
  exact incomingWholePhysicalRepresentative_read x d S hS hAb hPositive anchor D20 g β D5 hR s D z.1 hy hb z.2

/-- All finite base/clock/fibre jets of the actual whole frame are the original
smooth parallel X jets, on the literal open D5 clock domain. -/
theorem GG27WholeOriginalFrame_incoming_physical_joint_smooth_and_jets
    (order : ℕ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (v : V S hS hAb anchor) :
    ContDiffAt ℝ ∞ (fun z : Model 4 × V S hS hAb anchor =>
      incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1) (t,v) ∧
    iteratedFDeriv ℝ order (fun z : Model 4 × V S hS hAb anchor =>
      incomingWholePhysicalRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1) (t,v)=
    iteratedFDeriv ℝ order (fun z : Model 4 × V S hS hAb anchor =>
      D.X z.1 ((initialFrame S hS hAb anchor).symm z.2)) (t,v) := by
  have same := incomingWholePhysicalRepresentative_joint_germ x d S hS hAb hPositive anchor D20 g β D5 hR s D t ht below v
  have smooth : ContDiffOn ℝ ∞ (fun z : Model 4 × V S hS hAb anchor =>
      D.X z.1 ((initialFrame S hS hAb anchor).symm z.2))
      (Metric.ball (a : Model 4) D.radius ×ˢ univ) :=
    (D.smooth.comp contDiff_fst.contDiffOn (fun _ h=>h.1)).clm_apply
      (((initialFrame S hS hAb anchor).symm.contDiff.comp contDiff_snd).contDiffOn)
  have near := (Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    (show (t,v)∈Metric.ball (a : Model 4) D.radius ×ˢ (univ : Set (V S hS hAb anchor)) from ⟨ht,mem_univ _⟩)
  exact ⟨(smooth.contDiffAt near).congr_of_eventuallyEq same,
    (Filter.EventuallyEq.iteratedFDeriv ℝ same order).eq_of_nhds⟩

/-- Ambient representative of the true inverse of the same whole physical
frame, read in the original native chart at the same physical point. -/
def incomingWholePhysicalInverseRepresentative (A : AdjointModel) (t : Model 4) : V S hS hAb anchor := by
  classical
  exact if ht : t∈Metric.ball (a : Model 4) D.radius then
    if below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β then
      (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
        (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩)).symm
        (((D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates
          x d S hS anchor hR hAb).symm A)
    else 0
  else 0

theorem incomingWholePhysicalInverseRepresentative_read (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    incomingWholePhysicalInverseRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D A t=
      initialFrame S hS hAb anchor (D.inverseOperator x d S hS anchor hR hAb s t A) := by
  classical
  simp only [incomingWholePhysicalInverseRepresentative,dif_pos ht,dif_pos below]
  apply (GG27WholeOriginalFrame x d S hS hAb hPositive anchor D20 g β D5 hR
    (.inl ⟨D.nativePoint x d S hS anchor hR hAb s t ht,below⟩)).injective
  rw [Equiv.apply_symm_apply]
  apply ((D.registration x d S hS anchor hR hAb s t ht).fullPhysicalCoordinates x d S hS anchor hR hAb).injective
  rw [Equiv.apply_symm_apply,GG27WholeOriginalFrame_incoming_original_X,
    LinearIsometryEquiv.symm_apply_apply,D.inverseOperator_apply x d S hS anchor hR hAb s t ht]
  exact ((D.iso x d S hS anchor hR hAb s t ht).apply_symm_apply A).symm.trans
    (D.iso_apply x d S hS anchor hR hAb s t ht ((D.iso x d S hS anchor hR hAb s t ht).symm A))

theorem incomingWholePhysicalInverseRepresentative_joint_germ (t : Model 4)
    (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    (fun z : Model 4 × AdjointModel =>
      incomingWholePhysicalInverseRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1)
      =ᶠ[𝓝 (t,A)] (fun z => initialFrame S hS hAb anchor
        (D.inverseOperator x d S hS anchor hR hAb s z.1 z.2)) := by
  have neigh := ((D.originalClockDomain_isOpen x d S hS anchor hR hAb s β).prod isOpen_univ).mem_nhds
    (show (t,A)∈D.originalClockDomain x d S hS anchor hR hAb s β ×ˢ (univ : Set AdjointModel) from
      ⟨⟨ht,below⟩,mem_univ _⟩)
  filter_upwards [neigh] with z hz
  obtain ⟨hy,hb⟩ := hz.1
  exact incomingWholePhysicalInverseRepresentative_read x d S hS hAb hPositive anchor D20 g β D5 hR s D z.1 hy hb z.2

theorem GG27WholeOriginalFrame_incoming_physical_inverse_joint_smooth_and_jets
    (order : ℕ) (t : Model 4) (ht : t∈Metric.ball (a : Model 4) D.radius)
    (below : (D.nativePoint x d S hS anchor hR hAb s t ht).val.1.2.val<β)
    (A : AdjointModel) :
    ContDiffAt ℝ ∞ (fun z : Model 4 × AdjointModel =>
      incomingWholePhysicalInverseRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1) (t,A) ∧
    iteratedFDeriv ℝ order (fun z : Model 4 × AdjointModel =>
      incomingWholePhysicalInverseRepresentative x d S hS hAb hPositive anchor D20 g β D5 hR s D z.2 z.1) (t,A)=
    iteratedFDeriv ℝ order (fun z : Model 4 × AdjointModel => initialFrame S hS hAb anchor
      (D.inverseOperator x d S hS anchor hR hAb s z.1 z.2)) (t,A) := by
  have same := incomingWholePhysicalInverseRepresentative_joint_germ x d S hS hAb hPositive anchor D20 g β D5 hR s D t ht below A
  have smooth : ContDiffOn ℝ ∞ (fun z : Model 4 × AdjointModel => initialFrame S hS hAb anchor
      (D.inverseOperator x d S hS anchor hR hAb s z.1 z.2))
      (Metric.ball (a : Model 4) D.radius ×ˢ univ) :=
    (initialFrame S hS hAb anchor).contDiff.comp_contDiffOn
      (D.joint_inverse_smooth x d S hS anchor hR hAb s)
  have near := (Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    (show (t,A)∈Metric.ball (a : Model 4) D.radius ×ˢ (univ : Set AdjointModel) from ⟨ht,mem_univ _⟩)
  exact ⟨(smooth.contDiffAt near).congr_of_eventuallyEq same,
    (Filter.EventuallyEq.iteratedFDeriv ℝ same order).eq_of_nhds⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_physical_all_slots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_physical_joint_smooth_and_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.GG27WholeOriginalFrame_incoming_physical_inverse_joint_smooth_and_jets

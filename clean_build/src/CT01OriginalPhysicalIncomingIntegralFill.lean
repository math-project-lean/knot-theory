import CT01OutgoingCutSignedClosure
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open CategoryTheory CategoryTheory.Limits Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalPhysicalIncomingIntegralFill
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain

theorem original_physical_incoming_cycle_integral_fill
    (u : (chains physicalIncomingDisk).X 1) (hu : (chains physicalIncomingDisk).d 1 0 u = 0) :
    ∃ v : (chains physicalIncomingDisk).X 2, (chains physicalIncomingDisk).d 2 1 v = u := by
  let X := EuclideanSpace ℝ (Fin 2)
  let D := Metric.ball (0:X) 1
  let _ : ContractibleSpace (physicalIncomingDisk : Type) := by
    change ContractibleSpace D
    exact (convex_ball (0:X) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩
  let C := chains physicalIncomingDisk
  have hzero : IsZero (C.homology 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (TopCat.of physicalIncomingDisk) (by decide)
  let S := C.sc 1
  let y : LinearMap.ker S.g.hom := ⟨u,by
    change C.d 1 ((ComplexShape.down ℕ).next 1) u = 0
    rw [ChainComplex.next_nat_succ 0]
    exact hu⟩
  have h : moduleHomologyClass S y = 0 :=
    ConcreteCategory.congr_hom (hzero.eq_of_src (𝟙 (C.homology 1)) 0) (moduleHomologyClass S y)
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_zero_iff S y).mp h
  have e : ∃ v : C.X ((ComplexShape.down ℕ).prev 1), C.d ((ComplexShape.down ℕ).prev 1) 1 v = u := ⟨v,hv⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at e
  exact e

/-- Supplies the negative incoming cap whose boundary cancels the positive
incoming clock contribution in the original signed chain. -/
theorem original_incoming_negative_seam_integral_fill
    (j : C(Circle,physicalIncomingDisk)) (a : (chains Circle).X 1)
    (ha : (chains Circle).d 1 0 a = 0) :
    ∃ i : (chains physicalIncomingDisk).X 2,
      (chains physicalIncomingDisk).d 2 1 i = - (push j).f 1 a := by
  let u := (push j).f 1 a
  have e := ConcreteCategory.congr_hom ((push j).comm 1 0) a
  change (chains physicalIncomingDisk).d 1 0 u = ((push j).f 0).hom ((chains Circle).d 1 0 a) at e
  rw [ha,map_zero] at e
  obtain ⟨v,hv⟩ := original_physical_incoming_cycle_integral_fill u e
  refine ⟨-v,?_⟩
  change ((chains physicalIncomingDisk).d 2 1).hom (-v) = _
  rw [map_neg]
  change -((chains physicalIncomingDisk).d 2 1 v) = _
  rw [hv]

#print axioms original_physical_incoming_cycle_integral_fill
#print axioms original_incoming_negative_seam_integral_fill
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalPhysicalIncomingIntegralFill

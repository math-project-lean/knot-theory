import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
local notation "C" => integralSingularChains physicalIncomingDisk

/-- Every actual integral boundary one-cycle in the physical incoming
disk has a literal singular two-chain filling there. -/
theorem original_CT08_incoming_disk_fill
    (u : (C).X 1) (cycle : (C).d 1 0 u = 0) :
    ∃ v : (C).X 2, (C).d 2 1 v = u := by
  let I := EuclideanSpace ℝ (Fin 2)
  let D := Metric.ball (0:I) 1
  letI : ContractibleSpace (physicalIncomingDisk : Type) := by
    change ContractibleSpace D
    exact (convex_ball (0:I) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩
  have z : IsZero ((C).homology 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace integralSingularCoefficients
      (TopCat.of physicalIncomingDisk) (by decide)
  let S := (C).sc 1
  let y : LinearMap.ker S.g.hom := ⟨u,by
    change (C).d 1 ((ComplexShape.down ℕ).next 1) u = 0
    rw [ChainComplex.next_nat_succ 0]
    exact cycle⟩
  have hh : moduleHomologyClass S y = 0 :=
    ConcreteCategory.congr_hom (z.eq_of_src (𝟙 ((C).homology 1)) 0) (moduleHomologyClass S y)
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_zero_iff S y).mp hh
  have E : ∃ v : (C).X ((ComplexShape.down ℕ).prev 1),
      (C).d ((ComplexShape.down ℕ).prev 1) 1 v = u := ⟨v,hv⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at E
  exact E
#print axioms original_CT08_incoming_disk_fill
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

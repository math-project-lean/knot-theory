import CT01OriginalRetainedSignedSuppliers
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSeifertIntegralBoundarySaturation
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceActualSeifertCap
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open CT01OutgoingSameSeamSupportedChain

variable (x : TargetSpectralPoint)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "HZ" => (chains F).homology 1

def actualSeifertIntegralH1Basis : Module.Basis (Fin 2) ℤ HZ :=
  native_targetCarrierIntegralBasis x.m (lt_of_lt_of_le (by decide : (0:ℕ)<2) x.hm)

theorem actualSeifertIntegralH1NoTorsion (v : HZ) (m : ℕ) (hm : 0 < m) (h : m • v = 0) :
    v = 0 := by
  let B := actualSeifertIntegralH1Basis x
  apply B.repr.injective
  rw [map_zero]
  ext j
  have e := congrArg (fun a => B.repr a j) h
  have hz : (m:ℤ) • (B.repr v j) = 0 := by
    rw [map_nsmul,map_zero,Finsupp.coe_nsmul,Finsupp.zero_apply] at e
    exact (Nat.cast_smul_eq_nsmul ℤ m (B.repr v j)).trans e
  have nz : (m:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  exact (smul_eq_zero.mp hz).resolve_left nz

/-- Any nonzero natural multiple of an actual integral boundary cycle
bounding in original F suffices for a literal integral fill in SAME F. -/
theorem actualSeifertIntegralBoundarySaturated (b : (chains F).X 1)
    (hb : (chains F).d 1 0 b = 0)
    (m : ℕ) (hm : 0 < m) (u : (chains F).X 2)
    (hu : (chains F).d 2 1 u = m • b) :
    ∃ c : (chains F).X 2, (chains F).d 2 1 c = b := by
  let C := chains F
  let S := C.sc 1
  let B : LinearMap.ker S.g.hom := ⟨b,by
    change C.d 1 ((ComplexShape.down ℕ).next 1) b = 0
    rw [ChainComplex.next_nat_succ 0]
    exact hb⟩
  have mb : moduleHomologyClass S (m • B) = 0 := by
    apply (moduleHomologyClass_eq_zero_iff S (m • B)).mpr
    have E : ∃ w : C.X 2, C.d 2 1 w = m • b := ⟨u,hu⟩
    rw [←(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at E
    exact E
  rw [map_nsmul] at mb
  have cc := actualSeifertIntegralH1NoTorsion x (moduleHomologyClass S B) m hm mb
  obtain ⟨c,hc⟩ := (moduleHomologyClass_eq_zero_iff S B).mp cc
  have HH : ∃ v : C.X ((ComplexShape.down ℕ).prev 1), C.d ((ComplexShape.down ℕ).prev 1) 1 v = b := ⟨c,hc⟩
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at HH
  exact HH
#print axioms actualSeifertIntegralH1Basis
#print axioms actualSeifertIntegralH1NoTorsion
#print axioms actualSeifertIntegralBoundarySaturated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSeifertIntegralBoundarySaturation

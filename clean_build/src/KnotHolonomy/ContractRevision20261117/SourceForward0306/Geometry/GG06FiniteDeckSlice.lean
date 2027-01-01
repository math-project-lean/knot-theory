import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingFullQuotient
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
variable {M G : Type*} [TopologicalSpace M] [T2Space M] [Group G] [Fintype G] [MulAction G M]
theorem finite_stabilizer_slice (cont : ∀ g : G,Continuous (fun x : M => g • x))
    (p : M) (O : Set M) (ho : IsOpen O) (hp : p ∈ O) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      (∀ g : G,g • p = p → ∀ x ∈ W,g • x ∈ W) ∧
      (∀ g : G,g • p ≠ p → ∀ x ∈ W,g • x ∉ W) := by
  classical
  have one (g : G) : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ (g • p ≠ p → ∀ x ∈ V,g • x ∉ V) := by
    by_cases he : g • p = p
    · exact ⟨univ,isOpen_univ,mem_univ _,fun h => (h he).elim⟩
    obtain ⟨U,T,hU,hT,pU,gT,hdis⟩ := t2_separation (Ne.symm he)
    refine ⟨U ∩ ((fun x : M => g • x) ⁻¹' T),hU.inter (hT.preimage (cont g)),⟨pU,gT⟩,?_⟩
    intro _ x hx hh
    exact Set.disjoint_left.mp hdis hh.1 hx.2
  choose V vopen vp vs using one
  let B := O ∩ ⋂ g,V g
  have bo : IsOpen B := ho.inter (isOpen_iInter_of_finite vopen)
  have bp : p ∈ B := ⟨hp,mem_iInter.mpr vp⟩
  let H := MulAction.stabilizer G p
  let W := ⋂ h : H,(fun z : M => (h:G) • z) ⁻¹' B
  have wb : W ⊆ B := by
    intro z hz
    have h := mem_iInter.mp hz (1 : H)
    simpa using h
  refine ⟨W,isOpen_iInter_of_finite (fun h => bo.preimage (cont h)),?_,fun _ hz => (wb hz).1,?_,?_⟩
  · apply mem_iInter.mpr
    intro h
    change (h:G) • p ∈ B
    rw [show (h:G) • p = p from h.property]
    exact bp
  · intro g hg z hz
    apply mem_iInter.mpr
    intro h
    let a : H := ⟨g,hg⟩
    have hmem := mem_iInter.mp hz (h*a)
    change ((h:G)*g) • z ∈ B at hmem
    change (h:G) • (g • z) ∈ B
    rwa [←mul_smul]
  · intro g hg z hz hzg
    exact vs g hg z (mem_iInter.mp (wb hz).2 g) (mem_iInter.mp (wb hzg).2 g)
#print axioms finite_stabilizer_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06

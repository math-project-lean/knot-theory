import KnotHolonomy.FullContracts20261013.ExceptionalPairing

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalH2Class

open KnotHolonomy.FullContracts20261013.ExceptionalPairing

universe u
variable {X : Type u} [TopologicalSpace X]

/-- A literal original two-cycle in the short complex used for categorical H₂. -/
def originalCycleKer (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0) :
    LinearMap.ker ((integralSingularChains X).sc 2).g.hom :=
  ⟨c, by
    change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c = 0
    rw [ChainComplex.next_nat_succ 1]
    exact hc⟩

/-- The literal canonical quotient in the original `RepresentsH2` agrees with
the categorical module class of the same two-cycle. -/
theorem originalH2Equiv_moduleClass (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0) :
    integralSingularHomologyCycleEquiv 1 X
        (moduleHomologyClass ((integralSingularChains X).sc 2) (originalCycleKer c hc)) =
      Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles 1 X) := by
  let C := integralSingularChains X
  let S := C.sc' 3 2 1
  let e := C.isoSc' 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    (ChainComplex.next_nat_succ 1)
  let q := originalCycleKer c hc
  let p := moduleCycleMap e.hom q
  have t := moduleHomologyClass_map e.hom q
  change S.moduleCatHomologyIso.hom (ShortComplex.homologyMap e.hom
    (moduleHomologyClass (C.sc 2) q)) = _
  rw [t, moduleHomologyClass_quotient]
  rfl

/-- Exact equivalence with the original representation predicate; the chosen
proof that the same chain is closed does not change its class. -/
theorem original_representsH2_iff_moduleClass (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0)
    (h : integralSingularHomology 2 X) :
    RepresentsH2 c h ↔
      moduleHomologyClass ((integralSingularChains X).sc 2) (originalCycleKer c hc) = h := by
  constructor
  · rintro ⟨_, hh⟩
    apply (integralSingularHomologyCycleEquiv 1 X).injective
    exact (originalH2Equiv_moduleClass c hc).trans hh.symm
  · intro hh
    refine ⟨hc, ?_⟩
    rw [← hh]
    exact originalH2Equiv_moduleClass c hc

/-- Every native module cycle is an original literal two-cycle. -/
theorem originalCycle_closed
    (a : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    (integralSingularChains X).d 2 1 a.val = 0 := by
  have h := LinearMap.mem_ker.mp a.property
  change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) a.val = 0 at h
  rw [ChainComplex.next_nat_succ 1] at h
  exact h

theorem originalCycleKer_val
    (a : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    originalCycleKer a.val (originalCycle_closed a) = a := by
  apply Subtype.ext
  rfl

/-- In particular the actual native class represents the identical original
chain; there is no coefficient change or substitute homology group. -/
theorem original_represents_moduleClass
    (a : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
    RepresentsH2 a.val (moduleHomologyClass ((integralSingularChains X).sc 2) a) := by
  apply (original_representsH2_iff_moduleClass a.val (originalCycle_closed a) _).2
  rw [originalCycleKer_val]

theorem original_every_H2_has_cycle (h : integralSingularHomology 2 X) :
    ∃ c : Chain 2 X, RepresentsH2 c h := by
  obtain ⟨a, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 2) h
  exact ⟨a.val, original_represents_moduleClass a⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalH2Class

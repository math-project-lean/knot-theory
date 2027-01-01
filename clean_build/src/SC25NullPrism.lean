import SC25OriginalThreeCube

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- A zero class in the retained categorical homology is an actual
boundary, with its unchanged underlying chain. -/
theorem integral_homologyπ_zero_iff (S : ShortComplex (ModuleCat ℤ)) (z : S.cycles) :
    S.homologyπ.hom z = 0 ↔ ∃ u : S.X₁, S.f.hom u = S.iCycles.hom z := by
  let c : (S.g.hom.ker : Type _) := S.moduleCatCyclesIso.hom.hom z
  have hi : (c : S.X₂) = S.iCycles.hom z :=
    S.moduleCatCyclesIso_hom_i_apply z
  have hc : moduleHomologyClass S c = S.homologyπ.hom z := by
    change S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom
      (S.moduleCatCyclesIso.hom.hom z)) = _
    have h := ConcreteCategory.congr_hom S.moduleCatCyclesIso.hom_inv_id z
    change S.moduleCatCyclesIso.inv.hom (S.moduleCatCyclesIso.hom.hom z) = z at h
    rw [h]
  rw [← hc]
  simpa only [hi] using moduleHomologyClass_eq_zero_iff S c

/-- A relative prism between two zero chain maps sends a zero degree-three
homology class to a zero degree-four class. This is the exact boundary
calculation, so it applies over the integers without a torsion assumption. -/
theorem integral_nullPrism_zero
    (C D : ChainComplex (ModuleCat ℤ) ℕ)
    (H : Homotopy (0 : C ⟶ D) 0)
    (z : C.cycles 3) (w : D.cycles 4)
    (hw : (D.iCycles 4).hom w = (H.hom 3 4).hom ((C.iCycles 3).hom z))
    (hz : (C.homologyπ 3).hom z = 0) :
    (D.homologyπ 4).hom w = 0 := by
  have hex := (integral_homologyπ_zero_iff (C.sc 3) z).mp hz
  change ∃ u : C.X ((ComplexShape.down ℕ).prev 3),
    (C.d ((ComplexShape.down ℕ).prev 3) 3).hom u = (C.iCycles 3).hom z at hex
  rw [ChainComplex.prev] at hex
  obtain ⟨u,hu⟩ := hex
  change C.X 4 at u
  change (C.d 4 3).hom u = (C.iCycles 3).hom z at hu
  apply (integral_homologyπ_zero_iff (D.sc 4) w).mpr
  change ∃ v : D.X ((ComplexShape.down ℕ).prev 4),
    (D.d ((ComplexShape.down ℕ).prev 4) 4).hom v = (D.iCycles 4).hom w
  rw [ChainComplex.prev]
  refine ⟨-(H.hom 4 5).hom u,?_⟩
  change (D.d 5 4).hom (-(H.hom 4 5).hom u) = (D.iCycles 4).hom w
  rw [map_neg,hw]
  have h := ConcreteCategory.congr_hom (H.comm 4) u
  simp only [HomologicalComplex.zero_f,Homotopy.dNext_succ_chainComplex,
    Homotopy.prevD_chainComplex] at h
  change 0 = (H.hom 3 4).hom ((C.d 4 3).hom u) +
    (D.d 5 4).hom ((H.hom 4 5).hom u) + 0 at h
  rw [hu,add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h.symm).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

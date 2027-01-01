import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeCycleEvaluation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
abbrev dualC (K : qChains) := cochainsOf.obj (Opposite.op K)
def coclass (K : qChains) (a : (dualC K).X 2) (ha : ((dualC K).d 2 3).hom a = 0) :=
  ((dualC K).homologyπ 2).hom ((dualC K).moduleCatCyclesMk a 3 (by simp) ha)

theorem scalarEqOnCycle {K : qChains} (a b : (dualC K).X 2)
    (ha : ((dualC K).d 2 3).hom a = 0) (hb : ((dualC K).d 2 3).hom b = 0)
    (h : coclass K a ha = coclass K b hb) (z : K.X 2) (hz : (K.d 2 1).hom z = 0) :
    a.hom z = b.hom z := by
  obtain ⟨u,hu⟩ := ((dualC K).moduleCat_homologyπ_eq_iff (n := 2) (m := 1) (by simp) _ _).mp h
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
  have hv := congrArg (fun t : (dualC K).X 2 => t.hom z) hu
  change u.hom ((K.d 2 1).hom z) = a.hom z - b.hom z at hv
  rw [hz, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
abbrev Kcap := (capRel x d n hn).chainComplex coeff
abbrev Kdouble := (doubleRel x d n hn).chainComplex coeff
theorem inverseExtension_evaluate (a : (dualC (Kcap x d n hn)).X 2)
    (ha : ((dualC (Kcap x d n hn)).d 2 3).hom a = 0)
    (b : (dualC (Kdouble x d n hn)).X 2)
    (hb : ((dualC (Kdouble x d n hn)).d 2 3).hom b = 0)
    (h : (originalRelativeH2Iso x d n hn).inv.hom (coclass _ a ha) = coclass _ b hb)
    (z : (Kcap x d n hn).X 2) (hz : ((Kcap x d n hn).d 2 1).hom z = 0) :
    b.hom (((firstCopyRelativeChain x d n hn).f 2).hom z) = a.hom z := by
  let f := cochainsOf.map (firstCopyRelativeChain x d n hn).op
  have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk f b 3 (by simp) hb
  change (originalRelativeH2Iso x d n hn).hom.hom (coclass _ b hb) = coclass _ ((f.f 2).hom b) _ at hh
  rw [← h] at hh
  have hc : (originalRelativeH2Iso x d n hn).hom.hom ((originalRelativeH2Iso x d n hn).inv.hom (coclass _ a ha)) = coclass _ a ha :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (originalRelativeH2Iso x d n hn).inv_hom_id) _
  rw [hc] at hh
  exact scalarEqOnCycle _ _ _ _ hh.symm z hz
#print axioms scalarEqOnCycle
#print axioms inverseExtension_evaluate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01

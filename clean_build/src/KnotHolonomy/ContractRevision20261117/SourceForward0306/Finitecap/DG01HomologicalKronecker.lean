import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ScalarCycleEvaluation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts

def cyclass (K : qChains) (z : K.X 2) (hz : (K.d 2 1).hom z = 0) :=
  (K.homologyπ 2).hom (K.moduleCatCyclesMk z 1 (by simp) hz)
private theorem repA (K : qChains) (A : (dualC K).homology 2) :
    ∃ a, ∃ ha, coclass K a ha = A :=
  (dualC K).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
private theorem repZ (K : qChains) (Z : K.homology 2) :
    ∃ z, ∃ hz, cyclass K z hz = Z :=
  K.exists_homologyπ_moduleCatCyclesMk_eq 1 (by simp) Z

def kroneckerH2 (K : qChains) (A : (dualC K).homology 2) (Z : K.homology 2) : ℂ :=
  (repA K A).choose.hom (repZ K Z).choose

theorem kroneckerH2_onReps (K : qChains) (a : (dualC K).X 2)
    (ha : ((dualC K).d 2 3).hom a = 0) (z : K.X 2) (hz : (K.d 2 1).hom z = 0) :
    kroneckerH2 K (coclass K a ha) (cyclass K z hz) = a.hom z := by
  let A := coclass K a ha
  let Z := cyclass K z hz
  obtain ⟨ha',he⟩ := (repA K A).choose_spec
  obtain ⟨hz',hf⟩ := (repZ K Z).choose_spec
  change (repA K A).choose.hom (repZ K Z).choose = a.hom z
  rw [scalarEqOnCycle _ _ ha' ha he _ hz']
  obtain ⟨u,hu⟩ := (K.moduleCat_homologyπ_eq_iff (n := 2) (m := 3) (by simp) _ _).mp hf
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
  have hv := congrArg a.hom hu
  have hw := congrArg (fun t : (dualC K).X 3 => t.hom u) ha
  change a.hom ((K.d 3 2).hom u) = 0 at hw
  rw [hw, map_sub] at hv
  exact sub_eq_zero.mp hv.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
theorem kroneckerH2_inverseExtension (A : capRelativeH2 x d n hn)
    (Z : (Kcap x d n hn).homology 2) :
    kroneckerH2 (Kdouble x d n hn) ((originalRelativeH2Iso x d n hn).inv.hom A)
      ((TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff 2).hom Z) =
    kroneckerH2 (Kcap x d n hn) A Z := by
  obtain ⟨a,ha,rfl⟩ := repA (Kcap x d n hn) A
  obtain ⟨z,hz,rfl⟩ := repZ (Kcap x d n hn) Z
  obtain ⟨b,hb,he⟩ := repA (Kdouble x d n hn) ((originalRelativeH2Iso x d n hn).inv.hom (coclass _ a ha))
  have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (firstCopyRelativeChain x d n hn) z 1 (by simp) hz
  change (TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff 2).hom (cyclass _ z hz) = cyclass _ _ _ at hh
  rw [← he, hh, kroneckerH2_onReps, kroneckerH2_onReps]
  exact inverseExtension_evaluate x d n hn a ha b hb he.symm z hz
#print axioms kroneckerH2_onReps
#print axioms kroneckerH2_inverseExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01

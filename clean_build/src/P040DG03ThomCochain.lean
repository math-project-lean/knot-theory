import P040DG03TubeTransport

universe uRaw36

/-! A closed cochain representative of the fixed transported original
Thom class. The choice is constrained by its proved cohomology readback. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07

def cohomologyClass4 (P : TopPair.{0}) (a : (dualQ P).X 4)
    (ha : ((dualQ P).d 4 5).hom a = 0) : (dualQ P).homology 4 :=
  ((dualQ P).homologyπ 4).hom ((dualQ P).moduleCatCyclesMk a 5 (by simp) ha)

theorem cocycle4_exists (P : TopPair.{0}) (A : (dualQ P).homology 4) :
    ∃ a : (dualQ P).X 4, ∃ ha : ((dualQ P).d 4 5).hom a = 0,
      cohomologyClass4 P a ha = A :=
  HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq (dualQ P) 5 (by simp) A

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def originalTubeThomCochain : (dualQ (tubeDiagonalPair (originalTube x d n hn raw))).X 4 :=
  Classical.choose (cocycle4_exists _ (originalTubeThomClass x d n hn raw))

theorem originalTubeThomCochain_closed :
    ((dualQ (tubeDiagonalPair (originalTube x d n hn raw))).d 4 5).hom
      (originalTubeThomCochain x d n hn raw) = 0 :=
  Classical.choose (Classical.choose_spec (cocycle4_exists _ (originalTubeThomClass x d n hn raw)))

theorem originalTubeThomCochain_class :
    cohomologyClass4 (tubeDiagonalPair (originalTube x d n hn raw))
      (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw) =
      originalTubeThomClass x d n hn raw :=
  Classical.choose_spec (Classical.choose_spec
    (cocycle4_exists _ (originalTubeThomClass x d n hn raw)))

#print axioms originalTubeThomCochain
#print axioms originalTubeThomCochain_closed
#print axioms originalTubeThomCochain_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03

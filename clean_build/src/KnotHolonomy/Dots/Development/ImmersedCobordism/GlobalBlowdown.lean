import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupHausdorff
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupAnnuli

/-! # The continuous actual global blowdown and retained exceptional spheres -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalPieceBlowdown (d : ImmersedDisk K) : GlobalBlowupPieces d → E4 :=
  Sum.elim (fun q => (q.val : E4)) (globalLocalMap d)

theorem globalPieceBlowdown_continuous (d : ImmersedDisk K) : Continuous (globalPieceBlowdown d) :=
  (continuous_subtype_val.comp continuous_subtype_val).sumElim (globalLocalMap_continuous d)

theorem globalPieceBlowdown_respects (d : ImmersedDisk K) (a b : GlobalBlowupPieces d)
    (h : globalBlowupRel d a b) : globalPieceBlowdown d a = globalPieceBlowdown d b := by
  cases a <;> cases b
  · exact congrArg (fun q : globalExteriorOpen d => (q.val : E4)) h
  · exact h
  · exact h
  · exact congrArg (globalLocalMap d) h

/-- Descend the actual piece maps through the proved gluing relation. -/
def globalBlowdown (d : ImmersedDisk K) : GlobalBlowup d → E4 :=
  Quotient.lift (globalPieceBlowdown d) (globalPieceBlowdown_respects d)

@[simp] theorem globalBlowdown_quotient (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    globalBlowdown d (globalBlowupQuotient d a) = globalPieceBlowdown d a := rfl

@[simp] theorem globalBlowdown_exterior (d : ImmersedDisk K) (q : globalExteriorOpen d) :
    globalBlowdown d (globalExteriorInclusion d q) = (q.val : E4) := rfl

@[simp] theorem globalBlowdown_local (d : ImmersedDisk K) (x : GlobalLocalPieces d) :
    globalBlowdown d (globalLocalInclusion d x) = globalLocalMap d x := rfl

theorem globalBlowdown_continuous (d : ImmersedDisk K) : Continuous (globalBlowdown d) := by
  apply (globalBlowupQuotient_isQuotientMap d).continuous_iff.mpr
  exact globalPieceBlowdown_continuous d

theorem globalBlowdown_mem_shell (d : ImmersedDisk K) (x : GlobalBlowup d) :
    globalBlowdown d x ∈ PuncturedSpace d := by
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d x
  cases a with
  | inl q => exact q.val.property
  | inr z => exact interior_subset (globalLocalMap_mem_shell_interior d z)

def globalBlowdownToShell (d : ImmersedDisk K) (x : GlobalBlowup d) : PuncturedSpace d :=
  ⟨globalBlowdown d x, globalBlowdown_mem_shell d x⟩

theorem globalBlowdownToShell_continuous (d : ImmersedDisk K) : Continuous (globalBlowdownToShell d) :=
  (globalBlowdown_continuous d).subtype_mk _

/-- Every original exceptional sphere lies wholly in its corresponding open local piece. -/
def globalExceptionalLocal (d : ImmersedDisk K) (y : ActualDoublePoint d) (s : BlowupSphere) : globalLocalOpen d y :=
  ⟨exceptionalPoint s, by
    change ‖complexFour (localBlowdown (exceptionalPoint s))‖ < _
    simpa using (disjointDoublePointSites d y).radius_pos⟩

def globalExceptionalMap (d : ImmersedDisk K) (y : ActualDoublePoint d) : BlowupSphere → GlobalBlowup d :=
  fun s => globalLocalInclusion d ⟨y, globalExceptionalLocal d y s⟩

theorem globalExceptionalMap_continuous (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Continuous (globalExceptionalMap d y) :=
  (globalLocalInclusion_isOpenEmbedding d).continuous.comp
    (continuous_sigmaMk.comp (exceptionalPoint_continuous.subtype_mk _))

theorem globalExceptionalMap_injective (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Injective (globalExceptionalMap d y) := by
  intro s t h
  have hh := globalLocalInclusion_injective d h
  exact congrArg (fun x : GlobalLocalPieces d => localBlowupSphere x.2.val) hh

theorem globalExceptionalMap_isClosedEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsClosedEmbedding (globalExceptionalMap d y) :=
  (globalExceptionalMap_continuous d y).isClosedEmbedding (globalExceptionalMap_injective d y)

@[simp] theorem globalBlowdown_exceptional (d : ImmersedDisk K) (y : ActualDoublePoint d) (s : BlowupSphere) :
    globalBlowdown d (globalExceptionalMap d y s) = y.val := by
  change normalizedSiteChart (disjointDoublePointSites d y) (complexFour (localBlowdown (exceptionalPoint s))) = _
  simp

theorem globalExceptional_ranges_disjoint (d : ImmersedDisk K) :
    Pairwise (fun y z : ActualDoublePoint d => Disjoint (range (globalExceptionalMap d y)) (range (globalExceptionalMap d z))) := by
  intro y z hyz
  apply Set.disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨t, he⟩
  apply hyz
  exact (congrArg Sigma.fst (globalLocalInclusion_injective d he)).symm

end KnotHolonomy.Dots.Development.ImmersedCobordism

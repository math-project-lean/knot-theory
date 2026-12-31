import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupSurjectivity
import Mathlib.Topology.LocalAtTarget

/-! # Actual homeomorphism away from the original double images -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalLocal_nonexceptional_off_double (d : ImmersedDisk K) (x : GlobalLocalPieces d)
    (hx : globalLocalMap d x ∉ doubleImages d.map) : realBlowdown x.2.val ≠ 0 := by
  intro h
  apply hx
  change normalizedSiteChart (disjointDoublePointSites d x.1) (realBlowdown x.2.val) ∈ _
  rw [h, normalizedSiteChart_zero]
  exact x.1.property

theorem globalLocalMap_injective_off_double (d : ImmersedDisk K) (x z : GlobalLocalPieces d)
    (he : globalLocalMap d x = globalLocalMap d z) (hx : globalLocalMap d x ∉ doubleImages d.map) : x = z := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, z⟩ := z
  have hij : i = j := globalLocalMap_index_eq d ⟨i, x⟩ ⟨j, z⟩ he
  subst j
  have hr : realBlowdown x.val = realBlowdown z.val :=
    (normalizedSiteChart (disjointDoublePointSites d i)).injOn
      (globalLocal_real_mem_chart d i x) (globalLocal_real_mem_chart d i z) he
  have hx0 := globalLocal_nonexceptional_off_double d ⟨i, x⟩ hx
  have hz0 := globalLocal_nonexceptional_off_double d ⟨i, z⟩ (he ▸ hx)
  have hval : x.val = z.val := by
    rw [← realBlowdownInverse_blowdown x.val hx0, ← realBlowdownInverse_blowdown z.val hz0, hr]
  exact congrArg (Sigma.mk i) (Subtype.ext hval)

theorem globalBlowdown_injective_off_double (d : ImmersedDisk K) (x z : GlobalBlowup d)
    (he : globalBlowdown d x = globalBlowdown d z) (hx : globalBlowdown d x ∉ doubleImages d.map) : x = z := by
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d x
  obtain ⟨b, rfl⟩ := globalBlowupQuotient_surjective d z
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg (globalExteriorInclusion d) (Subtype.ext (Subtype.ext he))
    | inr b => exact (globalExterior_local_eq_iff d a b).mpr he
  | inr a =>
    cases b with
    | inl b => exact ((globalExterior_local_eq_iff d b a).mpr he.symm).symm
    | inr b => exact congrArg (globalLocalInclusion d) (globalLocalMap_injective_off_double d a b he hx)

def globalRegularTarget (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSpace d) :=
  ⟨{q | (q : E4) ∉ doubleImages d.map}, d.finiteDoubleImages.isClosed.isOpen_compl.preimage continuous_subtype_val⟩

def globalRegularSource (d : ImmersedDisk K) : TopologicalSpace.Opens (GlobalBlowup d) :=
  ⟨globalBlowdownToShell d ⁻¹' (globalRegularTarget d),
    (globalRegularTarget d).isOpen.preimage (globalBlowdownToShell_continuous d)⟩

def globalRegularBlowdown (d : ImmersedDisk K) (x : globalRegularSource d) : globalRegularTarget d :=
  ⟨globalBlowdownToShell d x.val, x.property⟩

theorem globalRegularBlowdown_continuous (d : ImmersedDisk K) : Continuous (globalRegularBlowdown d) :=
  ((globalBlowdownToShell_continuous d).comp continuous_subtype_val).subtype_mk _

theorem globalRegularBlowdown_isClosedMap (d : ImmersedDisk K) : IsClosedMap (globalRegularBlowdown d) :=
  (globalBlowdownToShell_isProperMap d).isClosedMap.restrictPreimage (globalRegularTarget d)

theorem globalRegularBlowdown_bijective (d : ImmersedDisk K) : Bijective (globalRegularBlowdown d) := by
  constructor
  · intro x z he
    apply Subtype.ext
    exact globalBlowdown_injective_off_double d x.val z.val
      (congrArg (fun q : globalRegularTarget d => (q.val : E4)) he) x.property
  · intro q
    obtain ⟨x, hx⟩ := globalBlowdownToShell_surjective d q.val
    have hh : x ∈ globalRegularSource d := by
      change globalBlowdownToShell d x ∈ globalRegularTarget d
      rw [hx]
      exact q.property
    exact ⟨⟨x, hh⟩, Subtype.ext hx⟩

/-- A proved continuous closed bijection supplies the actual off-exceptional inverse. -/
def globalRegularHomeomorph (d : ImmersedDisk K) : globalRegularSource d ≃ₜ globalRegularTarget d :=
  IsHomeomorph.homeomorph (globalRegularBlowdown d)
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨globalRegularBlowdown_continuous d, globalRegularBlowdown_isClosedMap d, globalRegularBlowdown_bijective d⟩)

@[simp] theorem globalRegularHomeomorph_apply (d : ImmersedDisk K) (x : globalRegularSource d) :
    (globalRegularHomeomorph d x).val = globalBlowdownToShell d x.val := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism

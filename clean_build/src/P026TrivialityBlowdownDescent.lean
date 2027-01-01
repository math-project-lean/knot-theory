import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! Descend actual projection data through the original blowdown.  The
only nontrivial fibers are the literal exceptional spheres. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable {K : Representative} (d : ImmersedDisk K)

/-- The actual original blowdown, with its unchanged quotient topology. -/
def originalBlowdownContinuous : C(GlobalBlowup d, PuncturedSpace d) :=
  ⟨globalBlowdownToShell d, globalBlowdownToShell_continuous d⟩

theorem originalBlowdown_quotient : IsQuotientMap (originalBlowdownContinuous d) :=
  (globalBlowdownToShell_isProperMap d).isClosedMap.isQuotientMap
    (globalBlowdownToShell_continuous d) (globalBlowdownToShell_surjective d)

variable {Z : Type*} [TopologicalSpace Z]

theorem originalBlowdown_factors (P : C(GlobalBlowup d, Z))
    (hP : ∀ (y : ActualDoublePoint d) (s t : BlowupSphere),
      P (globalExceptionalMap d y s) = P (globalExceptionalMap d y t)) :
    FactorsThrough P (originalBlowdownContinuous d) := by
  intro a b hab
  have he : globalBlowdown d a = globalBlowdown d b := congrArg Subtype.val hab
  by_cases hd : globalBlowdown d a ∈ doubleImages d.map
  · let y : ActualDoublePoint d := ⟨globalBlowdown d a, hd⟩
    have ha : a ∈ range (globalExceptionalMap d y) := by
      rw [← globalBlowdown_center_fiber d y]
      exact rfl
    have hb : b ∈ range (globalExceptionalMap d y) := by
      rw [← globalBlowdown_center_fiber d y]
      exact he.symm
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact (congrArg P hs).symm.trans ((hP y s t).trans (congrArg P ht))
  · exact congrArg P (globalBlowdown_injective_off_double d a b he hd)

/-- A continuous field constant on each actual exceptional sphere descends
continuously to the original punctured Euclidean ball. -/
def originalBlowdownDescend (P : C(GlobalBlowup d, Z))
    (hP : ∀ (y : ActualDoublePoint d) (s t : BlowupSphere),
      P (globalExceptionalMap d y s) = P (globalExceptionalMap d y t)) :
    C(PuncturedSpace d, Z) :=
  (originalBlowdown_quotient d).lift P (originalBlowdown_factors d P hP)

@[simp] theorem originalBlowdownDescend_read (P : C(GlobalBlowup d, Z))
    (hP : ∀ (y : ActualDoublePoint d) (s t : BlowupSphere),
      P (globalExceptionalMap d y s) = P (globalExceptionalMap d y t))
    (a : GlobalBlowup d) :
    originalBlowdownDescend d P hP (globalBlowdownToShell d a) = P a := by
  exact congrArg (fun F : C(GlobalBlowup d, Z) => F a)
    ((originalBlowdown_quotient d).lift_comp P (originalBlowdown_factors d P hP))

#print axioms originalBlowdown_factors
#print axioms originalBlowdownDescend_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality

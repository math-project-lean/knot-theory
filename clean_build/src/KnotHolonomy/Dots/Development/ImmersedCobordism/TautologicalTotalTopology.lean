import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalFiber
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Homeomorph.TransferInstance

/-! # The tautological total space and the unchanged local blow-up

Only the new total-space carrier receives a transported topology. The original
closed-subset topology and smooth atlas of LocalBlowup are untouched.
-/
noncomputable section
open Set Function Topology Bundle
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

abbrev TautologicalTotal := Bundle.TotalSpace ℂ (fun s : BlowupSphere => tautologicalFiber s)

def tautologicalTotalEquiv : TautologicalTotal ≃ LocalBlowup where
  toFun x := tautologicalPoint x.proj x.snd
  invFun x := ⟨x.val.2, ⟨x.val.1, (mem_tautologicalFiber_iff x.val.2 x.val.1).mpr x.property⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance tautologicalTotalTopology : TopologicalSpace TautologicalTotal :=
  tautologicalTotalEquiv.topologicalSpace

def tautologicalTotalHomeomorph : TautologicalTotal ≃ₜ LocalBlowup :=
  tautologicalTotalEquiv.homeomorph

@[simp] theorem tautologicalTotalHomeomorph_sphere (x : TautologicalTotal) :
    localBlowupSphere (tautologicalTotalHomeomorph x) = x.proj := rfl

@[simp] theorem tautologicalTotalHomeomorph_vector (x : TautologicalTotal) :
    localBlowdown (tautologicalTotalHomeomorph x) = x.snd.val := rfl

@[simp] theorem tautologicalTotalHomeomorph_zero (s : BlowupSphere) :
    tautologicalTotalHomeomorph ⟨s, 0⟩ = exceptionalPoint s := rfl

theorem tautologicalTotal_projection_continuous :
    Continuous (fun x : TautologicalTotal => x.proj) :=
  localBlowupSphere_continuous.comp tautologicalTotalHomeomorph.continuous

theorem tautologicalTotal_vector_continuous :
    Continuous (fun x : TautologicalTotal => x.snd.val) :=
  localBlowdown_continuous.comp tautologicalTotalHomeomorph.continuous

theorem tautologicalTotal_mk_isInducing (s : BlowupSphere) :
    IsInducing (fun z : tautologicalFiber s => (⟨s, z⟩ : TautologicalTotal)) := by
  apply tautologicalTotalHomeomorph.isInducing.of_comp_iff.mp
  apply IsInducing.subtypeVal.of_comp_iff.mp
  exact (isInducing_prodMkLeft s).comp IsInducing.subtypeVal

theorem tautologicalTotal_mk_isEmbedding (s : BlowupSphere) :
    IsEmbedding (fun z : tautologicalFiber s => (⟨s, z⟩ : TautologicalTotal)) := by
  refine ⟨tautologicalTotal_mk_isInducing s, ?_⟩
  exact Bundle.TotalSpace.mk_injective (F := ℂ) (E := fun s : BlowupSphere => tautologicalFiber s) s

end KnotHolonomy.Dots.Development.ImmersedCobordism

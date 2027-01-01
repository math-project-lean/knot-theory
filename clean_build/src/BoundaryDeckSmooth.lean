import BoundaryDeckAverage
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

/-! Finite actual deck averaging preserves global smoothness and an invariant
compact support. Every fiber map is the original scalar-plus-covector transport. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function
open scoped Topology ContDiff BigOperators
namespace P038.BoundaryDeckSmooth
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open P038BoundaryDeckFixed P038BoundaryDeckEquivariant
local notation "E" => BoundaryI01Atlas.E3
local notation "F" => BoundaryActualTransport.Fiber
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "T" => BoundaryActualTransport.transport S hS side

def deckLinear (i : (A).Chart) (g : ZMod ((A).order i)) : E ≃L[ℝ] E := by
  cases i with
  | inl c => exact BoundaryI01Atlas.fullDeck n hS.metric.1.ne' g
  | inr p => exact ContinuousLinearEquiv.refl ℝ E

def deckFiber (i : (A).Chart) (g : ZMod ((A).order i)) : F →L[ℝ] F := by
  cases i with
  | inl c => exact fullPair S hS side g
  | inr p => exact ContinuousLinearMap.id ℝ F

@[simp] theorem deckLinear_apply (i : (A).Chart) (g : ZMod ((A).order i)) (x : E) :
    deckLinear S hS side i g x = (A).deck i g x := by cases i <;> rfl

@[simp] theorem deckFiber_apply (i : (A).Chart) (g : ZMod ((A).order i)) (x : E) :
    deckFiber S hS side i g = (T).deck i g x := by cases i <;> rfl

theorem pairAverage_contDiff (i : (A).Chart) (v : E → F) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (pairAverage S hS side i v) := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  have he : pairAverage S hS side i v = fun x =>
      (((A).order i : ℝ)⁻¹) • ∑ g : ZMod ((A).order i),
        deckFiber S hS side i (-g) (v (deckLinear S hS side i g x)) := by
    funext x
    unfold pairAverage
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    rw [deckLinear_apply,deckFiber_apply S hS side i (-g) ((A).deck i g x)]
  rw [he]
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro g hg
  exact (deckFiber S hS side i (-g)).contDiff.comp
    (hv.comp (deckLinear S hS side i g).contDiff)

theorem pairAverage_zeroOutside (i : (A).Chart) (Q : Set E)
    (hSat : ∀ g : ZMod ((A).order i), (A).deck i g '' Q = Q)
    (v : E → F) (hv : ∀ x ∉ Q, v x = 0) :
    ∀ x ∉ Q, pairAverage S hS side i v x = 0 := by
  letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
  intro x hx
  have hout (g : ZMod ((A).order i)) : (A).deck i g x ∉ Q := by
    intro hg
    rw [← hSat g] at hg
    obtain ⟨y,hy,he⟩ := hg
    have hxy : y = x := (deckLinear S hS side i g).injective
      (by simpa only [deckLinear_apply] using he)
    exact hx (hxy ▸ hy)
  unfold pairAverage
  simp only [hv _ (hout _),map_zero,Finset.sum_const_zero,smul_zero]

def pairAverageLinear (i : (A).Chart) : (E → F) →ₗ[ℝ] (E → F) where
  toFun := pairAverage S hS side i
  map_add' v w := by
    letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
    funext x
    simp only [pairAverage,Pi.add_apply,map_add,Finset.sum_add_distrib,smul_add]
  map_smul' c v := by
    letI : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩
    funext x
    simp only [pairAverage,Pi.smul_apply,map_smul,← Finset.smul_sum]
    exact smul_comm _ _ _

#print axioms pairAverage_contDiff
#print axioms pairAverage_zeroOutside
#print axioms pairAverageLinear
end P038.BoundaryDeckSmooth

import ChartObservation
import WindowContinuity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 990000
set_option linter.unusedSectionVars false

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Knot036.Chart
open ShortIndex
variable {H G σ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {K : Set Plane} {F : Kernel}

abbrev Panel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :=
  TimeFamily (volume : Measure Plane) H

def Confined.push (h : Confined K F) (S : LocalL2 →L[ℝ] H) : Panel H :=
  h.columns.image S

theorem Confined.push_regular (h : Confined K F) (S : LocalL2 →L[ℝ] H) :
    (h.push S).Regular := by
  constructor
  · filter_upwards [h.regular.1] with p hp
    intro t ht
    exact (S.continuous.continuousAt).comp (hp t ht)
  intro t ht
  obtain ⟨g,hg,hg'⟩ := h.regular.2 t ht
  refine ⟨fun p => ‖S‖ * g p,hg.const_mul _,?_⟩
  filter_upwards [hg'] with p hp
  intro s hs
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp s hs) (norm_nonneg S))

theorem Confined.push_norm (h : Confined K F) (S : LocalL2 →L[ℝ] H) (hs : ‖S‖ ≤ 1)
    (t : ℝ) :
    ‖(h.push S).atTime 0 t‖ ≤ ‖h.columns.atTime 0 t‖ := by
  have he := h.columns.image_at 0 S t
  rw [ContinuousLinearMap.comp_zero] at he
  rw [Confined.push,he]
  exact (S.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    (one_mul _).le)

structure RowEvolution (u : σ → H) (j : σ → Plane → ℝ)
    (v l r : Panel H) (c : Panel G) (M : ℝ) : Prop where
  positive : 0 ≤ M
  norm : ∀ t ∈ Ioc 0 (1/2 : ℝ), ‖v.atTime 0 t‖ ≤ M
  cross : ∀ t ∈ Ioc 0 (1/2 : ℝ), ‖c.atTime 0 t‖ ≤ M / Real.sqrt t
  size : ∀ t ∈ Ioc 0 (1/2 : ℝ), (∫ y, ‖v.val t y‖ ^ 2) ≤ (M/t)^2
  residual : ∀ t ∈ Ioc 0 (1/2 : ℝ), (∫ y, ‖r.val t y‖ ^ 2) ≤ (M*t)^2
  derivative : ∀ y, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => v.val s y) (r.val t y - l.val t y) t
  majorL : l.Regular
  majorR : r.Regular
  regular : c.Regular
  initial : ∀ i, ∃ g : Plane → ℝ, MemLp g 2 volume ∧
    (∀ t ∈ Ioc 0 (1/2 : ℝ), ∀ y, |⟪v.val t y,u i⟫_ℝ| ≤ g y) ∧
    (∀ y, Tendsto (fun t => ⟪v.val t y,u i⟫_ℝ) (𝓝[>] 0) (𝓝 (j i y)))

def rowRead (r : σ → Plane → Fibre) (b : Plane → ℝ) (k : Fin 12) (i : σ) (y : Plane) :=
  b y * r i y k
def rowTrace (D : Reading) (b : Plane → ℝ) (k : Fin 12) (F : Kernel) (t : ℝ) (y : Plane) : ℝ :=
  b y * D (F t y) y k

#print axioms Panel
#print axioms Confined.push
#print axioms Confined.push_regular
#print axioms Confined.push_norm
#print axioms RowEvolution
#print axioms rowRead
#print axioms rowTrace
end Knot036.Chart
end

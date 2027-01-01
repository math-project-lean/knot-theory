import WholeBessel
import SchurColumns
import FrameIndex
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ α β H K E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T M : ℝ}

/-- Positive-time columns with values in an arbitrary Hilbert space.
The time zero map is supplied only when needed. -/
structure TimeFamily (μ : Measure α) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  val : ℝ → α → H
  mem : ∀ t : ℝ, 0 < t → MemLp (val t) 2 μ

namespace TimeFamily
variable (v : TimeFamily μ H)
local notation "Z" => Lp ℝ 2 μ

def atTime (A : Z →L[ℝ] H) (t : ℝ) : Z →L[ℝ] H :=
  if h : 0 < t then whole μ (v.val t) (v.mem t h) else A

theorem at_zero (A : Z →L[ℝ] H) : v.atTime A 0 = A := by simp [atTime]

theorem at_pos (A : Z →L[ℝ] H) (t : ℝ) (ht : 0 < t) :
    v.atTime A t = whole μ (v.val t) (v.mem t ht) := dif_pos ht

def image (D : H →L[ℝ] K) : TimeFamily μ K where
  val t p := D (v.val t p)
  mem t h := (v.mem t h).continuousLinearMap_comp D

theorem image_at (A : Z →L[ℝ] H) (D : H →L[ℝ] K) (t : ℝ) :
    (v.image D).atTime (D.comp A) t = D.comp (v.atTime A t) := by
  by_cases h : 0 < t
  · rw [at_pos _ _ t h,at_pos _ _ t h]
    exact (columnMap_comp (LinearIsometry.id : Z →ₗᵢ[ℝ] Z) (v.val t) (v.mem t h) D).symm
  simp [atTime,h]

theorem image_pos (A : Z →L[ℝ] H) (B : Z →L[ℝ] K) (D : H →L[ℝ] K) (t : ℝ) (ht : 0 < t) :
    (v.image D).atTime B t = D.comp (v.atTime A t) := by
  rw [← image_at,at_pos _ _ t ht,at_pos _ _ t ht]

theorem at_hs (A : Z →L[ℝ] H) (e : HilbertBasis ι ℝ H)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (hc : 0 ≤ c)
    (h : (∫ p, ‖v.val t p‖^2 ∂μ) ≤ c^2) : HSBound e (adjoint (v.atTime A t)) c := by
  rw [at_pos _ _ t ht]
  exact whole_bessel μ (v.val t) (v.mem t ht) e c hc h

theorem at_finite (A : Z →L[ℝ] H) (j : E →ₗᵢ[ℝ] Z)
    (e : HilbertBasis ι ℝ E) (f : HilbertBasis κ ℝ H) (t : ℝ) (ht : 0 < t) :
    ∃ c, HSBound e ((v.atTime A t).comp j.toContinuousLinearMap) c := by
  rw [at_pos _ _ t ht]
  exact column_hs μ j (v.val t) (v.mem t ht) e f

theorem at_norm [SigmaFinite μ] [SigmaFinite ν] (A : Z →L[ℝ] H)
    (j : H →ₗᵢ[ℝ] Lp ℝ 2 ν) (t : ℝ) (ht : 0 < t) (k : α → β → ℝ)
    (hk : Measurable (fun p : α × β => k p.1 p.2))
    (hkernel : ∀ᵐ a ∂μ, (fun b => (j (v.val t a)) b) =ᵐ[ν] k a)
    (c : ℝ) (hc : 0 ≤ c)
    (hrow : ∀ᵐ a ∂μ, Integrable (k a) ν ∧ (∫ b, |k a b| ∂ν) ≤ c)
    (hcol : ∀ᵐ b ∂ν, Integrable (fun a => k a b) μ ∧ (∫ a, |k a b| ∂μ) ≤ c) :
    ‖v.atTime A t‖ ≤ c := by
  rw [at_pos _ _ t ht]
  exact columnMap_schur (LinearIsometry.id : Z →ₗᵢ[ℝ] Z) j _ (v.mem t ht) k hk hkernel c hc hrow hcol

theorem pair (A : Z →L[ℝ] H) (t : ℝ) (ht : 0 < t) (x : Z) (y : H) :
    ⟪v.atTime A t x,y⟫_ℝ = ∫ p, x p * ⟪v.val t p,y⟫_ℝ ∂μ := by
  rw [at_pos _ _ t ht]
  exact columnMap_inner (LinearIsometry.id : Z →ₗᵢ[ℝ] Z) _ (v.mem t ht) x y

theorem symmetry (L : TimeFamily μ H)
    (A B : Z →L[ℝ] H)
    (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t)
    (h : ∀ᵐ p ∂μ, ∀ᵐ q ∂μ, ⟪L.val s p,v.val t q⟫_ℝ = ⟪v.val s p,L.val t q⟫_ℝ)
    (x y : Z) :
    ⟪L.atTime B s x, v.atTime A t y⟫_ℝ = ⟪v.atTime A s x,L.atTime B t y⟫_ℝ := by
  rw [L.pair B s hs,v.pair A s hs]
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  rw [real_inner_comm (v.atTime A t y),real_inner_comm (L.atTime B t y),
    v.pair A t ht,L.pair B t ht]
  refine congrArg (fun a : ℝ => x p * a) (integral_congr_ae ?_)
  filter_upwards [hp] with q hq
  rw [real_inner_comm (L.val s p),real_inner_comm (v.val s p),hq]

#print axioms atTime
#print axioms at_zero
#print axioms at_pos
#print axioms image
#print axioms image_at
#print axioms image_pos
#print axioms at_hs
#print axioms at_finite
#print axioms at_norm
#print axioms pair
#print axioms symmetry
end TimeFamily
end Knot036.ShortIndex
end

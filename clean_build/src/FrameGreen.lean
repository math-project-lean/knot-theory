import FramePairing
import FrameReturn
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

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
    (P : Excision.Piece σ τ)
    {j : P.H →ₗᵢ[ℝ] Lp ℝ 2 μ} {k : P.Y →ₗᵢ[ℝ] Lp ℝ 2 ν}

/-- One integration by parts on test sections for each of the two families.
The strong second-order source, adjoint target and first-order columns are
all evaluated at precisely the same centre. -/
structure GreenColumns (a : TimeFamily μ P.X) (l : TimeFamily μ P.H)
    (b : TimeFamily ν P.X) (v : TimeFamily ν P.Y) : Prop where
  first : ∀ᵐ p ∂μ, ∀ s : ℝ, 0 < s → ∀ x,
    ⟪l.val s p,P.J (P.src x)⟫_ℝ = ⟪P.D (a.val s p),P.D (P.src x)⟫_ℝ
  second : ∀ᵐ p ∂ν, ∀ s : ℝ, 0 < s → ∀ x,
    ⟪P.D (P.src x),v.val s p⟫_ℝ = ⟪P.J (P.src x),P.J (b.val s p)⟫_ℝ
  ca : (a.image P.D).Regular
  cb : (b.image P.J).Regular

namespace GreenColumns
variable {P}
    {a : TimeFamily μ P.X} {l : TimeFamily μ P.H}
    {b : TimeFamily ν P.X} {v : TimeFamily ν P.Y}
    (G : GreenColumns P a l b v)
include G

theorem source_pair :
    SymmetricColumns (a.image P.J) l ∧ SelfSymmetric (a.image P.J) l := by
  have hp (p q : α) (s t : ℝ)
      (h : ∀ x, ⟪l.val s p,P.J (P.src x)⟫_ℝ = ⟪P.D (a.val s p),P.D (P.src x)⟫_ℝ)
      (h' : ∀ x, ⟪l.val t q,P.J (P.src x)⟫_ℝ = ⟪P.D (a.val t q),P.D (P.src x)⟫_ℝ) :
      ⟪l.val s p,P.J (a.val t q)⟫_ℝ = ⟪P.J (a.val s p),l.val t q⟫_ℝ := by
    rw [first_extend P _ _ h,real_inner_comm (l.val t q),first_extend P _ _ h',real_inner_comm]
  constructor
  · intro s hs t ht
    filter_upwards [G.first] with p h
    filter_upwards [G.first] with q h'
    exact hp p q s t (h s hs) (h' t ht)
  · filter_upwards [G.first] with p h
    exact fun s hs t ht => hp p p s t (h s hs) (h t ht)

theorem target_pair :
    SymmetricColumns v (b.image P.D) ∧ SelfSymmetric v (b.image P.D) := by
  have hp (p q : β) (s t : ℝ)
      (h : ∀ x, ⟪P.D (P.src x),v.val s p⟫_ℝ = ⟪P.J (P.src x),P.J (b.val s p)⟫_ℝ)
      (h' : ∀ x, ⟪P.D (P.src x),v.val t q⟫_ℝ = ⟪P.J (P.src x),P.J (b.val t q)⟫_ℝ) :
      ⟪P.D (b.val s p),v.val t q⟫_ℝ = ⟪v.val s p,P.D (b.val t q)⟫_ℝ := by
    rw [second_extend P _ _ h',real_inner_comm (P.D (b.val t q)),second_extend P _ _ h,real_inner_comm]
  constructor
  · intro s hs t ht
    filter_upwards [G.second] with p h
    filter_upwards [G.second] with q h'
    exact hp p q s t (h s hs) (h' t ht)
  · filter_upwards [G.second] with p h
    exact fun s hs t ht => hp p p s t (h s hs) (h t ht)

#print axioms source_pair
#print axioms target_pair
end GreenColumns
end Knot036.ShortIndex
end

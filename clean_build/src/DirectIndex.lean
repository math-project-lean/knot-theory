import FrameLifts
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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

namespace GreenColumns
variable {P}
  {a : TimeFamily μ P.X} {l : TimeFamily μ P.H}
  {b : TimeFamily ν P.X} {v : TimeFamily ν P.Y}
  {r : TimeFamily μ P.H} {w : TimeFamily ν P.Y}
  (G : GreenColumns P a l b v)
  (hd : DenseRange (fun i => P.J (P.src i)))
  (ha : Evolution j (fun i => P.J (P.src i)) (a.image P.J) l r T M)
  (hb : Evolution k P.tgt v (b.image P.D) w T M)
local notation "uA" => ha.outer hd G.source_pair.1
local notation "uB" => hb.outer P.target_dense G.target_pair.1
local notation "j₀" => j.toContinuousLinearMap
local notation "k₀" => k.toContinuousLinearMap

/- The whole diagonal formula now uses only the two sets of smooth columns.
All Hilbert basis choices, separability and operator paths are internal. -/
include G hd ha hb in
theorem direct_index (h₁ : ∀ s ∈ Ioc 0 T, ‖(a.image P.D).atTime 0 s‖ ≤ M / Real.sqrt s)
    (h₂ : ∀ s ∈ Ioc 0 T, ‖(b.image P.J).atTime 0 s‖ ≤ M / Real.sqrt s)
    {d : ℝ → α → ℝ} {d' : ℝ → β → ℝ}
    (D : ReturnValue (a.image P.J) r T d) (D' : ReturnValue v w T d')
    {I : Type*} {f : Filter I} {t : I → ℝ}
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t f (𝓝 0)) :
    P.D.IsFredholm ∧ IsCompactOperator P.J ∧ Function.Injective P.J ∧
    Tendsto (fun i => (∫ p, d (2*t i) p ∂μ) - ∫ q, d' (2*t i) q ∂ν) f (𝓝 (P.D.index : ℝ)) := by
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℝ P.H
  obtain ⟨_,e',_⟩ := exists_hilbertBasis ℝ P.Y
  obtain ⟨_,z,_⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  obtain ⟨_,z',_⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν)
  letI := ha.countable hd e
  letI := hb.countable P.target_dense e'
  let C := ha.columns hd G.source_pair.1 G.source_pair.2 D
  let C' := hb.columns P.target_dense G.target_pair.1 G.target_pair.2 D'
  exact frame_index P e e' z z' (G.lifts hd ha hb) ha.positive
    (ha.estimates hd G.source_pair.1 e) (hb.estimates P.target_dense G.target_pair.1 e')
    (G.cross hd ha hb e e' h₁ h₂) C C' ht hlim

#print axioms direct_index
end GreenColumns
end Knot036.ShortIndex
end

import FrameGreen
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

def lifts : GraphLifts P.J P.D (uA).innerPath (uB).innerPath where
  a s := (a.atTime 0 s).comp j₀
  b s := (b.atTime 0 s).comp k₀
  source s hs x := by
    change P.J (a.atTime 0 s (j x)) = (a.image P.J).atTime (adjoint j₀) s (j x)
    rw [a.image_pos 0 _ P.J s hs,comp_apply]
  target s hs y := by
    change P.D (b.atTime 0 s (k y)) = (b.image P.D).atTime 0 s (k y)
    rw [b.image_pos 0 _ P.D s hs,comp_apply]
  first s hs x z := by
    change ⟪l.atTime 0 s (j x),P.J z⟫_ℝ = ⟪P.D (a.atTime 0 s (j x)),P.D z⟫_ℝ
    rw [l.at_pos _ _ hs,a.at_pos _ _ hs]
    exact frame_first P μ _ _ _ _ (G.first.mono fun _ h => h s hs) _ _
  second s hs z y := by
    change ⟪P.D z,v.atTime (adjoint k₀) s (k y)⟫_ℝ = ⟪P.J z,P.J (b.atTime 0 s (k y))⟫_ℝ
    rw [v.at_pos _ _ hs,b.at_pos _ _ hs]
    exact frame_second P ν _ _ _ _ (G.second.mono fun _ h => h s hs) _ _
  ca s hs x := by
    have h := G.ca.continuousAt (P.D.comp (0 : Lp ℝ 2 μ →L[ℝ] P.X)) s hs (j x)
    simp only [TimeFamily.image_at,comp_apply] at h
    exact h
  cb s hs y := by
    have h := G.cb.continuousAt (P.J.comp (0 : Lp ℝ 2 ν →L[ℝ] P.X)) s hs (k y)
    simp only [TimeFamily.image_at,comp_apply] at h
    exact h

theorem source_cross (s : ℝ) :
    (G.lifts hd ha hb).pair.X s = ((a.image P.D).atTime (P.D.comp (0 : Lp ℝ 2 μ →L[ℝ] P.X)) s).comp j₀ := by
  rw [a.image_at]
  rfl

theorem target_cross (s : ℝ) :
    (G.lifts hd ha hb).pair.Y s = ((b.image P.J).atTime (P.J.comp (0 : Lp ℝ 2 ν →L[ℝ] P.X)) s).comp k₀ := by
  rw [b.image_at]
  rfl

private theorem compose_frame_le {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (V : Z →L[ℝ] H) (F : K →ₗᵢ[ℝ] Z) :
    ‖V.comp F.toContinuousLinearMap‖ ≤ ‖V‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  exact (V.le_opNorm (F x)).trans_eq (congrArg (fun t => ‖V‖ * t) (F.norm_map x))

theorem cross (e : HilbertBasis ι ℝ P.H) (f : HilbertBasis κ ℝ P.Y)
    (h₁ : ∀ s ∈ Ioc 0 T, ‖(a.image P.D).atTime 0 s‖ ≤ M / Real.sqrt s)
    (h₂ : ∀ s ∈ Ioc 0 T, ‖(b.image P.J).atTime 0 s‖ ≤ M / Real.sqrt s) :
    CrossBounds (G.lifts hd ha hb).pair e T M := by
  constructor
  · intro s hs
    rw [G.source_cross hd ha hb]
    refine (compose_frame_le _ j).trans ?_
    have h := h₁ s hs
    rw [TimeFamily.at_pos _ 0 _ hs.1] at h
    rw [TimeFamily.at_pos _ _ _ hs.1]
    exact h
  · intro s hs
    rw [G.target_cross hd ha hb]
    refine (compose_frame_le _ k).trans ?_
    have h := h₂ s hs
    rw [TimeFamily.at_pos _ 0 _ hs.1] at h
    rw [TimeFamily.at_pos _ _ _ hs.1]
    exact h
  · intro s hs
    rw [G.source_cross hd ha hb]
    exact (a.image P.D).at_finite _ j e f s hs.1

#print axioms lifts
#print axioms source_cross
#print axioms target_cross
#print axioms cross
end GreenColumns
end Knot036.ShortIndex
end

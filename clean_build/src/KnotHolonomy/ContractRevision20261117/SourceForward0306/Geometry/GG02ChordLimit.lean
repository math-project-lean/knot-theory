import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02CurveChord
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- Every shrinking positive-length subdivision cell has the correct actual
chord velocity, directly from C1 regularity. No polygon-velocity limit is assumed. -/
theorem actualChordVelocity_tendsto (f v : ℝ → Model 4) (t A B : ℝ)
    (hf : ∀s∈Icc A B,HasDerivAt f (v s) s) (hv : ContinuousAt v t)
    (an bn : ℕ → ℝ) (hab : ∀n,an n<bn n)
    (haB : ∀n,A≤an n) (hbB : ∀n,bn n≤B)
    (hal : Tendsto an atTop (𝓝 t)) (hbl : Tendsto bn atTop (𝓝 t)) :
    Tendsto (fun n => actualChordVelocity f (an n) (bn n)) atTop (𝓝 (v t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hvδ⟩ := Metric.continuousAt_iff.mp hv (ε/2) (by linarith)
  obtain ⟨Na,hNa⟩ := Metric.tendsto_atTop.mp hal δ hδ
  obtain ⟨Nb,hNb⟩ := Metric.tendsto_atTop.mp hbl δ hδ
  refine ⟨max Na Nb,?_⟩
  intro n hn
  have han := hNa n (le_trans (le_max_left _ _) hn)
  have hbn := hNb n (le_trans (le_max_right _ _) hn)
  have han' := abs_lt.mp (show |an n-t|<δ by simpa only [Real.dist_eq] using han)
  have hbn' := abs_lt.mp (show |bn n-t|<δ by simpa only [Real.dist_eq] using hbn)
  have hbound : ∀s∈Icc (an n) (bn n),‖v s-v t‖≤ε/2 := by
    intro s hs
    have hsδ : dist s t<δ := by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact le_of_lt (by simpa only [dist_eq_norm] using hvδ hsδ)
  have h := actualChordVelocity_error f v (v t) (an n) (bn n) (ε/2) (hab n)
    (fun s hs => hf s ⟨le_trans (haB n) hs.1,le_trans hs.2 (hbB n)⟩) hbound
  rw [dist_eq_norm]
  exact lt_of_le_of_lt h (by linarith)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualChordVelocity_tendsto

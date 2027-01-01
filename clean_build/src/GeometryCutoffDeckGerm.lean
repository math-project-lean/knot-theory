import GeometryCutoffDeckPacket
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 250000
open Set Function Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038CutoffDeckPacket
open P038NativePacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F) {i : A.Chart} {K : Set A.Model}
  (c : P038.Cutoffs.NativeCutoff A i K) {t : ℕ}
  (G : A.Model → NativeE t →L[ℝ] F i) (f : A.Model → NativeE t)

/-- The produced invariant cutoff factors out of the SAME original
finite deck average. This retains all native points, including axes. -/
theorem field_factor (x : A.Model) :
    field A F R c G f x = c.value x • average A F R i (fun y => G y (f y)) x := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hx : x ∈ A.domain i
  · unfold field average
    rw [if_pos hx,if_pos hx]
    unfold averageRaw
    have he (k : ZMod (A.order i)) :
        R.deck i (-k) (A.deck i k x) (c.value (A.deck i k x) • G (A.deck i k x) (f (A.deck i k x))) =
        c.value x • R.deck i (-k) (A.deck i k x) (G (A.deck i k x) (f (A.deck i k x))) := by
      rw [c.invariant k x hx,map_smul]
    simp only [he,← Finset.smul_sum]
    exact smul_comm _ _ _
  · unfold field average
    rw [if_neg hx,if_neg hx,smul_zero]

theorem field_same_germ (c₂ : P038.Cutoffs.NativeCutoff A i K) (x : A.Model) (hx : x ∈ K) :
    field A F R c G f =ᶠ[𝓝 x] field A F R c₂ G f := by
  filter_upwards [c.open_plateau.mem_nhds (c.contains hx),c₂.open_plateau.mem_nhds (c₂.contains hx)] with y hy hy₂
  rw [field_factor A F R c G f y,field_factor A F R c₂ G f y,
    c.one y hy,c₂.one y hy₂]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038CutoffDeckPacket

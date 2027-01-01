import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ActualSpatialDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
theorem mix_space_time {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f B : E × ℝ → F) (u : E × ℝ)
    (A : E →L[ℝ] F) (ha : HasFDerivAt (fun x => f (x,u.2)) A u.1)
    (hb : ContinuousAt B u)
    (ht : ∀ᶠ q in 𝓝 u, HasDerivAt (fun s => f (q.1,s)) (B q) q.2) :
    HasFDerivAt f (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ (B u))) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at ha ⊢
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨a,ha0,ha'⟩ := Metric.eventually_nhds_iff.mp (ha he)
  have H := ht.and (hb.preimage_mem_nhds (Metric.ball_mem_nhds (B u) he))
  obtain ⟨d,hd,Hd⟩ := Metric.eventually_nhds_iff.mp H
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min a d,lt_min ha0 hd,?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hf := (norm_fst_le h).trans_lt hh
  have hs := (norm_snd_le h).trans_lt hh
  have ea := @ha' h.1 (by simpa using hf.trans_le (min_le_left _ _))
  let x := u.1+h.1
  let S := Metric.ball u.2 d
  let G := fun s => f (x,s)-s • B u
  have good (s : ℝ) (hs' : s ∈ S) : dist (x,s) u < d := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [x,dist_eq_norm] using hf.trans_le (min_le_right _ _)) (Metric.mem_ball.mp hs')
  have der (s : ℝ) (hs' : s ∈ S) : HasDerivAt G (B (x,s)-B u) s := by
    have hc : HasDerivAt (fun t : ℝ => t • B u) (B u) s := by simpa using (hasDerivAt_id s).smul_const (B u)
    exact ((Hd (good _ hs')).1).sub hc
  have bound (s : ℝ) (hs' : s ∈ S) : ‖B (x,s)-B u‖ ≤ ε/2 := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp (Hd (good _ hs')).2).le
  have hs0 : u.2 ∈ S := Metric.mem_ball_self hd
  have hs1 : u.2+h.2 ∈ S := by simpa [S,Metric.mem_ball,dist_eq_norm] using hs.trans_le (min_le_right _ _)
  have HB := (convex_ball u.2 d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (der s hs).hasDerivWithinAt) bound hs0 hs1
  have eqn : f (u+h)-f u-(A.coprod (ContinuousLinearMap.toSpanSingleton ℝ (B u))) h =
      (G (u.2+h.2)-G u.2) + (f (x,u.2)-f u-A h.1) := by
    change f (x,u.2+h.2)-f (u.1,u.2)-(A h.1+h.2 • B u) = _
    dsimp [G];rw [add_smul];abel
  rw [eqn]
  refine (norm_add_le _ _).trans ?_
  have HB' : ‖G (u.2+h.2)-G u.2‖ ≤ ε/2*‖h.2‖ := by simpa using HB
  have ea' : ‖f (x,u.2)-f u-A h.1‖ ≤ ε/2*‖h.1‖ := ea
  linarith [HB'.trans (mul_le_mul_of_nonneg_left (norm_snd_le h) he.le),
    ea'.trans (mul_le_mul_of_nonneg_left (norm_fst_le h) he.le)]
#print axioms mix_space_time
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04

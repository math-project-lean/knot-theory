import Curve708ChordControl
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem timedChord_position_bound (f v : ℝ → E) {a b t ε : ℝ}
    (hab : a<b) (ht : t∈Icc a b)
    (hd : ∀ s∈Icc a b,HasDerivAt f (v s) s)
    (hv : ∀ s∈Icc a b,‖chordVelocity f a b-v s‖≤ε) :
    ‖timedChord f a b t-f t‖≤ε*(t-a) := by
  let g : ℝ → E := fun s=>timedChord f a b s-f s
  have dg : ∀ s∈Icc a b,HasDerivAt g (chordVelocity f a b-v s) s :=
    by
      intro s hs
      convert (timedChord_hasDerivAt f s).sub (hd s hs) using 1
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs=>(dg s hs).differentiableAt)
    (fun s hs=>by rw [(dg s hs).deriv];exact hv s hs)
    (convex_Icc a b) (left_mem_Icc.mpr hab.le) ht
  have ga : g a=0 := by simp [g,(timedChord_endpoints f hab).1]
  simpa [ga,g,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using h
/-- A single mesh threshold controls every chord of the genuine C¹ curve,
with unchanged endpoints and uniform position and velocity errors. -/
theorem uniform_chord_approximation (f v : ℝ → E) {A B ε : ℝ}
    (hd : ∀ t∈Icc A B,HasDerivAt f (v t) t)
    (cv : ContinuousOn v (Icc A B)) (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ a b : ℝ,A≤a → b≤B → a<b → b-a<δ →
      (timedChord f a b a=f a ∧ timedChord f a b b=f b) ∧
      ∀ t∈Icc a b,‖chordVelocity f a b-v t‖≤ε ∧
        ‖timedChord f a b t-f t‖≤ε*(b-a) := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cv) ε he
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb hab mesh
  have sub : Icc a b⊆Icc A B := fun t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
  have dv : ∀ t∈Icc a b,‖chordVelocity f a b-v t‖≤ε := by
    intro t ht
    apply chord_velocity_close f v hab ht (fun s hs=>hd s (sub hs))
    intro s hs
    have dst : dist s t<δ := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩).trans_lt mesh
    simpa [dist_eq_norm] using (hmod s (sub hs) t (sub ht) dst).le
  refine ⟨timedChord_endpoints f hab,?_⟩
  intro t ht
  exact ⟨dv t ht,(timedChord_position_bound f v hab ht (fun s hs=>hd s (sub hs)) dv).trans
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) he.le)⟩
theorem uniform_chord_tangent_approximation (f v : ℝ → E) {A B ε : ℝ}
    (hd : ∀ t∈Icc A B,HasDerivAt f (v t) t)
    (cv : ContinuousOn v (Icc A B)) (he : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ a b : ℝ,A≤a → b≤B → a<b → b-a<δ →
      ∀ t∈Icc a b,dist (timedChord f a b t,chordVelocity f a b) (f t,v t)<ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_chord_approximation f v hd cv (half_pos he)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro a b ha hb hab mesh t ht
  obtain ⟨vel,pos⟩ := (h a b ha hb hab (mesh.trans_le (min_le_left _ _))).2 t ht
  have width : b-a≤1 := (mesh.trans_le (min_le_right _ _)).le
  have pp : ‖timedChord f a b t-f t‖<ε :=
    (pos.trans (mul_le_of_le_one_right (half_pos he).le width)).trans_lt (half_lt_self he)
  have vv : ‖chordVelocity f a b-v t‖<ε := vel.trans_lt (half_lt_self he)
  simpa [Prod.dist_eq,dist_eq_norm,max_lt_iff] using And.intro pp vv
#print axioms uniform_chord_tangent_approximation
#print axioms timedChord_position_bound
#print axioms uniform_chord_approximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

import Physical705ChartSmallDiameter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The actual affine chord on its original time interval. -/
def timedChord (f : ℝ → E) (a b t : ℝ) : E :=
  f a + ((t-a)/(b-a)) • (f b-f a)
def chordVelocity (f : ℝ → E) (a b : ℝ) : E := (b-a)⁻¹ • (f b-f a)
theorem timedChord_endpoints (f : ℝ → E) {a b : ℝ} (hab : a<b) :
    timedChord f a b a=f a ∧ timedChord f a b b=f b := by
  simp [timedChord,ne_of_gt (sub_pos.mpr hab)]
theorem chord_remainder_bound (f v : ℝ → E) {a b t ε : ℝ}
    (hab : a≤b) (_ht : t∈Icc a b)
    (hd : ∀ s∈Icc a b,HasDerivAt f (v s) s)
    (hv : ∀ s∈Icc a b,‖v s-v t‖≤ε) :
    ‖f b-f a-(b-a) • v t‖≤ε*(b-a) := by
  let g : ℝ → E := fun s=>f s-s • v t
  have dg : ∀ s∈Icc a b,HasDerivAt g (v s-v t) s := by
    intro s hs
    convert (hd s hs).sub ((hasDerivAt_id s).smul_const (v t)) using 1
    · funext u; rfl
    · simp
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs=>(dg s hs).differentiableAt)
    (fun s hs=>by rw [(dg s hs).deriv];exact hv s hs)
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have eq : g b-g a=f b-f a-(b-a) • v t := by dsimp [g]; rw [sub_smul]; abel
  rw [eq,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hb
  exact hb
 theorem chord_velocity_close (f v : ℝ → E) {a b t ε : ℝ}
    (hab : a<b) (ht : t∈Icc a b)
    (hd : ∀ s∈Icc a b,HasDerivAt f (v s) s)
    (hv : ∀ s∈Icc a b,‖v s-v t‖≤ε) :
    ‖chordVelocity f a b-v t‖≤ε := by
  have pos : 0<b-a := sub_pos.mpr hab
  have eq : chordVelocity f a b-v t =
      (b-a)⁻¹ • (f b-f a-(b-a) • v t) := by
    simp [chordVelocity,smul_sub,smul_smul,ne_of_gt pos]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  have h := mul_le_mul_of_nonneg_left (chord_remainder_bound f v hab.le ht hd hv) (le_of_lt (inv_pos.mpr pos))
  have cancel : (b-a)⁻¹ * (ε*(b-a)) = ε := by field_simp
  rwa [cancel] at h
 theorem timedChord_hasDerivAt (f : ℝ → E) {a b : ℝ} (t : ℝ) :
    HasDerivAt (timedChord f a b) (chordVelocity f a b) t := by
  unfold timedChord chordVelocity
  convert
    ((((hasDerivAt_id t).sub_const a).mul_const (b-a)⁻¹).smul_const (f b-f a)).const_add (f a) using 1 <;> simp [div_eq_mul_inv]
#print axioms chord_remainder_bound
#print axioms chord_velocity_close
#print axioms timedChord_hasDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

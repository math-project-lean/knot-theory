import P053OriginalNativeLocalizationBound

/-! Composition of already constructed chart maps. These elementary norm
lemmas keep elaboration independent of the geometry; actual callers supply
only the proved finite coefficient and original completion estimates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 80000
namespace P053.ChartNormComposition
variable {D St X Y Z H : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
  [SeminormedAddCommGroup H]

theorem weighted_localization
    (L : D → St) (T : St → X) (J : St → Y) (U : St → H) (I : D → H)
    (W : X →L[ℝ] Z) (o : ℝ) (ho : 0 ≤ o)
    (hL : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖U (L a)‖ ≤ c * ‖I a‖)
    (hT : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧ ∀ s,
      ‖T s‖ ≤ Fwd*‖J s‖ ∧ ‖J s‖ ≤ Rev*‖T s‖)
    (hJ : ∀ s, ‖J s‖ ≤ o*‖U s‖) :
    ∃ b : ℝ, ∀ a, ‖W (T (L a))‖ ≤ b * ‖I a‖ := by
  obtain ⟨c,hc,hL⟩ := hL
  obtain ⟨Fwd,Rev,hFwd,hRev,hT⟩ := hT
  refine ⟨((‖W‖*Fwd)*o)*c,?_⟩
  intro a
  calc
    ‖W (T (L a))‖ ≤ ‖W‖*‖T (L a)‖ := W.le_opNorm _
    _ ≤ ‖W‖*(Fwd*‖J (L a)‖) := mul_le_mul_of_nonneg_left (hT _).1 (norm_nonneg _)
    _ ≤ ‖W‖*(Fwd*(o*‖U (L a)‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ _) hFwd.le) (norm_nonneg _)
    _ ≤ ‖W‖*(Fwd*(o*(c*‖I a‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hL a) ho) hFwd.le) (norm_nonneg _)
    _ = _ := by ring

theorem reconstruction (R : D → St) (T : St → X) (J : St → Y) (U : St → H)
    (G : D → X) (r : D → ℝ) (o : ℝ) (ho : 0 ≤ o)
    (hT : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧ ∀ s,
      ‖T s‖ ≤ Fwd*‖J s‖ ∧ ‖J s‖ ≤ Rev*‖T s‖)
    (hU : ∀ s, ‖U s‖ ≤ o*‖J s‖)
    (hG : ∀ a, T (R a) = G a)
    (hb : ∃ b : ℝ, 0 ≤ b ∧ ∀ a, ‖G a‖ ≤ b * r a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖U (R a)‖ ≤ c*r a := by
  obtain ⟨Fwd,Rev,hFwd,hRev,hT⟩ := hT
  obtain ⟨b,hb,hbound⟩ := hb
  refine ⟨(o*Rev)*b,mul_nonneg (mul_nonneg ho hRev.le) hb,?_⟩
  intro a
  calc
    ‖U (R a)‖ ≤ o*‖J (R a)‖ := hU _
    _ ≤ o*(Rev*‖T (R a)‖) := mul_le_mul_of_nonneg_left (hT _).2 ho
    _ = o*(Rev*‖G a‖) := by rw [hG]
    _ ≤ o*(Rev*(b*r a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound a) hRev.le) ho
    _ = _ := by ring

#print axioms weighted_localization
#print axioms reconstruction
end P053.ChartNormComposition

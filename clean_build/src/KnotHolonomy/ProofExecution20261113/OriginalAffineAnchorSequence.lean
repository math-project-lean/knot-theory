import KnotHolonomy.ProofExecution20261113.OriginalOneAffineResponseSupportsTheTwoNormIteration

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113.OriginalOneAffineResponseSupportsTheTwoNormIteration
open private tail tail_zero tail_smooth tail_local tail_map affine_response
  compare_fixed_points force force_zero force_map OpBounds opBounds_mono
  force_diff force_diff_input affine_row from
  KnotHolonomy.ProofExecution20261113.OriginalOneAffineResponseSupportsTheTwoNormIteration

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineAnchorSequence

universe u v w z yu

section

variable {E : Type u} {F : Type v} {Z : Type w} {X : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [CompleteSpace Z] in
private theorem tail_bounds (j : Z →L[ℝ] X) (K : Z →L[ℝ] E →L[ℝ] E)
    (D : ℝ) (hD : 0 < D) (h : ∀ u, ‖K u‖ ≤ D * ‖j u‖) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ OpBounds j K (fun u => tail (K u)) r C := by
  obtain ⟨s,L,hs,hL,hh⟩ := tail_local (E := E)
  let C := D + L*D
  have hc : D ≤ C := le_add_of_nonneg_right (by positivity)
  have hc' : L*D ≤ C := le_add_of_nonneg_left hD.le
  have hK (u : Z) (hu : ‖j u‖ ≤ s/D) : ‖K u‖ ≤ s := by
    rw [le_div_iff₀ hD] at hu
    exact (h u).trans (by rw [mul_comm]; exact hu)
  have htail (u v : Z) (hu : ‖j u‖ ≤ s/D) (hv : ‖j v‖ ≤ s/D) :
      ‖tail (K u) - tail (K v)‖ ≤ C * ‖j u - j v‖ := by
    calc
      _ ≤ L * ‖K u - K v‖ := hh _ _ (hK u hu) (hK v hv)
      _ ≤ L * (D * ‖j u - j v‖) := by
        rw [← map_sub, ← map_sub]
        exact mul_le_mul_of_nonneg_left (h _) hL.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
  refine ⟨s/D,C,by positivity,hD.trans_le hc,?_⟩
  intro u v hu hv
  have h0 : ‖j 0‖ ≤ s/D := by rw [map_zero,norm_zero]; positivity
  have ht := htail u 0 hu h0
  simp only [map_zero, tail_zero, sub_zero] at ht
  refine ⟨(h u).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    ht,?_,htail u v hu hv⟩
  rw [← map_sub, ← map_sub]
  exact (h _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

private theorem small_radii (r C M : ℝ) (hr : 0 < r) (hC : 1 ≤ C) (hM : 0 ≤ M) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ρ ≤ r ∧ δ ≤ ρ ∧ C * δ ≤ ρ/2 ∧
      C^3 * ρ ≤ 1/4 ∧ C^2 * (ρ + 2*(C*ρ)*M + 2*C*ρ) ≤ 1/4 := by
  let A := C^2 * (1 + 2*C*M + 2*C)
  have hc : 0 < C := by linarith
  have ha : 0 < A := by unfold A; positivity
  let ρ := min r ((1/4:ℝ) / A)
  have hp : 0 < ρ := lt_min hr (by positivity)
  have hsmall : A * ρ ≤ 1/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (min_le_right _ _)
  have h3 : C^3 ≤ A := by
    rw [pow_succ]
    unfold A
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hc, mul_nonneg hc.le hM]) (sq_nonneg _)
  refine ⟨ρ,ρ/(2*C),hp,by positivity,min_le_left _ _,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2*C)]
    exact le_mul_of_one_le_right hp.le (by linarith)
  · apply le_of_eq
    rw [← mul_div_assoc, div_eq_div_iff (by positivity : (2:ℝ)*C ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    ring
  · exact (mul_le_mul_of_nonneg_right h3 hp.le).trans hsmall
  · exact (show C^2 * (ρ + 2*(C*ρ)*M + 2*C*ρ) = A*ρ by unfold A; ring).le.trans hsmall

/-- j = scalar multiplication by φ followed by H⁴ restriction.
    ι = 1-form multiplication by φ followed by H³ restriction.
    G is already the W inverse precomposed with P. -/
private def iterate (K : Z →L[ℝ] E →L[ℝ] E) (d : Z →L[ℝ] E)
    (G : E →L[ℝ] Z) (anchor a : E) (u : Z) : Z :=
  G (force (K u) (tail (K u)) a (a-anchor) (d u))

omit [CompleteSpace Z] in
private theorem iterate_continuous (K : Z →L[ℝ] E →L[ℝ] E) (d : Z →L[ℝ] E)
    (G : E →L[ℝ] Z) (anchor a : E) :
    Continuous (iterate K d G anchor a) := by
  have ht : Continuous fun z => tail (K z) := tail_smooth.continuous.comp K.continuous
  unfold iterate force
  exact G.continuous.comp
    (((continuous_const (y := a - anchor)).add
      (K.continuous.clm_apply (continuous_const (y := a - anchor)))).add
      (ht.clm_apply ((K.continuous.clm_apply (continuous_const (y := a))).sub d.continuous)))

private theorem uniform_anchor (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (hK : ∀ u v, ι (K u v) = K₀ u (ι v))
    (r C M : ℝ) (hr : 0 < r) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hG : ‖G‖ ≤ C) (hd : ‖d‖ ≤ C)
    (hg : ∀ v, ‖j (G v)‖ ≤ C * ‖ι v‖)
    (hd₀ : ∀ u, ‖ι (d u)‖ ≤ C * ‖j u‖)
    (hh : OpBounds j K (fun u => tail (K u)) r C)
    (hl : OpBounds j K₀ (fun u => tail (K₀ u)) r C) :
    ∃ ρ δ D : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < D ∧ ρ ≤ r ∧
    ∀ anchor : E,
      let ok := fun a => ‖ι a‖ ≤ M ∧ ‖ι (a-anchor)‖ ≤ δ
      let fixed := fun a u => iterate K d G anchor a u = u ∧ ‖j u‖ ≤ ρ
      (∀ a, ok a → ∃ u, fixed a u) ∧
      (∀ a b u v, ok a → fixed a u → fixed b v →
        ‖j u - j v‖ ≤ D * ‖ι a - ι b‖) := by
  obtain ⟨ρ,δ,hρ,hδ,hρr,hδρ,h0,h3,hsmall⟩ := small_radii r C M hr hC hM
  have hc : 0 < C := by linarith
  have hH := opBounds_mono hh hρr le_rfl
  have hL := opBounds_mono hl hρr le_rfl
  let B := C * (1+C*ρ+(C*ρ)^2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨ρ,δ,2*B,hρ,hδ,by positivity,hρr,?_⟩
  intro anchor ok fixed
  let f := fun (a : E) (u : Z) => force (K u) (tail (K u)) a (a-anchor) (d u)
  let f₀ := fun (a : E) (u : Z) =>
    force (K₀ u) (tail (K₀ u)) (ι a) (ι (a-anchor)) (ι (d u))
  have he (a : E) (u : Z) : ι (f a u) = f₀ a u :=
    force_map ι (K u) (tail (K u)) (K₀ u) (tail (K₀ u)) (hK u)
      (tail_map (K u) (K₀ u) ι (hK u)) a (a-anchor) (d u)
  have hg' (a b : E) (u v : Z) :
      ‖j (iterate K d G anchor a u) - j (iterate K d G anchor b v)‖ ≤
        C * ‖f₀ a u - f₀ b v‖ := by
    change ‖j (G (f a u)) - j (G (f b v))‖ ≤ _
    rw [← map_sub, ← map_sub, ← he, ← he, ← map_sub]
    exact hg _
  have hLow (a : E) (ha : ok a) (u v : Z) (hu : ‖j u‖ ≤ ρ) (hv : ‖j v‖ ≤ ρ) :
      ‖j (iterate K d G anchor a u) - j (iterate K d G anchor a v)‖ ≤
        ‖j u - j v‖/4 := by
    have hf := force_diff j K₀ (fun w => tail (K₀ w)) hρ.le hc.le hL
      (ι a) (ι (a-anchor)) (ι (d u)) (ι (d v)) u v hu hv
    have hdv := (hd₀ v).trans (mul_le_mul_of_nonneg_left hv hc.le)
    have hduv : ‖ι (d u) - ι (d v)‖ ≤ C * ‖j u - j v‖ := by
      rw [← map_sub, ← map_sub, ← map_sub]
      exact hd₀ _
    have hb := ha.2.trans hδρ
    calc
      _ ≤ C * ‖f₀ a u - f₀ a v‖ := hg' a a u v
      _ ≤ C * (C*‖j u - j v‖ * (ρ + 2*(C*ρ)*M + C*ρ) +
          C*ρ * (C * ‖j u - j v‖)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        refine hf.trans ?_
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add hb (mul_le_mul_of_nonneg_left ha.1 (by positivity))) hdv)
            (by positivity))
          (mul_le_mul_of_nonneg_left hduv (by positivity))
      _ = C^2 * (ρ + 2*(C*ρ)*M + 2*C*ρ) * ‖j u - j v‖ := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (j u - j v))]
  constructor
  · intro a ha
    let A := ‖a-anchor‖ + 2*(C*ρ)*‖a‖
    have hA : 0 ≤ A := by unfold A; positivity
    have hd' (v : Z) : ‖d v‖ ≤ C * ‖v‖ :=
      (d.le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    refine one_affine_response_supports_the_two_norm_iteration j (iterate K d G anchor a) (iterate_continuous K d G anchor a) ρ (C^2*(A+C))
      hρ (by positivity) ?_ (hLow a ha) ?_
    · change ‖j (G (force (K 0) (tail (K 0)) a (a-anchor) (d 0)))‖ ≤ _
      rw [map_zero, tail_zero, map_zero, force_zero]
      exact (hg _).trans ((mul_le_mul_of_nonneg_left ha.2 hc.le).trans h0)
    · intro u v hu hv
      have hf := force_diff j K (fun w => tail (K w)) hρ.le hc.le hH a (a-anchor)
        (d u) (d v) u v hu hv
      have hduv : ‖d u - d v‖ ≤ C * ‖u-v‖ := by rw [← map_sub]; exact hd' _
      have hdv := hd' v
      have hb : A + C*‖v‖ ≤ (A+C)*(1+‖v‖) := by
        linarith only [hc, mul_nonneg hA (norm_nonneg v)]
      change ‖G (f a u) - G (f a v)‖ ≤ _
      rw [← map_sub]
      calc
        _ ≤ C * ‖f a u - f a v‖ :=
          (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
        _ ≤ C * (C*‖j u - j v‖ * (A+C*‖v‖) + C*ρ * (C*‖u-v‖)) := by
          apply mul_le_mul_of_nonneg_left _ hc.le
          refine hf.trans ?_
          exact add_le_add
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdv) (by positivity))
            (mul_le_mul_of_nonneg_left hduv (by positivity))
        _ = C^3*ρ * ‖u-v‖ + C^2*(A+C*‖v‖)*‖j u - j v‖ := by ring
        _ ≤ (1/4:ℝ) * ‖u-v‖ + C^2*((A+C)*(1+‖v‖))*‖j u - j v‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
              (norm_nonneg _))
        _ = _ := by ring
  · intro a b u v ha hu hv
    have hvar : ‖j (iterate K d G anchor a v) - j (iterate K d G anchor b v)‖ ≤
        B * ‖ι a - ι b‖ := by
      refine (hg' a b v v).trans ?_
      unfold B f₀
      rw [map_sub, map_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (force_diff_input j K₀ (fun w => tail (K₀ w)) hρ.le hc.le hL
          (ι a) (ι b) (ι anchor) (ι (d v)) v hv.2) hc.le
    rw [mul_assoc]
    exact compare_fixed_points j (iterate K d G anchor a) (iterate K d G anchor b) u v hu.1 hv.1
      (hLow a ha u v hu.2 hv.2) _ hvar

end

private theorem apply_limit {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℕ → V →L[ℝ] V} {x : ℕ → V} {L : V →L[ℝ] V} {v : V}
    (hT : Tendsto T atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => T n (x n)) atTop (𝓝 (L v)) := by
  have hc : Continuous fun p : (V →L[ℝ] V) × V => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (L, v)).comp (hT.prodMk_nhds hx)

private theorem controlled {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : ℕ → E} (hx : CauchySeq x) (C : ℝ) (hc : 0 < C)
    (y : ℕ → F) (h : ∀ n m, ‖y n - y m‖ ≤ C * ‖x n - x m‖) :
    CauchySeq y := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx (ε/C) (div_pos he hc)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hd := hN n hn m hm
  rw [dist_eq_norm] at hd ⊢
  exact (h n m).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hd)

/-- The affine high exponential itself supplies the chosen representatives.
    No high bound at all on a n is needed. The non-compact constant column
    is kept out of Z, as it vanishes in the actual W-inverse. -/
theorem affine_anchor_sequence :
    ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {Y : Type yu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] Y)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (A : ℝ), 1 ≤ A → ‖G‖ ≤ A → ‖d‖ ≤ A →
    (∀ v, ‖j (G v)‖ ≤ A * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ A * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ A * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ A * ‖j u‖) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (P (r n)) = Γ (P (a N + K (u n) (a N)))) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq (fun n => Γ (P (r n))) := by
  intro E F Z X Y _ _ _ _ _ _ _ _ _ _ _ _ _ j ι K K₀ d G P Γ H hH hK hΓ A hA hG hd hg hd₀ hk hk₀ a ha
  have hA' : 0 < A := by linarith
  obtain ⟨R,hR,hb⟩ := cauchySeq_bdd ha
  let M := ‖ι (a 0)‖ + R
  have hM : 0 ≤ M := by unfold M; positivity
  have hm (n : ℕ) : ‖ι (a n)‖ ≤ M := by
    have h := hb n 0
    rw [dist_eq_norm] at h
    unfold M
    linarith only [h,norm_sub_norm_le (ι (a n)) (ι (a 0))]
  obtain ⟨r₁,c₁,hr₁,_,h₁⟩ := tail_bounds j K A hA' hk
  obtain ⟨r₂,c₂,hr₂,_,h₂⟩ := tail_bounds j K₀ A hA' hk₀
  let C := max A (max c₁ c₂)
  have hAC : A ≤ C := le_max_left _ _
  have h₁C : c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂C : c₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ,δ,D,_,hδ,hD,_,hsolve⟩ := uniform_anchor j ι K K₀ d G hK
    (min r₁ r₂) C M (lt_min hr₁ hr₂) (hA.trans hAC) hM (hG.trans hAC) (hd.trans hAC)
    (fun v => (hg v).trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)))
    (fun v => (hd₀ v).trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)))
    (opBounds_mono h₁ (min_le_left _ _) h₁C) (opBounds_mono h₂ (min_le_right _ _) h₂C)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha δ hδ
  let b := fun n => a (n+N)
  have hgood (n : ℕ) : ‖ι (b n)‖ ≤ M ∧ ‖ι (b n - a N)‖ ≤ δ := by
    refine ⟨hm _,?_⟩
    rw [map_sub, ← dist_eq_norm]
    exact (hN (n+N) (by omega) N le_rfl).le
  obtain ⟨hex,hcompare⟩ := hsolve (a N)
  choose u hu using fun n => hex (b n) (hgood n)
  let r := fun n => (NormedSpace.exp (H (u n)) (b n,1)).1
  have hformula (n : ℕ) :
      r n = b n + (K (u n) (b n) - d (u n)) +
        tail (K (u n)) (K (u n) (b n) - d (u n)) :=
    affine_response (K (u n)) (d (u n)) (b n) (H (u n)) (hH (u n))
  have hrow (n : ℕ) : Γ (P (r n)) = Γ (P (a N + K (u n) (a N))) :=
    affine_row P Γ d G hΓ (K (u n)) (tail (K (u n))) (b n) (a N) (r n) (u n) (hformula n) (hu n).1
  have hbc : CauchySeq (fun n => ι (b n)) := ha.comp_tendsto (tendsto_add_atTop_nat N)
  have hjc : CauchySeq (fun n => j (u n)) := controlled hbc D hD _
    (fun n m => hcompare (b n) (b m) (u n) (u m) (hgood n) (hu n) (hu m))
  have hkc : CauchySeq (fun n => K (u n)) := by
    refine controlled hjc A hA' _ (fun n m => ?_)
    rw [← map_sub,← map_sub]
    exact hk _
  have hlc : CauchySeq (fun n => K₀ (u n)) := by
    refine controlled hjc A hA' _ (fun n m => ?_)
    rw [← map_sub,← map_sub]
    exact hk₀ _
  have hdc : CauchySeq (fun n => ι (d (u n))) := by
    refine controlled hjc A hA' _ (fun n m => ?_)
    rw [← map_sub,← map_sub,← map_sub]
    exact hd₀ _
  refine ⟨N,u,r,fun _ => rfl,hrow,hjc,?_,?_⟩
  · have hrel (n : ℕ) :
        ι (r n) = ι (b n) + (K₀ (u n) (ι (b n)) - ι (d (u n))) +
          tail (K₀ (u n)) (K₀ (u n) (ι (b n)) - ι (d (u n))) := by
      rw [hformula, map_add, map_add, tail_map (K (u n)) (K₀ (u n)) ι (hK (u n)), map_sub, hK]
    obtain ⟨b',hb'⟩ := cauchySeq_tendsto_of_complete hbc
    obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hlc
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hdc
    have ht : Tendsto (fun n => tail (K₀ (u n))) atTop (𝓝 (tail L)) :=
      (tail_smooth.continuous.tendsto L).comp hL
    have hz := (apply_limit hL hb').sub hv
    rw [show (fun n => ι (r n)) = _ from funext hrel]
    exact ((hb'.add hz).add (apply_limit ht hz)).cauchySeq
  · obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hkc
    have h : Tendsto (fun n => a N + K (u n) (a N)) atTop (𝓝 (a N + L (a N))) :=
      tendsto_const_nhds.add (apply_limit hL tendsto_const_nhds)
    rw [show (fun n => Γ (P (r n))) = _ from funext hrow]
    exact ((Γ.continuous.tendsto _).comp ((P.continuous.tendsto _).comp h)).cauchySeq

private theorem checkedExpected :
  ∀ {E : Type u} {F : Type v} {Z : Type w} {X : Type z} {Y : Type yu}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : Z →L[ℝ] X) (ι : E →L[ℝ] F)
    (K : Z →L[ℝ] E →L[ℝ] E) (K₀ : Z →L[ℝ] F →L[ℝ] F)
    (d : Z →L[ℝ] E) (G : E →L[ℝ] Z)
    (P : E →L[ℝ] E) (Γ : E →L[ℝ] Y)
    (H : Z →L[ℝ] (E × ℝ) →L[ℝ] (E × ℝ)),
    (∀ z p, H z p = (K z p.1 - p.2 • d z, 0)) →
    (∀ z v, ι (K z v) = K₀ z (ι v)) →
    (∀ w, Γ (P (d (G w))) = Γ (P w)) →
    ∀ (A : ℝ), 1 ≤ A → ‖G‖ ≤ A → ‖d‖ ≤ A →
    (∀ v, ‖j (G v)‖ ≤ A * ‖ι v‖) →
    (∀ u, ‖ι (d u)‖ ≤ A * ‖j u‖) →
    (∀ u, ‖K u‖ ≤ A * ‖j u‖) → (∀ u, ‖K₀ u‖ ≤ A * ‖j u‖) →
    ∀ (a : ℕ → E),
    (CauchySeq fun n => ι (a n)) →
    ∃ (N : ℕ) (u : ℕ → Z) (r : ℕ → E),
      (∀ n, r n = (NormedSpace.exp (H (u n)) (a (n+N),1)).1) ∧
      (∀ n, Γ (P (r n)) = Γ (P (a N + K (u n) (a N)))) ∧
      CauchySeq (fun n => j (u n)) ∧ CauchySeq (fun n => ι (r n)) ∧
      CauchySeq (fun n => Γ (P (r n))) := affine_anchor_sequence.{u,v,w,z,yu}

end KnotHolonomy.ProofExecution20261113.OriginalAffineAnchorSequence

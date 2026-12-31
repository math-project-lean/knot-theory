import KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected

noncomputable section
open Set Filter
open scoped Classical _root_.Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBlowupBallUsesTwoStarShapedPatchesAndOneOverlap

private def domain (b : ℝ) : Set (ℂ × ℂ) :=
  {v | (1 + Complex.normSq v.1) * Complex.normSq v.2 < b ^ 2}

private theorem zero_fiber (b : ℝ) (hb : 0 < b) (z : ℂ) :
    (z, (0 : ℂ)) ∈ domain b := by
  simpa [domain] using (sq_pos_of_pos hb)

private theorem shrink (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Complex.normSq (t • z) ≤ Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'

private theorem domain_mono (b : ℝ) {v w : ℂ × ℂ} (hv : v ∈ domain b)
    (h₁ : Complex.normSq w.1 ≤ Complex.normSq v.1)
    (h₂ : Complex.normSq w.2 ≤ Complex.normSq v.2) : w ∈ domain b := by
  have hpos : ∀ z : ℂ, 0 ≤ Complex.normSq z := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    exact sq_nonneg _
  change (1 + Complex.normSq w.1) * Complex.normSq w.2 < b ^ 2
  exact lt_of_le_of_lt (mul_le_mul (add_le_add (le_refl 1) h₁) h₂
    (hpos w.2) (add_nonneg zero_le_one (hpos v.1))) hv

private theorem domain_simply_connected (b : ℝ) (hb : 0 < b) :
    IsSimplyConnected (domain b) := by
  have hstar : StarConvex ℝ (0 : ℂ × ℂ) (domain b) := by
    intro v hv s t hs ht hst
    rw [smul_zero, zero_add]
    have ht' : t ≤ 1 := by linarith
    exact domain_mono b (w := t • v) hv (shrink v.1 t ht ht') (shrink v.2 t ht ht')
  let _ : ContractibleSpace ↥(domain b) :=
    hstar.contractibleSpace ⟨(0, 0), zero_fiber b hb 0⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(domain b))

private def overlap (b : ℝ) : Set (ℂ × ℂ) :=
  domain b ∩ {v | v.1 ≠ 0}

private theorem fiber_path (b : ℝ) (v : ℂ × ℂ) (hv : v ∈ overlap b) :
    JoinedIn (overlap b) (v.1, 0) v := by
  apply JoinedIn.of_segment_subset
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have ht' : t ≤ 1 := by linarith
  have he : s • (v.1, (0 : ℂ)) + t • v = (v.1, t • v.2) := by
    apply Prod.ext
    · change s • v.1 + t • v.1 = v.1
      rw [← add_smul, hst, one_smul]
    · change s • (0 : ℂ) + t • v.2 = t • v.2
      rw [smul_zero, zero_add]
  rw [he]
  exact ⟨domain_mono b (w := (v.1, t • v.2)) hv.1 le_rfl (shrink v.2 t ht ht'), hv.2⟩

private theorem overlap_path_connected (b : ℝ) (hb : 0 < b) :
    IsPathConnected (overlap b) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  let f : ℂ → ℂ × ℂ := fun z => (z, 0)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hi : f '' ({0}ᶜ : Set ℂ) ⊆ overlap b := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨zero_fiber b hb z, hz⟩
  have hone : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := one_ne_zero
  refine ⟨f 1, hi (mem_image_of_mem f hone), ?_⟩
  intro v hv
  have hne : v.1 ∈ ({0}ᶜ : Set ℂ) := hv.2
  have hpath := (hc.joinedIn 1 hone v.1 hne).map hf.continuousOn
  exact (hpath.mono hi).trans (fiber_path b v hv)

private theorem chart_patch (b : ℝ) (hb : 0 < b)
    (e : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ)) (ht : e.target = univ)
    (hr : ∀ v, ‖realBlowdown (e.symm v)‖ ^ 2 =
      (1 + Complex.normSq v.1) * Complex.normSq v.2) :
    let A := {x : LocalBlowup | ‖realBlowdown x‖ < b} ∩ e.source
    A = e.symm '' domain b ∧ IsSimplyConnected A := by
  intro A
  have hmem : ∀ v, e.symm v ∈ A ↔ v ∈ domain b := by
    intro v
    have hv : v ∈ e.target := ht.symm ▸ mem_univ v
    change (‖realBlowdown (e.symm v)‖ < b ∧ e.symm v ∈ e.source) ↔
      (1 + Complex.normSq v.1) * Complex.normSq v.2 < b ^ 2
    rw [and_iff_left (e.map_target hv), ← sq_lt_sq₀ (norm_nonneg _) hb.le, hr]
  have heq : A = e.symm '' domain b := by
    ext x
    constructor
    · intro hx
      have he := e.left_inv hx.2
      refine ⟨e x, (hmem _).mp ?_, he⟩
      rw [he]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      exact (hmem v).mpr hv
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (e.symm.isOpenEmbedding ht).isEmbedding.isSimplyConnected_image.mpr
    (domain_simply_connected b hb)

theorem the_physical_blowup_ball_uses_two_star_shaped_patches_and_one_overlap :
  ∀ b : ℝ, 0 < b →
    let H : Set LocalBlowup := {x | ‖realBlowdown x‖ < b}
    let A := H ∩ northBlowupChart.source
    let B := H ∩ southBlowupChart.source
    IsOpen A ∧ IsOpen B ∧ H = A ∪ B ∧ IsSimplyConnected A ∧
      IsSimplyConnected B ∧ IsConnected (A ∩ B) := by
  intro b hb H A B
  have hopen : IsOpen H := isOpen_lt realBlowdown_smooth.continuous.norm continuous_const
  obtain ⟨hn, hna⟩ := chart_patch b hb northBlowupChart rfl northBlowupFrom_physical_radius_sq
  have hsb := (chart_patch b hb southBlowupChart rfl southBlowupFrom_physical_radius_sq).2
  refine ⟨hopen.inter northBlowupChart.open_source, hopen.inter southBlowupChart.open_source,
    ?_, hna, hsb, ?_⟩
  · ext x
    constructor
    · intro hx
      rcases localBlowupCharts_cover x with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (hx | hx) <;> exact hx.1
  · have hs : ∀ v : ℂ × ℂ, northBlowupFrom v ∈ southBlowupChart.source ↔ v.1 ≠ 0 := by
      intro v
      have h : v ∈ (northBlowupChart.symm.trans southBlowupChart).source ↔ v.1 ≠ 0 := by
        simp only [north_to_south_source, Set.mem_ofPred_eq]
      change (v ∈ univ ∧ northBlowupFrom v ∈ southBlowupChart.source) ↔ v.1 ≠ 0 at h
      exact (and_iff_right (mem_univ v)).symm.trans h
    change A = northBlowupFrom '' domain b at hn
    have heq : A ∩ B = northBlowupFrom '' overlap b := by
      ext x
      constructor
      · rintro ⟨ha, hB⟩
        rw [hn] at ha
        obtain ⟨v, hv, rfl⟩ := ha
        exact ⟨v, ⟨hv, (hs v).mp hB.2⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        have ha : northBlowupFrom v ∈ A := by
          rw [hn]
          exact mem_image_of_mem northBlowupFrom hv.1
        exact ⟨ha, ha.1, (hs v).mpr hv.2⟩
    rw [heq]
    exact ((overlap_path_connected b hb).image northBlowupFrom_continuous).isConnected

private theorem checkedExpected :
  ∀ b : ℝ, 0 < b →
    let H : Set LocalBlowup := {x | ‖realBlowdown x‖ < b}
    let A := H ∩ northBlowupChart.source
    let B := H ∩ southBlowupChart.source
    IsOpen A ∧ IsOpen B ∧ H = A ∪ B ∧ IsSimplyConnected A ∧
      IsSimplyConnected B ∧ IsConnected (A ∩ B) := the_physical_blowup_ball_uses_two_star_shaped_patches_and_one_overlap

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalBlowupBallUsesTwoStarShapedPatchesAndOneOverlap

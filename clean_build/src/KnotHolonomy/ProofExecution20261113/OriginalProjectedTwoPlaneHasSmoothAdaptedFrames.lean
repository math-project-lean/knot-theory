import KnotHolonomy.ProofExecution20261113.SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalProjectedTwoPlaneHasSmoothAdaptedFrames

private abbrev Base (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Fibre (n : ℕ) := EuclideanSpace ℂ (Fin n)

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B799:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d007fc7aeb21_B799_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def HermitianProjectorOn {d n : ℕ} (O : Set (Base d))
    (P : Base d → Fibre n →L[ℂ] Fibre n) : Prop :=
  ContDiffOn ℝ ∞ P O ∧
    ∀ x ∈ O, (P x).comp (P x) = P x ∧
      ∀ v w : Fibre n, inner ℂ (P x v) w = inner ℂ v (P x w)

private theorem operator_ne_zero_of_rank {n k : ℕ} (P : Fibre n →L[ℂ] Fibre n)
    (hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = k)
    (hk : k ≠ 0) : P ≠ 0 := by
  intro h
  subst P
  have hRangeZero : LinearMap.range ((0 : Fibre n →L[ℂ] Fibre n).toLinearMap) =
      (⊥ : Submodule ℂ (Fibre n)) := by
    rw [ContinuousLinearMap.toLinearMap_zero]
    exact LinearMap.range_zero
  apply hk
  calc
    k = Module.finrank ℂ (LinearMap.range ((0 : Fibre n →L[ℂ] Fibre n).toLinearMap)) := hrank.symm
    _ = Module.finrank ℂ (⊥ : Submodule ℂ (Fibre n)) :=
      congrArg (fun V : Submodule ℂ (Fibre n) => Module.finrank ℂ V) hRangeZero
    _ = 0 := finrank_bot ℂ (Fibre n)

private theorem projector_unit_seed {n : ℕ} (P : Fibre n →L[ℂ] Fibre n)
    (hP : P.comp P = P) (hnz : P ≠ 0) :
    ∃ v : Fibre n, ‖v‖ = 1 ∧ P v = v := by
  obtain ⟨w, hw⟩ : ∃ w, P w ≠ 0 := by
    by_contra! h
    apply hnz
    apply ContinuousLinearMap.ext
    intro w
    exact h w
  let v := P w
  have hv : v ≠ 0 := hw
  have hFixed : P v = v := congrArg (fun A : Fibre n →L[ℂ] Fibre n => A w) hP
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · rw [ContinuousLinearMap.map_smul_of_tower, hFixed]

private theorem complement_compositions {n : ℕ} (P L : Fibre n →L[ℂ] Fibre n)
    (hP : P.comp P = P) (hL : L.comp L = L) (hPL : P.comp L = L) (hLP : L.comp P = L) :
    (P - L).comp (P - L) = P - L ∧ P.comp (P - L) = P - L ∧ L.comp (P - L) = 0 := by
  have hPC : P.comp (P - L) = P - L := by rw [ContinuousLinearMap.comp_sub, hP, hPL]
  have hLC : L.comp (P - L) = 0 := by rw [ContinuousLinearMap.comp_sub, hLP, hL, sub_self]
  exact ⟨by rw [ContinuousLinearMap.sub_comp, hPC, hLC, sub_zero], hPC, hLC⟩

private theorem orthonormal_pair {n : ℕ} {e f : Fibre n}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℂ e f = 0) :
    Orthonormal ℂ (![e,f] : Fin 2 → Fibre n) := by
  have hfe : inner ℂ f e = 0 := inner_eq_zero_symm.mp hef
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inner_self_eq_norm_sq_to_K, he, hf, hef, hfe]

private theorem expand_in_fixed_pair {n : ℕ} (P : Fibre n →L[ℂ] Fibre n)
    (hRank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 2)
    (hHermitian : ∀ v w : Fibre n, inner ℂ (P v) w = inner ℂ v (P w))
    {e f : Fibre n} (he : P e = e) (hf : P f = f)
    (hOrtho : Orthonormal ℂ (![e,f] : Fin 2 → Fibre n)) (w : Fibre n) :
    P w = inner ℂ e w • e + inner ℂ f w • f := by
  let V := LinearMap.range P.toLinearMap
  let els : Fin 2 → V := ![⟨e, ⟨e,he⟩⟩, ⟨f, ⟨f,hf⟩⟩]
  have hVal (i : Fin 2) : (els i : Fibre n) = (![e,f] : Fin 2 → Fibre n) i := by
    fin_cases i <;> rfl
  have hOrthoV : Orthonormal ℂ els := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (els i : Fibre n) (els j : Fibre n) = _
    rw [hVal i, hVal j]
    exact (orthonormal_iff_ite.mp hOrtho) i j
  have hCount : Fintype.card (Fin 2) = Module.finrank ℂ V := by
    rw [Fintype.card_fin]
    exact hRank.symm
  have hSpan := hOrthoV.linearIndependent.span_eq_top_of_card_eq_finrank hCount
  let b := OrthonormalBasis.mk hOrthoV hSpan.ge
  have hb (i : Fin 2) : (b i : Fibre n) = (![e,f] : Fin 2 → Fibre n) i := by
    change ((OrthonormalBasis.mk hOrthoV hSpan.ge i : V) : Fibre n) = _
    rw [OrthonormalBasis.coe_mk]
    exact hVal i
  let wV : V := ⟨P w, ⟨w,rfl⟩⟩
  have hRepr := (b.sum_repr' wV).symm
  rw [Fin.sum_univ_two] at hRepr
  have hAmbient := congrArg (fun v : V => (v : Fibre n)) hRepr
  change P w = inner ℂ (b 0 : Fibre n) (P w) • (b 0 : Fibre n) +
    inner ℂ (b 1 : Fibre n) (P w) • (b 1 : Fibre n) at hAmbient
  have h0 : (b 0 : Fibre n) = e := hb 0
  have h1 : (b 1 : Fibre n) = f := hb 1
  rw [h0, h1, ← hHermitian e w, ← hHermitian f w, he, hf] at hAmbient
  exact hAmbient

/-- The actual Hermitian inner-product functional, regarded as real linear in its first slot. -/
private def innerAsReal (n : ℕ) : Fibre n →L[ℝ] (Fibre n →L[ℂ] ℂ) where
  toLinearMap :=
    { toFun := innerSL ℂ
      map_add' := fun x y => map_add (innerSL ℂ) x y
      map_smul' := by
        intro r x
        ext y
        change inner ℂ (r • x) y = r • inner ℂ x y
        simp only [← algebraMap_smul ℂ r x, RCLike.algebraMap_eq_ofReal, inner_smul_real_left] }
  cont := (innerSL ℂ).continuous

private theorem smooth_line_projection {d n : ℕ} {O : Set (Base d)} {e : Base d → Fibre n}
    (he : ContDiffOn ℝ ∞ e O) :
    ContDiffOn ℝ ∞ (fun x => InnerProductSpace.rankOne ℂ (e x) (e x)) O := by
  let B : (Fibre n →L[ℂ] ℂ) →L[ℝ] Fibre n →L[ℝ] (Fibre n →L[ℂ] Fibre n) :=
    (ContinuousLinearMap.smulRightL ℂ (Fibre n) (Fibre n)).bilinearRestrictScalars ℝ
  have hB : IsBoundedBilinearMap ℝ
      (fun p : (Fibre n →L[ℂ] ℂ) × Fibre n => p.1.smulRight p.2) := B.isBoundedBilinearMap
  have hf : ContDiffOn ℝ ∞ (innerAsReal n ∘ e) O := (innerAsReal n).contDiff.comp_contDiffOn he
  exact hB.contDiff.comp₂_contDiffOn hf he

private theorem line_projection_on_unit {n : ℕ} {e : Fibre n} (he : ‖e‖ = 1) :
    InnerProductSpace.rankOne ℂ e e e = e := by
  simp [inner_self_eq_norm_sq_to_K, he]

private theorem rank_line_projection {n : ℕ} {e : Fibre n} (he : ‖e‖ = 1) :
    Module.finrank ℂ (LinearMap.range (InnerProductSpace.rankOne ℂ e e).toLinearMap) = 1 := by
  have hne : e ≠ 0 := by rintro rfl; simp at he
  have hRange : LinearMap.range (InnerProductSpace.rankOne ℂ e e).toLinearMap =
      Submodule.span ℂ ({e} : Set (Fibre n)) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      change inner ℂ e v • e ∈ Submodule.span ℂ {e}
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
    · refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
      exact ⟨e, line_projection_on_unit he⟩
  rw [hRange, finrank_span_singleton hne]

run_cmd recordBoundary "HERMITIAN_COMPLEMENT_AND_ACTUAL_RANK_TWO_EXPANSION"

private theorem complete_given_line_section {d n : ℕ} (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (P L : Base d → Fibre n →L[ℂ] Fibre n)
    (hP : HermitianProjectorOn (Metric.ball (0 : Base d) R) P)
    (hRank : ∀ x ∈ Metric.ball (0 : Base d) R,
      Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = 2)
    (hL : HermitianProjectorOn (Metric.ball (0 : Base d) R) L)
    (hNested : ∀ x ∈ Metric.ball (0 : Base d) R,
      Module.finrank ℂ (LinearMap.range (L x).toLinearMap) = 1 ∧
      (P x).comp (L x) = L x ∧ (L x).comp (P x) = L x)
    (e : Base d → Fibre n)
    (he : ∀ x ∈ Metric.ball (0 : Base d) ((r + R) / 2), ‖e x‖ = 1 ∧ L x (e x) = e x) :
    ∃ f : Base d → Fibre n,
      ContDiffOn ℝ ∞ f (Metric.ball (0 : Base d) ((r + R) / 2)) ∧
      ∀ x ∈ Metric.ball (0 : Base d) ((r + R) / 2),
        Orthonormal ℂ (![e x, f x] : Fin 2 → Fibre n) ∧
        P x (e x) = e x ∧ P x (f x) = f x ∧
        (∀ w : Fibre n, P x w = inner ℂ (e x) w • e x + inner ℂ (f x) w • f x) ∧
        L x (e x) = e x ∧ L x (f x) = 0 := by
  let O := Metric.ball (0 : Base d) R
  let U := Metric.ball (0 : Base d) ((r + R) / 2)
  let C := fun x => P x - L x
  have hSmooth : ContDiffOn ℝ ∞ C O := hP.1.sub hL.1
  have hC (x : Base d) (hx : x ∈ O) :
      (C x).comp (C x) = C x ∧ (P x).comp (C x) = C x ∧ (L x).comp (C x) = 0 :=
    complement_compositions (P x) (L x) (hP.2 x hx).1 (hL.2 x hx).1 (hNested x hx).2.1 (hNested x hx).2.2
  have h0 : (0 : Base d) ∈ O := Metric.mem_ball_self (hr.trans hrR)
  have hC0 : C 0 ≠ 0 := by
    intro hZero
    have hEqual : P 0 = L 0 := sub_eq_zero.mp hZero
    have h := hRank 0 h0
    rw [hEqual, (hNested 0 h0).1] at h
    norm_num at h
  obtain ⟨f₀,hf₀,hFixed₀⟩ := projector_unit_seed (C 0) (hC 0 h0).1 hC0
  obtain ⟨f,hf,_,hfValue⟩ :=
    SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall.the_same_smooth_projector_has_its_unit_section_near_the_closed_ball
      d n r R hr hrR C hSmooth (fun x hx => (hC x hx).1) f₀ hf₀ hFixed₀
  refine ⟨f,hf,?_⟩
  have hUO : U ⊆ O := Metric.ball_subset_ball (by linarith)
  intro x hx
  have hxO := hUO hx
  obtain ⟨heNorm,heFixed⟩ := he x hx
  obtain ⟨hfNorm,hfFixed⟩ := hfValue x hx
  have heP : P x (e x) = e x := calc
    _ = P x (L x (e x)) := congrArg (P x) heFixed.symm
    _ = L x (e x) := congrArg (fun A : Fibre n →L[ℂ] Fibre n => A (e x)) (hNested x hxO).2.1
    _ = _ := heFixed
  have hfP : P x (f x) = f x := calc
    _ = P x (C x (f x)) := congrArg (P x) hfFixed.symm
    _ = C x (f x) := congrArg (fun A : Fibre n →L[ℂ] Fibre n => A (f x)) (hC x hxO).2.1
    _ = _ := hfFixed
  have hfL : L x (f x) = 0 := calc
    _ = L x (C x (f x)) := congrArg (L x) hfFixed.symm
    _ = _ := congrArg (fun A : Fibre n →L[ℂ] Fibre n => A (f x)) (hC x hxO).2.2
  have hOrth : inner ℂ (e x) (f x) = 0 := calc
    _ = inner ℂ (L x (e x)) (f x) := congrArg (fun v : Fibre n => inner ℂ v (f x)) heFixed.symm
    _ = inner ℂ (e x) (L x (f x)) := (hL.2 x hxO).2 _ _
    _ = 0 := by rw [hfL, inner_zero_right]
  have hPair := orthonormal_pair heNorm hfNorm hOrth
  exact ⟨hPair,heP,hfP,expand_in_fixed_pair (P x) (hRank x hxO) (hP.2 x hxO).2 heP hfP hPair,
    heFixed,hfL⟩

run_cmd recordBoundary "B793_ON_THE_SAME_COMPLEMENT_PROJECTOR"

theorem same_projected_two_plane_has_its_smooth_frame :
∀ (d n : ℕ),
  let X := EuclideanSpace ℝ (Fin d);
  let F := EuclideanSpace ℂ (Fin n);
  ∀ (r R : ℝ), 0 < r → r < R →
    let O := Metric.ball (0 : X) R;
    let U := Metric.ball (0 : X) ((r + R) / 2);
    let Hproj := fun (P : X → F →L[ℂ] F) =>
      ContDiffOn ℝ ∞ P O ∧
        ∀ x ∈ O, (P x).comp (P x) = P x ∧
          ∀ v w : F, inner ℂ (P x v) w = inner ℂ v (P x w);
    ∀ (P : X → F →L[ℂ] F), Hproj P →
      (∀ x ∈ O, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = 2) →
      ∃ e f : X → F,
        ContDiffOn ℝ ∞ e U ∧ ContDiffOn ℝ ∞ f U ∧
        ∀ x ∈ U, Orthonormal ℂ (![e x, f x] : Fin 2 → F) ∧
          P x (e x) = e x ∧ P x (f x) = f x ∧
          (∀ w : F, P x w = inner ℂ (e x) w • e x + inner ℂ (f x) w • f x) := by
  intro d n X F r R hr hrR O U Hproj P hP hRank
  let ρ := (r + R) / 2
  let r₁ := (ρ + R) / 2
  let R₁ := (r₁ + R) / 2
  let r₂ := (ρ + R₁) / 2
  let O₁ := Metric.ball (0 : X) R₁
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hr₁0 : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp [r₁, ρ]; linarith
  have hR₁R : R₁ < R := by dsimp [R₁]; linarith
  have hρR₁ : ρ < R₁ := by dsimp [R₁, r₁, ρ]; linarith
  have hr₂0 : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂R₁ : r₂ < R₁ := by dsimp [r₂]; linarith
  have hU₂₁ : Metric.ball (0 : X) ((r₂ + R₁) / 2) ⊆ O₁ := Metric.ball_subset_ball (by linarith)
  have hUU₂ : U ⊆ Metric.ball (0 : X) ((r₂ + R₁) / 2) := by
    apply Metric.ball_subset_ball
    change ρ ≤ (r₂ + R₁) / 2
    dsimp only [r₂]
    linarith
  have hO₁O : O₁ ⊆ O := Metric.ball_subset_ball hR₁R.le
  have h0 : (0 : X) ∈ O := Metric.mem_ball_self (hr.trans hrR)
  obtain ⟨e₀,he₀,hFixed₀⟩ := projector_unit_seed (P 0) (hP.2 0 h0).1
    (operator_ne_zero_of_rank (P 0) (hRank 0 h0) (by decide))
  obtain ⟨e,he,_,heValue⟩ :=
    SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall.the_same_smooth_projector_has_its_unit_section_near_the_closed_ball
      d n r₁ R hr₁0 hr₁R P hP.1 (fun x hx => (hP.2 x hx).1) e₀ he₀ hFixed₀
  let L := fun x => InnerProductSpace.rankOne ℂ (e x) (e x)
  have hL : HermitianProjectorOn O₁ L := by
    refine ⟨smooth_line_projection he,?_⟩
    intro x hx
    exact ⟨InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℂ) (heValue x hx).1,
      InnerProductSpace.isSymmetric_rankOne_self (𝕜 := ℂ) (e x)⟩
  have hNested (x : X) (hx : x ∈ O₁) :
      Module.finrank ℂ (LinearMap.range (L x).toLinearMap) = 1 ∧
        (P x).comp (L x) = L x ∧ (L x).comp (P x) = L x := by
    obtain ⟨hv,hFixed⟩ := heValue x hx
    refine ⟨rank_line_projection hv, ?_, ?_⟩
    · change (P x).comp (InnerProductSpace.rankOne ℂ (e x) (e x)) = _
      rw [InnerProductSpace.comp_rankOne, hFixed]
    · apply ContinuousLinearMap.ext
      intro w
      change inner ℂ (e x) (P x w) • e x = inner ℂ (e x) w • e x
      rw [← (hP.2 x (hO₁O hx)).2 (e x) w, hFixed]
  have hP₁ : HermitianProjectorOn O₁ P :=
    ⟨hP.1.mono hO₁O,fun x hx => hP.2 x (hO₁O hx)⟩
  obtain ⟨f,hf,hFrame⟩ := complete_given_line_section r₂ R₁ hr₂0 hr₂R₁ P L hP₁
    (fun x hx => hRank x (hO₁O hx)) hL hNested e
    (fun x hx => ⟨(heValue x (hU₂₁ hx)).1,line_projection_on_unit (heValue x (hU₂₁ hx)).1⟩)
  refine ⟨e,f,he.mono (hUU₂.trans hU₂₁),hf.mono hUU₂,?_⟩
  intro x hx
  obtain ⟨hPair,heP,hfP,hExpand,_,_⟩ := hFrame x (hUU₂ hx)
  exact ⟨hPair,heP,hfP,hExpand⟩

run_cmd recordBoundary "SAME_GENERAL_RANK_TWO_FRAME_ON_REQUIRED_BALL"

theorem same_projected_two_plane_has_its_smooth_line_adapted_frame :
∀ (d n : ℕ),
  let X := EuclideanSpace ℝ (Fin d);
  let F := EuclideanSpace ℂ (Fin n);
  ∀ (r R : ℝ), 0 < r → r < R →
    let O := Metric.ball (0 : X) R;
    let U := Metric.ball (0 : X) ((r + R) / 2);
    let Hproj := fun (P : X → F →L[ℂ] F) =>
      ContDiffOn ℝ ∞ P O ∧
        ∀ x ∈ O, (P x).comp (P x) = P x ∧
          ∀ v w : F, inner ℂ (P x v) w = inner ℂ v (P x w);
    ∀ (P : X → F →L[ℂ] F), Hproj P →
      (∀ x ∈ O, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = 2) →
      ∀ (L : X → F →L[ℂ] F), Hproj L →
        (∀ x ∈ O, Module.finrank ℂ (LinearMap.range (L x).toLinearMap) = 1 ∧
          (P x).comp (L x) = L x ∧ (L x).comp (P x) = L x) →
      ∃ e f : X → F,
        ContDiffOn ℝ ∞ e U ∧ ContDiffOn ℝ ∞ f U ∧
        ∀ x ∈ U, Orthonormal ℂ (![e x, f x] : Fin 2 → F) ∧
          P x (e x) = e x ∧ P x (f x) = f x ∧
          (∀ w : F, P x w = inner ℂ (e x) w • e x + inner ℂ (f x) w • f x)
          ∧ L x (e x) = e x ∧ L x (f x) = 0 := by
  intro d n X F r R hr hrR O U Hproj P hP hRank L hL hNested
  have h0 : (0 : X) ∈ O := Metric.mem_ball_self (hr.trans hrR)
  obtain ⟨e₀,he₀,hFixed₀⟩ := projector_unit_seed (L 0) (hL.2 0 h0).1
    (operator_ne_zero_of_rank (L 0) (hNested 0 h0).1 (by decide))
  obtain ⟨e,he,_,heValue⟩ :=
    SmoothUnitSectionsOfSameFiniteProjectorOnClosedBall.the_same_smooth_projector_has_its_unit_section_near_the_closed_ball
      d n r R hr hrR L hL.1 (fun x hx => (hL.2 x hx).1) e₀ he₀ hFixed₀
  obtain ⟨f,hf,hFrame⟩ :=
    complete_given_line_section r R hr hrR P L hP hRank hL hNested e heValue
  exact ⟨e,f,he,hf,hFrame⟩

run_cmd recordBoundary "SAME_ADAPTED_FIRST_LINE_AND_COMPLEMENT_FRAME"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalProjectedTwoPlaneHasSmoothAdaptedFrames

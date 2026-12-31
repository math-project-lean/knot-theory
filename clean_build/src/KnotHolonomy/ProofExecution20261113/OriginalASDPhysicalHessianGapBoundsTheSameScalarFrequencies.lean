import KnotHolonomy.ProofExecution20261113.OriginalASDBothAngularScalarEndsSupplyTheSameComplexModeSpace

noncomputable section
open Set Submodule
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHessianGapBoundsTheSameScalarFrequencies

universe u v w

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1135:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem self_adjoint_has_green_pairing
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E →ₗ.[ℝ] E) (hSelf : H.adjoint = H) :
    H.IsFormalAdjoint H := by
  by_cases hDense : Dense (H.domain : Set E)
  · exact Eq.mp (congrArg (fun T : E →ₗ.[ℝ] E => T.IsFormalAdjoint H) hSelf)
      (LinearPMap.adjoint_isFormalAdjoint hDense)
  · have hAdjointZero (x : H.adjoint.domain) : H.adjoint x = 0 :=
      LinearPMap.adjoint_apply_of_not_dense hDense x
    have hZero : ∀ x : H.domain, H x = 0 :=
      Eq.mp (congrArg (fun T : E →ₗ.[ℝ] E => ∀ x : T.domain, T x = 0) hSelf) hAdjointZero
    intro x y
    rw [hZero x, hZero y, inner_zero_left, inner_zero_right]

private theorem physical_graph_double_frequency
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E →ₗ.[ℝ] E) (hSelf : H.adjoint = H) (eta freq : ℝ)
    (hGap : ∀ x : H.domain,
      (∀ z : H.domain, H z = 0 → inner ℝ (x : E) (z : E) = 0) →
      eta * ‖(x : E)‖ ≤ ‖H x‖)
    (hFreq : 0 ≤ freq) {x m : E} (hx : x ≠ 0)
    (hm : (x,m) ∈ H.graph) (hmm : (m,freq^2 • x) ∈ H.graph) :
    (freq = 0 → m = 0) ∧ (0 < freq → eta ≤ freq) := by
  have hGreen := self_adjoint_has_green_pairing H hSelf
  obtain ⟨u,hu,hHu⟩ := H.mem_graph_iff.mp hm
  obtain ⟨v,hv,hHv⟩ := H.mem_graph_iff.mp hmm
  have hEnergy := hGreen u v
  change inner ℝ (H u) (v : E) = inner ℝ (u : E) (H v) at hEnergy
  rw [hHu,hv,hu,hHv,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hEnergy
  have hMnorm : ‖m‖ = freq * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hFreq (norm_nonneg _))).mp
    simpa only [mul_pow] using hEnergy
  refine ⟨?_,?_⟩
  · intro h0
    apply norm_eq_zero.mp
    rw [hMnorm,h0,zero_mul]
  · intro hf
    have hOrth (z : H.domain) (hz : H z = 0) : inner ℝ (u : E) (z : E) = 0 := by
      have hPair := hGreen v z
      change inner ℝ (H v) (z : E) = inner ℝ (v : E) (H z) at hPair
      rw [hHv,hz,inner_zero_right,real_inner_smul_left] at hPair
      rw [hu]
      exact (mul_eq_zero.mp hPair).resolve_left (pow_ne_zero 2 hf.ne')
    have hCompare := hGap u hOrth
    rw [hu,hHu,hMnorm] at hCompare
    exact le_of_mul_le_mul_right hCompare (norm_pos_iff.mpr hx)

run_cmd recordBoundary "SELF_ADJOINT_GRAPH_ENERGY_DONE"

private theorem nonzero_real_color_of_actual_mode
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ.[ℝ] E) (iota : L →ₗᵢ[ℝ] E) (read : V ≃ₗᵢ[ℝ] WithLp 2 (L × L))
    (TB : V →ₗ.[ℂ] V) (freq : ℝ) (x : V) (hxnorm : ‖x‖ = 1)
    (hGraph : ∀ a b : V, (a,b) ∈ TB.graph ↔
      (∃ m : E, (iota (read a).fst,m) ∈ H.graph ∧ (m,iota (read b).fst) ∈ H.graph) ∧
      (∃ m : E, (iota (read a).snd,m) ∈ H.graph ∧ (m,iota (read b).snd) ∈ H.graph))
    (hMode : (x, ((freq : ℂ)^2) • x) ∈ TB.graph) :
    ∃ u m : E, u ≠ 0 ∧ (u,m) ∈ H.graph ∧ (m,freq^2 • u) ∈ H.graph := by
  have hScalar : ((freq : ℂ)^2) • x = (freq^2 : ℝ) • x :=
    (congrArg (fun a : ℂ => a • x) (Complex.ofReal_pow freq 2).symm).trans
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (freq^2) x).symm
  have hRead : read (((freq : ℂ)^2) • x) = (freq^2 : ℝ) • read x :=
    (congrArg read hScalar).trans (map_smul read _ _)
  have hReadRe : (read (((freq : ℂ)^2) • x)).fst = (freq^2 : ℝ) • (read x).fst :=
    congrArg (fun a : WithLp 2 (L × L) => a.fst) hRead
  have hReadIm : (read (((freq : ℂ)^2) • x)).snd = (freq^2 : ℝ) • (read x).snd :=
    congrArg (fun a : WithLp 2 (L × L) => a.snd) hRead
  obtain ⟨⟨mRe, hRe, hRe'⟩, ⟨mIm, hIm, hIm'⟩⟩ := (hGraph _ _).mp hMode
  rw [hReadRe,map_smul] at hRe'
  rw [hReadIm,map_smul] at hIm'
  have hInclusion (a : L) (ha : a ≠ 0) : iota a ≠ 0 :=
    fun h => ha (iota.injective (h.trans (map_zero iota).symm))
  by_cases h : (read x).fst = 0
  · have hne : (read x).snd ≠ 0 := by
      intro hi
      have hPair : read x = 0 := by
        apply WithLp.ofLp_injective
        exact Prod.ext h hi
      have he : x = 0 := read.injective (hPair.trans (map_zero read).symm)
      rw [he,norm_zero] at hxnorm
      exact zero_ne_one hxnorm
    exact ⟨iota (read x).snd,mIm,hInclusion _ hne,hIm,hIm'⟩
  · exact ⟨iota (read x).fst,mRe,hInclusion _ h,hRe,hRe'⟩

run_cmd recordBoundary "NONZERO_ACTUAL_REAL_COLOR_DONE"

theorem the_same_actual_hessian_gaps_control_the_actual_scalar_angular_frequencies :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (EndR : Bool → Type v) [∀ e, NormedAddCommGroup (EndR e)]
    [∀ e, InnerProductSpace ℝ (EndR e)] [∀ e, CompleteSpace (EndR e)],
  ∀ (EndH : Bool → Type w) [∀ e, NormedAddCommGroup (EndH e)]
    [∀ e, InnerProductSpace ℝ (EndH e)] [∀ e, CompleteSpace (EndH e)],
  ∀ (H : ∀ e : Bool, EndH e →ₗ.[ℝ] EndH e)
    (iota : ∀ e : Bool, EndR e →ₗᵢ[ℝ] EndH e)
    (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
    (TB : Bool → V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
    (eta : Bool → ℝ),
    (∀ e, (H e).adjoint = H e) →
    (∀ e, 0 < eta e) →
    (∀ (e : Bool) (x : (H e).domain),
      (∀ z : (H e).domain, H e z = 0 → inner ℝ (x : EndH e) (z : EndH e) = 0) →
      eta e * ‖(x : EndH e)‖ ≤ ‖H e x‖) →
    (∀ (x : EndH true), (x,0) ∈ (H true).graph → x = 0) →
    let square := fun (e : Bool) (x y : EndR e) =>
      ∃ m : EndH e, (iota e x,m) ∈ (H e).graph ∧ (m,iota e y) ∈ (H e).graph;
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      square e (readScalar e x).fst (readScalar e y).fst ∧
      square e (readScalar e x).snd (readScalar e y).snd) →
    (∀ e j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ (TB e).graph) →
    (∀ e j, 0 ≤ freq e j) →
    (∀ e j, eta e ≤ freq e j ∨ e = false ∧ freq e j = 0) ∧
    let gamma := min (eta false) (eta true);
    0 < gamma ∧
    (∀ e j, gamma ≤ freq e j ∨ e = false ∧ freq e j = 0) := by
  intro V _ _ _ EndR _ _ _ EndH _ _ _ H iota readScalar TB eb freq eta
    hSelf hEta hGap hOutgoing square hGraph hMode hFreq
  have hOwnGap (e : Bool) (j : ℕ) : eta e ≤ freq e j ∨ e = false ∧ freq e j = 0 := by
    obtain ⟨u,m,hu,hm,hmm⟩ := nonzero_real_color_of_actual_mode
      (H e) (iota e) (readScalar e) (TB e) (freq e j) (eb j) (eb.orthonormal.norm_eq_one j)
      (hGraph e) (hMode e j)
    have hTransfer := physical_graph_double_frequency (H e) (hSelf e) (eta e) (freq e j)
      (hGap e) (hFreq e j) hu hm hmm
    by_cases hp : 0 < freq e j
    · exact Or.inl (hTransfer.2 hp)
    · have hz : freq e j = 0 := le_antisymm (le_of_not_gt hp) (hFreq e j)
      cases e
      · exact Or.inr ⟨rfl,hz⟩
      · have hm₀ := hTransfer.1 hz
        rw [hm₀] at hm
        exact (hu (hOutgoing u hm)).elim
  refine ⟨hOwnGap,lt_min (hEta false) (hEta true),?_⟩
  intro e j
  have hmin : min (eta false) (eta true) ≤ eta e := by
    cases e
    · exact min_le_left _ _
    · exact min_le_right _ _
  rcases hOwnGap e j with h | h
  · exact Or.inl (hmin.trans h)
  · exact Or.inr h

run_cmd recordBoundary "EXACT_PHYSICAL_GAPS_TRANSFERRED"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHessianGapBoundsTheSameScalarFrequencies

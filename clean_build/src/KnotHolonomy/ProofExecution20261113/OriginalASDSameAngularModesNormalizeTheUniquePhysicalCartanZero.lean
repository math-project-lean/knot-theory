import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularModesNormalizeTheUniquePhysicalCartanZero

universe u v

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1130:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem normalized_cartan_spans_zero_graph
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (read : V ≃ₗᵢ[ℝ] WithLp 2 (L × L))
    (hI : ∀ x, read ((Complex.I : ℂ) • x) =
      WithLp.toLp 2 (-(read x).snd,(read x).fst))
    (T : V →ₗ.[ℂ] V) (cartan : L) (hc : cartan ≠ 0)
    (hKernel : ∀ x : V, (x,0) ∈ T.graph ↔
      ∃ a b : ℝ, (read x).fst = a • cartan ∧ (read x).snd = b • cartan) :
    let v0 := read.symm (WithLp.toLp 2 (‖cartan‖⁻¹ • cartan, 0));
    ‖v0‖ = 1 ∧ (v0,0) ∈ T.graph ∧
      (∀ x : V, (x,0) ∈ T.graph → ∃ z : ℂ, x = z • v0) := by
  intro v0
  let c := ‖cartan‖⁻¹ • cartan
  have hCn : 0 < ‖cartan‖ := norm_pos_iff.mpr hc
  have hr : read v0 = WithLp.toLp 2 (c, (0 : L)) := read.apply_symm_apply _
  have hCn1 : ‖c‖ = 1 := by
    change ‖‖cartan‖⁻¹ • cartan‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCn), inv_mul_cancel₀ hCn.ne']
  have hv1 : ‖v0‖ = 1 := by
    rw [← read.norm_map, hr, WithLp.norm_toLp_fst, hCn1]
  have hv0 : (v0,0) ∈ T.graph := by
    refine (hKernel v0).mpr ⟨‖cartan‖⁻¹,0,?_,?_⟩
    · rw [hr]
      rfl
    · rw [hr, zero_smul]
      rfl
  have hrI : read (Complex.I • v0) = WithLp.toLp 2 ((0 : L), c) := by
    rw [hI, hr]
    simp
  have hScale (r : ℝ) : (r * ‖cartan‖) • c = r • cartan := by
    change (r * ‖cartan‖) • (‖cartan‖⁻¹ • cartan) = r • cartan
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hCn.ne', mul_one]
  refine ⟨hv1,hv0,?_⟩
  intro x hx
  obtain ⟨a,b,ha,hb⟩ := (hKernel x).mp hx
  let a₁ := a * ‖cartan‖
  let b₁ := b * ‖cartan‖
  let z : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * Complex.I
  have hz : z • v0 = a₁ • v0 + b₁ • (Complex.I • v0) := by
    change ((a₁ : ℂ) + (b₁ : ℂ) * Complex.I) • v0 = _
    calc
      _ = (a₁ : ℂ) • v0 + (b₁ : ℂ) • (Complex.I • v0) := by rw [add_smul, mul_smul]
      _ = _ := congrArg₂ (· + ·)
        (RCLike.real_smul_eq_coe_smul (K := ℂ) a₁ v0).symm
        (RCLike.real_smul_eq_coe_smul (K := ℂ) b₁ (Complex.I • v0)).symm
  refine ⟨z,read.injective ?_⟩
  rw [hz, map_add, map_smul, map_smul, hr, hrI]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change (read x).fst = a₁ • c + b₁ • (0 : L)
    rw [ha, smul_zero, add_zero, hScale a]
  · change (read x).snd = a₁ • (0 : L) + b₁ • c
    rw [hb, smul_zero, zero_add, hScale b]

private theorem basis_eigenvectors_of_diagonal
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (T : V →ₗ.[ℂ] V) (freq : ℕ → ℝ)
    (hDiag : ∀ x y : V, (x,y) ∈ T.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq j : ℂ)^2) * b.repr x j) :
    ∀ j, (b j, ((freq j : ℂ)^2) • b j) ∈ T.graph := by
  intro j
  apply (hDiag _ _).mpr
  intro k
  rw [map_smul]
  change ((freq j : ℂ)^2) * b.repr (b j) k = ((freq k : ℂ)^2) * b.repr (b j) k
  by_cases h : k = j
  · subst k
    rfl
  · have hz : b.repr (b j) k = 0 := by rw [b.repr_self]; simp [lp.single_apply,h]
    simp only [hz,mul_zero]

private theorem unique_zero_mode_and_actual_phase
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (T : V →ₗ.[ℂ] V) (freq : ℕ → ℝ)
    (hDiag : ∀ x y : V, (x,y) ∈ T.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq j : ℂ)^2) * b.repr x j)
    (v0 : V) (hv1 : ‖v0‖ = 1) (hv0 : (v0,0) ∈ T.graph)
    (hLine : ∀ x : V, (x,0) ∈ T.graph → ∃ z : ℂ, x = z • v0) :
    ∃ j0 : ℕ, freq j0 = 0 ∧ (∀ j, freq j = 0 → j = j0) ∧
      ∃ a : ℂ, ‖a‖ = 1 ∧ v0 = a • b j0 := by
  classical
  have hSupport : ∃ j : ℕ, b.repr v0 j ≠ 0 := by
    by_contra h
    have hVZero : v0 = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext j
      have hz : b.repr v0 j = 0 := by
        by_contra hne
        exact h ⟨j,hne⟩
      rw [hz,map_zero]
      rfl
    rw [hVZero,norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨j0,hj⟩ := hSupport
  have hLevel := (hDiag v0 0).mp hv0 j0
  rw [map_zero] at hLevel
  change (0 : ℂ) = ((freq j0 : ℂ)^2) * b.repr v0 j0 at hLevel
  have hZC : (freq j0 : ℂ) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hLevel.symm).resolve_right hj)
  have hZero : freq j0 = 0 := by exact_mod_cast hZC
  have hAt (j : ℕ) (hz : freq j = 0) : ∃ a : ℂ, b j = a • v0 := by
    apply hLine
    have hCast : (freq j : ℂ) = 0 := by exact_mod_cast hz
    simpa only [hCast, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul] using
      basis_eigenvectors_of_diagonal b T freq hDiag j
  have hUnit (j : ℕ) (q : ℂ) (h : b j = q • v0) : ‖q‖ = 1 := by
    have hn := b.orthonormal.norm_eq_one j
    rwa [h,norm_smul,hv1,mul_one] at hn
  have hnz (q : ℂ) (h : ‖q‖ = 1) : q ≠ 0 := by
    intro hq
    rw [hq,norm_zero] at h
    exact zero_ne_one h
  obtain ⟨a0,ha0⟩ := hAt j0 hZero
  have haNorm := hUnit j0 a0 ha0
  have haNe := hnz a0 haNorm
  refine ⟨j0,hZero,?_,a0⁻¹,?_,?_⟩
  · intro j hz
    by_contra hne
    obtain ⟨a,ha⟩ := hAt j hz
    have hInner := b.orthonormal.inner_eq_zero hne
    have hSelf : inner ℂ v0 v0 = 1 := by rw [inner_self_eq_norm_sq_to_K,hv1]; norm_num
    rw [ha,ha0,inner_smul_left,inner_smul_right,hSelf,mul_one] at hInner
    exact (mul_ne_zero (star_ne_zero.mpr (hnz a (hUnit j a ha))) haNe) hInner
  · rw [norm_inv,haNorm,inv_one]
  · rw [ha0,smul_smul,inv_mul_cancel₀ haNe,one_smul]

run_cmd recordBoundary "ONE_ACTUAL_CARTAN_LINE_DONE"

private theorem phase_ne_zero (phase : ℕ → ℂ) (hphase : ∀ j, ‖phase j‖ = 1) (j : ℕ) :
    phase j ≠ 0 := by
  intro hz
  have h := hphase j
  rw [hz,norm_zero] at h
  exact zero_ne_one h

private theorem rephase_permuted_basis
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (eb : HilbertBasis ℕ ℂ V) (perm : ℕ ≃ ℕ) (phase : ℕ → ℂ) (hPhase : ∀ j, ‖phase j‖ = 1) :
    ∃ eb' : HilbertBasis ℕ ℂ V,
      (∀ j, eb' j = phase j • eb (perm j)) ∧
      ∀ x j, eb'.repr x j = star (phase j) * eb.repr x (perm j) := by
  let w (j : ℕ) : V := phase j • eb (perm j)
  have hw : Orthonormal ℂ w := by
    refine ⟨?_,?_⟩
    · intro j
      change ‖phase j • eb (perm j)‖ = 1
      rw [norm_smul,hPhase,eb.orthonormal.norm_eq_one,mul_one]
    · intro j k hne
      change inner ℂ (phase j • eb (perm j)) (phase k • eb (perm k)) = 0
      rw [inner_smul_left,inner_smul_right,eb.orthonormal.inner_eq_zero (fun he => hne (perm.injective he)),
        mul_zero,mul_zero]
  have hSpan : Submodule.span ℂ (Set.range eb) ≤ Submodule.span ℂ (Set.range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let k := perm.symm j
    have hk : perm k = j := perm.apply_symm_apply j
    have hwIn : w k ∈ Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨k,rfl⟩
    have hm := (Submodule.span ℂ (Set.range w)).smul_mem ((phase k)⁻¹) hwIn
    change (phase k)⁻¹ • (phase k • eb (perm k)) ∈ _ at hm
    rw [smul_smul,inv_mul_cancel₀ (phase_ne_zero phase hPhase k),one_smul,hk] at hm
    exact hm
  have hFull := Submodule.topologicalClosure_mono hSpan
  rw [eb.dense_span] at hFull
  let eb' := HilbertBasis.mk hw hFull
  have hv (j : ℕ) : eb' j = phase j • eb (perm j) := congrFun (HilbertBasis.coe_mk hw hFull) j
  refine ⟨eb',hv,?_⟩
  intro x j
  rw [eb'.repr_apply_apply,hv,inner_smul_left,eb.repr_apply_apply]
  rfl

private theorem diagonal_graph_after_rephase
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (eb eb' : HilbertBasis ℕ ℂ V) (perm : ℕ ≃ ℕ) (phase : ℕ → ℂ)
    (hPhase : ∀ j, ‖phase j‖ = 1)
    (hRepr : ∀ x j, eb'.repr x j = star (phase j) * eb.repr x (perm j))
    (T : V →ₗ.[ℂ] V) (freq : ℕ → ℝ)
    (hDiag : ∀ x y : V, (x,y) ∈ T.graph ↔
      ∀ j : ℕ, eb.repr y j = ((freq j : ℂ)^2) * eb.repr x j) :
    ∀ x y : V, (x,y) ∈ T.graph ↔
      ∀ j : ℕ, eb'.repr y j = ((freq (perm j) : ℂ)^2) * eb'.repr x j := by
  intro x y
  constructor
  · intro h j
    simp only [hRepr, (hDiag x y).mp h (perm j)]
    ring
  · intro h
    apply (hDiag x y).mpr
    intro j
    let i := perm.symm j
    have hi : perm i = j := perm.apply_symm_apply j
    have hh := h i
    simp only [hRepr,hi] at hh
    apply mul_left_cancel₀ (star_ne_zero.mpr (phase_ne_zero phase hPhase i))
    calc
      _ = ((freq j : ℂ)^2) * (star (phase i) * eb.repr x j) := hh
      _ = _ := by ring

private theorem modal_graph_after_rephase
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (eb eb' : HilbertBasis ℕ ℂ V) (perm : ℕ ≃ ℕ) (phase : ℕ → ℂ)
    (hPhase : ∀ j, ‖phase j‖ = 1)
    (hRepr : ∀ x j, eb'.repr x j = star (phase j) * eb.repr x (perm j))
    (freq : ℕ → ℝ) (k : ℝ) (x y : Lp (α := ℝ) V 2 (volume : Measure ℝ)) :
    modalCompactWeakNormal eb' (fun j => freq (perm j)) k x y ↔
      modalCompactWeakNormal eb freq k x y := by
  constructor
  · intro h j ψ hψ hc
    let i := perm.symm j
    have hi : perm i = j := perm.apply_symm_apply j
    have hh := h i ψ hψ hc
    simp only [hRepr,hi,mul_assoc,integral_const_mul] at hh
    exact mul_left_cancel₀ (star_ne_zero.mpr (phase_ne_zero phase hPhase i)) hh
  · intro h i ψ hψ hc
    simp only [hRepr,mul_assoc,integral_const_mul]
    exact congrArg (fun z : ℂ => star (phase i) * z) (h (perm i) ψ hψ hc)

run_cmd recordBoundary "SAME_REPHASED_MODAL_TESTS_DONE"

theorem the_same_two_color_graph_has_its_unique_normalized_cartan_zero_mode :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (EndR : Bool → Type v) [∀ e, NormedAddCommGroup (EndR e)]
    [∀ e, InnerProductSpace ℝ (EndR e)] [∀ e, CompleteSpace (EndR e)],
  ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
    (∀ e x, readScalar e ((Complex.I : ℂ) • x) =
      WithLp.toLp 2 (-(readScalar e x).snd,(readScalar e x).fst)) →
  ∀ (eb : HilbertBasis ℕ ℂ V) (TB : Bool → V →ₗ.[ℂ] V) (freq : Bool → ℕ → ℝ)
    (gamma : ℝ), 0 < gamma →
    (∀ e j, gamma ≤ freq e j ∨ e = false ∧ freq e j = 0) →
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      ∀ j : ℕ, eb.repr y j = ((freq e j : ℂ)^2) * eb.repr x j) →
  ∀ cartan : EndR false, cartan ≠ 0 →
    (∀ x : V, (x,0) ∈ (TB false).graph ↔
      ∃ a b : ℝ, (readScalar false x).fst = a • cartan ∧
        (readScalar false x).snd = b • cartan) →
    ∃ (perm : ℕ ≃ ℕ) (phase : ℕ → ℂ) (eb' : HilbertBasis ℕ ℂ V),
      (∀ j : ℕ, ‖phase j‖ = 1) ∧ (∀ j : ℕ, j ≠ 0 → phase j = 1) ∧
      (∀ j : ℕ, eb' j = phase j • eb (perm j)) ∧
      (∀ (x : V) (j : ℕ), eb'.repr x j = star (phase j) * eb.repr x (perm j)) ∧
      let freq' := fun (e : Bool) (j : ℕ) => freq e (perm j);
      freq' false 0 = 0 ∧
      (∀ e j, gamma ≤ freq' e j ∨ e = false ∧ j = 0 ∧ freq' e j = 0) ∧
      (readScalar false (eb' 0) = WithLp.toLp 2 (‖cartan‖⁻¹ • cartan, 0)) ∧
      (∀ e x y, (x,y) ∈ (TB e).graph ↔
        ∀ j : ℕ, eb'.repr y j = ((freq' e j : ℂ)^2) * eb'.repr x j) ∧
      (∀ e j, (eb' j, ((freq' e j : ℂ)^2) • eb' j) ∈ (TB e).graph) ∧
      ∀ (delta : ℝ) (e : Bool) (x y : Lp (α := ℝ) V 2 (volume : Measure ℝ)),
        modalCompactWeakNormal eb' (freq' e) (normalShift delta e) x y ↔
        modalCompactWeakNormal eb (freq e) (normalShift delta e) x y := by
  intro V _ _ _ EndR _ _ _ readScalar hI eb TB freq gamma hGamma hSpectral hGraph cartan hCartan hKernel
  let v0 := (readScalar false).symm (WithLp.toLp 2 (‖cartan‖⁻¹ • cartan,0))
  obtain ⟨hv1,hv0,hLine⟩ := normalized_cartan_spans_zero_graph (readScalar false) (hI false)
    (TB false) cartan hCartan hKernel
  obtain ⟨j0,hj0,hUnique,a,ha,hA⟩ :=
    unique_zero_mode_and_actual_phase eb (TB false) (freq false) (hGraph false) v0 hv1 hv0 hLine
  let perm := Equiv.swap (0 : ℕ) j0
  have hPerm : perm 0 = j0 := Equiv.swap_apply_left _ _
  let phase (j : ℕ) := if j = 0 then a else 1
  have hPhase (j : ℕ) : ‖phase j‖ = 1 := by
    by_cases h : j = 0
    · simp [phase,h,ha]
    · simp [phase,h]
  have hPhaseOne (j : ℕ) (hj : j ≠ 0) : phase j = 1 := ite_eq_right hj
  obtain ⟨eb',hVec,hRepr⟩ := rephase_permuted_basis eb perm phase hPhase
  let freq' (e : Bool) (j : ℕ) := freq e (perm j)
  have h0 : freq' false 0 = 0 := by
    change freq false (perm 0) = 0
    rw [hPerm,hj0]
  have hModes (e : Bool) (j : ℕ) : gamma ≤ freq' e j ∨ e = false ∧ j = 0 ∧ freq' e j = 0 := by
    rcases hSpectral e (perm j) with hi | ⟨he,hz⟩
    · exact Or.inl hi
    · have hj : perm j = j0 := hUnique (perm j) (by simpa only [he] using hz)
      exact Or.inr ⟨he,perm.injective (hj.trans hPerm.symm),hz⟩
  have hNormalized : readScalar false (eb' 0) = WithLp.toLp 2 (‖cartan‖⁻¹ • cartan, 0) := by
    have hEq : eb' 0 = v0 := by
      rw [hVec 0,hPerm]
      simpa only [phase,ite_eq_left rfl] using hA.symm
    rw [hEq]
    exact (readScalar false).apply_symm_apply _
  have hDiag (e : Bool) := diagonal_graph_after_rephase eb eb' perm phase hPhase hRepr
    (TB e) (freq e) (hGraph e)
  exact ⟨perm,phase,eb',hPhase,hPhaseOne,hVec,hRepr,h0,hModes,hNormalized,hDiag,
    fun e => basis_eigenvectors_of_diagonal eb' (TB e) (freq' e) (hDiag e),
    fun delta e x y => modal_graph_after_rephase eb eb' perm phase hPhase hRepr
      (freq e) (normalShift delta e) x y⟩

run_cmd recordBoundary "EXACT_NORMALIZED_ZERO_MODE_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameAngularModesNormalizeTheUniquePhysicalCartanZero

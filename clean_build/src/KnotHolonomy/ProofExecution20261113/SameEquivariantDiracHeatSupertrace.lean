import KnotHolonomy.ProofExecution20261113.FiniteKernelCyclicCentralRepresentation
import KnotHolonomy.ProofExecution20261113.SameDiracSquareActualFiniteSpectralBlocks
import KnotHolonomy.ProofExecution20261113.SameHeatHilbertTraceAndKernelLimit
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameEquivariantDiracHeatSupertrace

universe u v w

open Set Filter Function Module
open scoped NNReal Topology InnerProductSpace BigOperators

private theorem graph_unique
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) {x y₁ y₂ : H}
    (h₁ : (x, y₁) ∈ D.graph) (h₂ : (x, y₂) ∈ D.graph) : y₁ = y₂ := by
  rcases (LinearPMap.mem_graph_iff D).mp h₁ with ⟨z₁, hz₁x, hz₁y⟩
  rcases (LinearPMap.mem_graph_iff D).mp h₂ with ⟨z₂, hz₂x, hz₂y⟩
  have hz : z₁ = z₂ := Subtype.ext (hz₁x.trans hz₂x.symm)
  exact hz₁y.symm.trans (by rw [hz]; exact hz₂y)

private theorem graph_symm
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (hDense : Dense (D.domain : Set H)) (hSelfAdj : D.adjoint = D)
    {x₁ y₁ x₂ y₂ : H}
    (h₁ : (x₁, y₁) ∈ D.graph) (h₂ : (x₂, y₂) ∈ D.graph) :
    inner ℂ y₁ x₂ = inner ℂ x₁ y₂ := by
  have hAdjGraph : D.graph = D.graph.adjoint := by
    calc
      D.graph = D.adjoint.graph := by rw [hSelfAdj]
      _ = D.graph.adjoint := LinearPMap.adjoint_graph_eq_graph_adjoint hDense
  have h₂' : (x₂, y₂) ∈ D.graph.adjoint := hAdjGraph ▸ h₂
  have hsub := (Submodule.mem_adjoint_iff D.graph (x₂, y₂)).mp h₂' x₁ y₁ h₁
  exact sub_eq_zero.mp hsub

private def isomIterCLM
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : ℕ → H →L[ℂ] H
  | 0 => ContinuousLinearMap.id ℂ H
  | r + 1 => U.toContinuousLinearEquiv.toContinuousLinearMap.comp (isomIterCLM U r)

private theorem isomIterCLM_apply
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (r : ℕ) (x : H) :
    isomIterCLM U r x = ((fun z : H => U z)^[r]) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change U (isomIterCLM U r x) = ((fun z : H => U z)^[r + 1]) x
    rw [ih, Function.iterate_succ_apply']

private theorem ker_square_iff_ker_dirac
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D P : H →ₗ.[ℂ] H) (hDense : Dense (D.domain : Set H)) (hSelfAdj : D.adjoint = D)
    (hSquare : ∀ x y : H, (x, y) ∈ P.graph ↔ ∃ z : H, (x, z) ∈ D.graph ∧ (z, y) ∈ D.graph)
    (x : H) :
    (x, (0 : H)) ∈ P.graph ↔ (x, (0 : H)) ∈ D.graph := by
  constructor
  · intro hx
    rcases (hSquare x 0).mp hx with ⟨z, hxz, hz0⟩
    have hzz : inner ℂ z z = 0 := by
      have hsym := graph_symm D hDense hSelfAdj hxz hz0
      simpa only [inner_zero_right] using hsym
    have hz : z = 0 := inner_self_eq_zero.mp hzz
    exact hz ▸ hxz
  · intro hx
    exact (hSquare x 0).mpr ⟨0, hx, D.graph.zero_mem⟩

private theorem gamma_preserves_square_graph
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D P : H →ₗ.[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H)
    (hΓD : ∀ x y : H, (x, y) ∈ D.graph ↔ (Γ x, -Γ y) ∈ D.graph)
    (hSquare : ∀ x y : H, (x, y) ∈ P.graph ↔ ∃ z : H, (x, z) ∈ D.graph ∧ (z, y) ∈ D.graph)
    {x y : H} (hxy : (x, y) ∈ P.graph) :
    (Γ x, Γ y) ∈ P.graph := by
  rcases (hSquare x y).mp hxy with ⟨z, hxz, hzy⟩
  have h1 : (Γ x, -Γ z) ∈ D.graph := (hΓD x z).mp hxz
  have h2 : (Γ z, -Γ y) ∈ D.graph := (hΓD z y).mp hzy
  have h2' : (-Γ z, Γ y) ∈ D.graph := by
    have hneg := D.graph.neg_mem h2
    simpa only [Prod.neg_mk, neg_neg] using hneg
  exact (hSquare (Γ x) (Γ y)).mpr ⟨-Γ z, h1, h2'⟩

private theorem map_preserves_square_graph
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D P : H →ₗ.[ℂ] H) (L : H →L[ℂ] H)
    (hLD : ∀ x y : H, (x, y) ∈ D.graph → (L x, L y) ∈ D.graph)
    (hSquare : ∀ x y : H, (x, y) ∈ P.graph ↔ ∃ z : H, (x, z) ∈ D.graph ∧ (z, y) ∈ D.graph)
    {x y : H} (hxy : (x, y) ∈ P.graph) :
    (L x, L y) ∈ P.graph := by
  rcases (hSquare x y).mp hxy with ⟨z, hxz, hzy⟩
  exact (hSquare (L x) (L y)).mpr ⟨L z, hLD x z hxz, hLD z y hzy⟩

private theorem graded_trace_eq_sub_traces
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : H ≃ₗᵢ[ℂ] H) (L : H →L[ℂ] H)
    (hΓ2 : ∀ x : H, Γ (Γ x) = x)
    (hLΓ : ∀ x : H, L (Γ x) = Γ (L x))
    (W Wplus Wminus : Submodule ℂ H)
    [FiniteDimensional ℂ W]
    (hWp : ∀ x : H, x ∈ Wplus ↔ x ∈ W ∧ Γ x = x)
    (hWm : ∀ x : H, x ∈ Wminus ↔ x ∈ W ∧ Γ x = -x)
    (hΓW : ∀ x : H, x ∈ W → Γ x ∈ W)
    (R : W →ₗ[ℂ] W)
    (Lp : Wplus →ₗ[ℂ] Wplus)
    (Lm : Wminus →ₗ[ℂ] Wminus)
    (hR : ∀ x : W, (R x : H) = Γ (L (x : H)))
    (hLp : ∀ x : Wplus, (Lp x : H) = L (x : H))
    (hLm : ∀ x : Wminus, (Lm x : H) = L (x : H)) :
    FiniteDimensional ℂ Wplus ∧ FiniteDimensional ℂ Wminus ∧
      LinearMap.trace ℂ W R = LinearMap.trace ℂ Wplus Lp - LinearMap.trace ℂ Wminus Lm := by
  let incP : Wplus →ₗ[ℂ] W :=
    { toFun := fun x => ⟨x.1, ((hWp x.1).mp x.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let incM : Wminus →ₗ[ℂ] W :=
    { toFun := fun x => ⟨x.1, ((hWm x.1).mp x.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hFinP : FiniteDimensional ℂ Wplus :=
    FiniteDimensional.of_injective incP (fun _ _ h => Subtype.ext (congrArg (fun u : W => (u : H)) h))
  have hFinM : FiniteDimensional ℂ Wminus :=
    FiniteDimensional.of_injective incM (fun _ _ h => Subtype.ext (congrArg (fun u : W => (u : H)) h))
  let : FiniteDimensional ℂ Wplus := hFinP
  let : FiniteDimensional ℂ Wminus := hFinM
  have hhalfP : ∀ w : W, ((2 : ℂ)⁻¹ • ((w : H) + Γ (w : H))) ∈ Wplus := by
    intro w
    apply (hWp _).mpr
    refine ⟨W.smul_mem _ (W.add_mem w.2 (hΓW w.1 w.2)), ?_⟩
    rw [map_smul, map_add, hΓ2 w.1, add_comm]
  have hhalfM : ∀ w : W, ((2 : ℂ)⁻¹ • ((w : H) - Γ (w : H))) ∈ Wminus := by
    intro w
    apply (hWm _).mpr
    refine ⟨W.smul_mem _ (W.sub_mem w.2 (hΓW w.1 w.2)), ?_⟩
    rw [map_smul, map_sub, hΓ2 w.1, ← neg_sub, smul_neg]
  let e : (Wplus × Wminus) ≃ₗ[ℂ] W :=
    { toFun := fun p => ⟨(p.1 : H) + (p.2 : H),
        W.add_mem ((hWp p.1.1).mp p.1.2).1 ((hWm p.2.1).mp p.2.2).1⟩
      invFun := fun w => (⟨(2 : ℂ)⁻¹ • ((w : H) + Γ (w : H)), hhalfP w⟩,
        ⟨(2 : ℂ)⁻¹ • ((w : H) - Γ (w : H)), hhalfM w⟩)
      map_add' := fun p q => Subtype.ext (by
        show ((p.1 : H) + (q.1 : H)) + ((p.2 : H) + (q.2 : H)) =
          ((p.1 : H) + (p.2 : H)) + ((q.1 : H) + (q.2 : H))
        abel)
      map_smul' := fun c p => Subtype.ext (by
        show c • (p.1 : H) + c • (p.2 : H) = c • ((p.1 : H) + (p.2 : H))
        rw [smul_add])
      left_inv := fun p => by
        have hpΓ : Γ (p.1 : H) = (p.1 : H) := ((hWp p.1.1).mp p.1.2).2
        have hmΓ : Γ (p.2 : H) = -(p.2 : H) := ((hWm p.2.1).mp p.2.2).2
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        apply Prod.ext
        · apply Subtype.ext
          change (2 : ℂ)⁻¹ • (((p.1 : H) + (p.2 : H)) + Γ ((p.1 : H) + (p.2 : H))) = (p.1 : H)
          rw [map_add, hpΓ, hmΓ]
          have hsum : ((p.1 : H) + (p.2 : H)) + ((p.1 : H) + -(p.2 : H)) = (2 : ℂ) • (p.1 : H) := by
            rw [two_smul]
            abel
          rw [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
        · apply Subtype.ext
          change (2 : ℂ)⁻¹ • (((p.1 : H) + (p.2 : H)) - Γ ((p.1 : H) + (p.2 : H))) = (p.2 : H)
          rw [map_add, hpΓ, hmΓ]
          have hsum : ((p.1 : H) + (p.2 : H)) - ((p.1 : H) + -(p.2 : H)) = (2 : ℂ) • (p.2 : H) := by
            rw [two_smul]
            abel
          rw [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      right_inv := fun w => by
        apply Subtype.ext
        change (2 : ℂ)⁻¹ • ((w : H) + Γ (w : H)) + (2 : ℂ)⁻¹ • ((w : H) - Γ (w : H)) = (w : H)
        rw [← smul_add]
        have hsum : ((w : H) + Γ (w : H)) + ((w : H) - Γ (w : H)) = (2 : ℂ) • (w : H) := by
          rw [two_smul]
          abel
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        rw [hsum, smul_smul, inv_mul_cancel₀ h2ne, one_smul] }
  have hConj : R = e.conj (LinearMap.prodMap Lp (-Lm)) := by
    apply LinearMap.ext
    intro w
    have hw : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hw]
    set p : Wplus × Wminus := e.symm w
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    apply Subtype.ext
    rw [hR]
    change Γ (L ((p.1 : H) + (p.2 : H))) = (Lp p.1 : H) + (-Lm p.2 : H)
    have hpΓ : Γ (p.1 : H) = (p.1 : H) := ((hWp p.1.1).mp p.1.2).2
    have hmΓ : Γ (p.2 : H) = -(p.2 : H) := ((hWm p.2.1).mp p.2.2).2
    rw [map_add, map_add, ← hLΓ p.1.1, ← hLΓ p.2.1, hpΓ, hmΓ, map_neg, hLp p.1]
    change L (p.1 : H) + -L (p.2 : H) = L (p.1 : H) + -(Lm p.2 : H)
    rw [hLm p.2]
  refine ⟨hFinP, hFinM, ?_⟩
  rw [hConj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_neg, sub_eq_add_neg]

theorem same_cyclic_action_on_closed_graph_and_heat :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (D P : H →ₗ.[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H)
    (core : Set (H × H)) (U : H ≃ₗᵢ[ℂ] H),
    closure core = (D.graph : Set (H × H)) →
    (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
    (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ i : I, b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
    (∀ (t : ℝ≥0) (x : H) (i : I), b.repr (HT t x) i =
      (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
    (∀ x y : H, (x,y) ∈ D.graph → (U x,U y) ∈ D.graph) ∧
    (∀ x y : H, (x,y) ∈ P.graph → (U x,U y) ∈ P.graph) ∧
    (∀ (t : ℝ≥0) (x : H), U (HT t x) = HT t (U x)) ∧
    (∀ (r : ℕ) (x y : H), (x,y) ∈ D.graph →
      (((fun z : H => U z)^[r]) x, ((fun z : H => U z)^[r]) y) ∈ D.graph) := by
  classical
  intro H _ _ _ I b ev D P HT core U hClosure hCoreU hSquare hP_diag hHT
  have hUD : ∀ x y : H, (x, y) ∈ D.graph → (U x, U y) ∈ D.graph := by
    let φ : H × H → H × H := fun p => (U p.1, U p.2)
    have hφ_cont : Continuous φ :=
      (U.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd)
    have hφ_img : φ '' core ⊆ core := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      exact hCoreU x y hxy
    intro x y hxy
    have hmem : (x, y) ∈ closure core := hClosure.symm ▸ hxy
    have himg : φ (x, y) ∈ closure (φ '' core) :=
      image_closure_subset_closure_image hφ_cont ⟨(x, y), hmem, rfl⟩
    have hcl : φ (x, y) ∈ closure core := closure_mono hφ_img himg
    change (U x, U y) ∈ (D.graph : Set (H × H))
    rw [← hClosure]
    exact hcl
  have hUP : ∀ x y : H, (x, y) ∈ P.graph → (U x, U y) ∈ P.graph := by
    intro x y hxy
    rcases (hSquare x y).mp hxy with ⟨z, hxz, hzy⟩
    exact (hSquare (U x) (U y)).mpr ⟨U z, hUD x z hxz, hUD z y hzy⟩
  have hU_iter : ∀ (r : ℕ) (x y : H), (x, y) ∈ D.graph →
      (((fun z : H => U z)^[r]) x, ((fun z : H => U z)^[r]) y) ∈ D.graph := by
    intro r
    induction r with
    | zero =>
      intro x y hxy
      exact hxy
    | succ r ih =>
      intro x y hxy
      simp only [Function.iterate_succ_apply']
      exact hUD _ _ (ih x y hxy)
  have hUHT : ∀ (t : ℝ≥0) (x : H), U (HT t x) = HT t (U x) := by
    intro t
    have hBasis : ∀ j : I, U (HT t (b j)) = HT t (U (b j)) := by
      intro j
      have hPbj : (b j, ((ev j : ℂ) ^ 2) • b j) ∈ P.graph := by
        apply (hP_diag _ _).mpr
        intro i
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rfl
        · have hzero : b.repr (b j) i = 0 := by
            rw [b.repr_self j, lp.single_apply]
            simp [hij]
          rw [hzero, mul_zero, mul_zero]
      have hPUbj : (U (b j), ((ev j : ℂ) ^ 2) • U (b j)) ∈ P.graph := by
        have h := hUP _ _ hPbj
        simpa only [map_smul] using h
      have hCoeff := (hP_diag _ _).mp hPUbj
      have hHTbj : HT t (b j) = (Real.exp (-(t : ℝ) * (ev j) ^ 2) : ℂ) • b j := by
        apply b.repr.injective
        apply lp.ext
        funext i
        rw [hHT t (b j) i, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rfl
        · have hzero : b.repr (b j) i = 0 := by
            rw [b.repr_self j, lp.single_apply]
            simp [hij]
          rw [hzero, mul_zero, mul_zero]
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [hHTbj, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hHT t (U (b j)) i]
      by_cases hsq : (ev i) ^ 2 = (ev j) ^ 2
      · rw [hsq]
      · have hci := hCoeff i
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hci
        have hne : (ev j : ℂ) ^ 2 - (ev i : ℂ) ^ 2 ≠ 0 := by
          apply sub_ne_zero.mpr
          intro heq
          apply hsq
          exact_mod_cast heq.symm
        have hprod : ((ev j : ℂ) ^ 2 - (ev i : ℂ) ^ 2) * b.repr (U (b j)) i = 0 := by
          rw [sub_mul, hci, sub_self]
        have hzero : b.repr (U (b j)) i = 0 := (mul_eq_zero.mp hprod).resolve_left hne
        rw [hzero, mul_zero, mul_zero]
    let F₁ : H →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap.comp (HT t)
    let F₂ : H →L[ℂ] H := (HT t).comp U.toContinuousLinearEquiv.toContinuousLinearMap
    intro x
    have h1 : HasSum (fun j : I => F₁ (b.repr x j • b j)) (F₁ x) := (b.hasSum_repr x).mapL F₁
    have h2 : HasSum (fun j : I => F₂ (b.repr x j • b j)) (F₂ x) := (b.hasSum_repr x).mapL F₂
    have heq : (fun j : I => F₁ (b.repr x j • b j)) = (fun j : I => F₂ (b.repr x j • b j)) := by
      funext j
      rw [map_smul, map_smul]
      exact congrArg (b.repr x j • ·) (hBasis j)
    rw [heq] at h1
    exact h1.unique h2
  exact ⟨hUD, hUP, hUHT, hU_iter⟩

theorem original_same_positive_square_chiral_blocks_paired_by_dirac :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D P : H →ₗ.[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H),
    Dense (D.domain : Set H) → D.adjoint = D →
    (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
    ∀ (s : ℝ), 0 < s →
      ∃ (Wplus Wminus : Submodule ℂ H) (J : Wplus ≃ₗᵢ[ℂ] Wminus),
        (∀ x : H, x ∈ Wplus ↔ (x,(s : ℂ) • x) ∈ P.graph ∧ Γ x = x) ∧
        (∀ x : H, x ∈ Wminus ↔ (x,(s : ℂ) • x) ∈ P.graph ∧ Γ x = -x) ∧
        (∀ x : Wplus, ((x : H),(Real.sqrt s : ℂ) • (J x : H)) ∈ D.graph) ∧
        (∀ y : Wminus, ((y : H),(Real.sqrt s : ℂ) • (J.symm y : H)) ∈ D.graph) ∧
        ∀ L : H →L[ℂ] H,
          (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
          (∀ x : H, L (Γ x) = Γ (L x)) →
          ∃ (hPlus : ∀ x : Wplus, L (x : H) ∈ Wplus) (hMinus : ∀ y : Wminus, L (y : H) ∈ Wminus),
            ∀ x : Wplus, J ⟨L (x : H),hPlus x⟩ = ⟨L (J x : H),hMinus (J x)⟩ := by
  intro H _ _ _ D P Γ hDense hSelfAdj hΓD hSquare s hs
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq : (r : ℂ) * (r : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  have hrinv_mul_s : ((r⁻¹ : ℝ) : ℂ) * (s : ℂ) = (r : ℂ) := by
    rw [← hr_sq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_mul]
  let Wplus : Submodule ℂ H :=
    { carrier := {x : H | (x, (s : ℂ) • x) ∈ P.graph ∧ Γ x = x}
      zero_mem' := ⟨by rw [smul_zero]; exact P.graph.zero_mem, map_zero Γ⟩
      add_mem' := fun hx hy =>
        ⟨by
          have hadd := P.graph.add_mem hx.1 hy.1
          simpa only [Prod.mk_add_mk, smul_add] using hadd,
         by rw [map_add, hx.2, hy.2]⟩
      smul_mem' := fun c x hx =>
        ⟨by
          have hsm := P.graph.smul_mem c hx.1
          simpa only [Prod.smul_mk, smul_comm c (s : ℂ)] using hsm,
         by rw [map_smul, hx.2]⟩ }
  let Wminus : Submodule ℂ H :=
    { carrier := {x : H | (x, (s : ℂ) • x) ∈ P.graph ∧ Γ x = -x}
      zero_mem' := ⟨by rw [smul_zero]; exact P.graph.zero_mem, by simp⟩
      add_mem' := fun hx hy =>
        ⟨by
          have hadd := P.graph.add_mem hx.1 hy.1
          simpa only [Prod.mk_add_mk, smul_add] using hadd,
         by rw [map_add, hx.2, hy.2, neg_add]⟩
      smul_mem' := fun c x hx =>
        ⟨by
          have hsm := P.graph.smul_mem c hx.1
          simpa only [Prod.smul_mk, smul_comm c (s : ℂ)] using hsm,
         by rw [map_smul, hx.2, smul_neg]⟩ }
  have hStep : ∀ (x : H), (x, (s : ℂ) • x) ∈ P.graph →
      ∃ w : H,
        (x, (r : ℂ) • w) ∈ D.graph ∧
        (w, (r : ℂ) • x) ∈ D.graph ∧
        (w, (s : ℂ) • w) ∈ P.graph := by
    intro x hx
    rcases (hSquare x ((s : ℂ) • x)).mp hx with ⟨z, hxz, hzsx⟩
    let w : H := ((r⁻¹ : ℝ) : ℂ) • z
    have h1 : (x, (r : ℂ) • w) ∈ D.graph := by
      have hrw : (r : ℂ) • w = z := by
        simp only [w, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
          Complex.ofReal_one, one_smul]
      rw [hrw]
      exact hxz
    have h2 : (w, (r : ℂ) • x) ∈ D.graph := by
      have hsc := D.graph.smul_mem ((r⁻¹ : ℝ) : ℂ) hzsx
      simpa only [Prod.smul_mk, smul_smul, hrinv_mul_s] using hsc
    have h3 : (w, (s : ℂ) • w) ∈ P.graph := by
      have hsc := D.graph.smul_mem (r : ℂ) h1
      have hsc' : ((r : ℂ) • x, (s : ℂ) • w) ∈ D.graph := by
        simpa only [Prod.smul_mk, smul_smul, hr_sq] using hsc
      exact (hSquare w ((s : ℂ) • w)).mpr ⟨(r : ℂ) • x, h2, hsc'⟩
    exact ⟨w, h1, h2, h3⟩
  let jFunVal : Wplus → H := fun x => (hStep x.1 x.2.1).choose
  have hjFunSpec : ∀ x : Wplus,
      ((x : H), (r : ℂ) • jFunVal x) ∈ D.graph ∧
      (jFunVal x, (r : ℂ) • (x : H)) ∈ D.graph ∧
      (jFunVal x, (s : ℂ) • jFunVal x) ∈ P.graph :=
    fun x => (hStep x.1 x.2.1).choose_spec
  have hjFunMem : ∀ x : Wplus, jFunVal x ∈ Wminus := by
    intro x
    refine ⟨(hjFunSpec x).2.2, ?_⟩
    have h1 : ((x : H), (r : ℂ) • jFunVal x) ∈ D.graph := (hjFunSpec x).1
    have h2 : (Γ (x : H), -Γ ((r : ℂ) • jFunVal x)) ∈ D.graph := (hΓD _ _).mp h1
    rw [x.2.2] at h2
    have heq : -Γ ((r : ℂ) • jFunVal x) = (r : ℂ) • jFunVal x := graph_unique D h2 h1
    rw [map_smul, ← smul_neg] at heq
    have hneg : -Γ (jFunVal x) = jFunVal x := smul_right_injective H hr_ne heq
    exact neg_eq_iff_eq_neg.mp hneg
  let jFun : Wplus → Wminus := fun x => ⟨jFunVal x, hjFunMem x⟩
  let jInvVal : Wminus → H := fun y => (hStep y.1 y.2.1).choose
  have hjInvSpec : ∀ y : Wminus,
      ((y : H), (r : ℂ) • jInvVal y) ∈ D.graph ∧
      (jInvVal y, (r : ℂ) • (y : H)) ∈ D.graph ∧
      (jInvVal y, (s : ℂ) • jInvVal y) ∈ P.graph :=
    fun y => (hStep y.1 y.2.1).choose_spec
  have hjInvMem : ∀ y : Wminus, jInvVal y ∈ Wplus := by
    intro y
    refine ⟨(hjInvSpec y).2.2, ?_⟩
    have h1 : ((y : H), (r : ℂ) • jInvVal y) ∈ D.graph := (hjInvSpec y).1
    have h2 : (Γ (y : H), -Γ ((r : ℂ) • jInvVal y)) ∈ D.graph := (hΓD _ _).mp h1
    rw [y.2.2] at h2
    have h2' : ((y : H), Γ ((r : ℂ) • jInvVal y)) ∈ D.graph := by
      have hneg := D.graph.neg_mem h2
      simpa only [Prod.neg_mk, neg_neg] using hneg
    have heq : Γ ((r : ℂ) • jInvVal y) = (r : ℂ) • jInvVal y := graph_unique D h2' h1
    rw [map_smul] at heq
    exact smul_right_injective H hr_ne heq
  let jInv : Wminus → Wplus := fun y => ⟨jInvVal y, hjInvMem y⟩
  have hJ_add : ∀ x₁ x₂ : Wplus, jFun (x₁ + x₂) = jFun x₁ + jFun x₂ := by
    intro x₁ x₂
    apply Subtype.ext
    have h1 : ((x₁ : H) + (x₂ : H), (r : ℂ) • jFunVal (x₁ + x₂)) ∈ D.graph :=
      (hjFunSpec (x₁ + x₂)).1
    have h2 : ((x₁ : H) + (x₂ : H), (r : ℂ) • (jFunVal x₁ + jFunVal x₂)) ∈ D.graph := by
      have hadd := D.graph.add_mem (hjFunSpec x₁).1 (hjFunSpec x₂).1
      simpa only [Prod.mk_add_mk, smul_add] using hadd
    exact smul_right_injective H hr_ne (graph_unique D h1 h2)
  have hJ_smul : ∀ (c : ℂ) (x : Wplus), jFun (c • x) = c • jFun x := by
    intro c x
    apply Subtype.ext
    have h1 : (c • (x : H), (r : ℂ) • jFunVal (c • x)) ∈ D.graph := (hjFunSpec (c • x)).1
    have h2 : (c • (x : H), (r : ℂ) • (c • jFunVal x)) ∈ D.graph := by
      have hsc := D.graph.smul_mem c (hjFunSpec x).1
      simpa only [Prod.smul_mk, smul_comm c (r : ℂ)] using hsc
    exact smul_right_injective H hr_ne (graph_unique D h1 h2)
  have hJ_left : ∀ x : Wplus, jInv (jFun x) = x := by
    intro x
    apply Subtype.ext
    have h1 : (jFunVal x, (r : ℂ) • jInvVal (jFun x)) ∈ D.graph := (hjInvSpec (jFun x)).1
    have h2 : (jFunVal x, (r : ℂ) • (x : H)) ∈ D.graph := (hjFunSpec x).2.1
    exact smul_right_injective H hr_ne (graph_unique D h1 h2)
  have hJ_right : ∀ y : Wminus, jFun (jInv y) = y := by
    intro y
    apply Subtype.ext
    have h1 : (jInvVal y, (r : ℂ) • jFunVal (jInv y)) ∈ D.graph := (hjFunSpec (jInv y)).1
    have h2 : (jInvVal y, (r : ℂ) • (y : H)) ∈ D.graph := (hjInvSpec y).2.1
    exact smul_right_injective H hr_ne (graph_unique D h1 h2)
  have hJ_norm : ∀ x : Wplus, ‖jFun x‖ = ‖x‖ := by
    intro x
    have hsym := graph_symm D hDense hSelfAdj (hjFunSpec x).1 (hjFunSpec x).2.1
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    have hinner : inner ℂ (jFunVal x) (jFunVal x) = inner ℂ (x : H) (x : H) :=
      mul_left_cancel₀ hr_ne hsym
    have hsq : ‖jFunVal x‖ ^ 2 = ‖(x : H)‖ ^ 2 := by
      have h1 : (inner ℂ (jFunVal x) (jFunVal x)).re = ‖jFunVal x‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) (jFunVal x)
      have h2 : (inner ℂ (x : H) (x : H)).re = ‖(x : H)‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
      rw [← h1, ← h2]
      exact congrArg Complex.re hinner
    have hval : ‖jFunVal x‖ = ‖(x : H)‖ := by
      have h1 := norm_nonneg (jFunVal x)
      have h2 := norm_nonneg (x : H)
      nlinarith
    exact hval
  let J : Wplus ≃ₗᵢ[ℂ] Wminus :=
    { toFun := jFun
      invFun := jInv
      map_add' := hJ_add
      map_smul' := hJ_smul
      left_inv := hJ_left
      right_inv := hJ_right
      norm_map' := hJ_norm }
  refine ⟨Wplus, Wminus, J, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro x
    exact (hjFunSpec x).1
  · intro y
    exact (hjInvSpec y).1
  · intro L hLD hLΓ
    have hLP := fun {x y : H} (hxy : (x, y) ∈ P.graph) =>
      map_preserves_square_graph D P L hLD hSquare hxy
    have hPlus : ∀ x : Wplus, L (x : H) ∈ Wplus := by
      intro x
      refine ⟨?_, ?_⟩
      · have h := hLP x.2.1
        simpa only [map_smul] using h
      · rw [← hLΓ x.1, x.2.2]
    have hMinus : ∀ y : Wminus, L (y : H) ∈ Wminus := by
      intro y
      refine ⟨?_, ?_⟩
      · have h := hLP y.2.1
        simpa only [map_smul] using h
      · rw [← hLΓ y.1, y.2.2, map_neg]
    refine ⟨hPlus, hMinus, ?_⟩
    intro x
    apply Subtype.ext
    have h1 : (L (x : H), (r : ℂ) • (J ⟨L (x : H), hPlus x⟩ : H)) ∈ D.graph :=
      (hjFunSpec ⟨L (x : H), hPlus x⟩).1
    have h2 : (L (x : H), (r : ℂ) • L (J x : H)) ∈ D.graph := by
      have h := hLD _ _ (hjFunSpec x).1
      change (L (x : H), (r : ℂ) • L (jFunVal x)) ∈ D.graph
      simpa only [map_smul] using h
    exact smul_right_injective H hr_ne (graph_unique D h1 h2)

theorem same_positive_spectral_blocks_have_zero_graded_trace :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (D P : H →ₗ.[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H) (L : H →L[ℂ] H),
    Dense (D.domain : Set H) → D.adjoint = D →
    (∀ x : H, Γ (Γ x) = x) →
    (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ i : I, b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
    (∀ R : ℝ, 0 ≤ R → Set.Finite {i : I | |ev i| ≤ R}) →
    (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
    (∀ x : H, L (Γ x) = Γ (L x)) →
    ∀ (s : ℝ), 0 ≤ s →
      ∃ (W : Submodule ℂ H) (finiteW : FiniteDimensional ℂ W),
        letI : FiniteDimensional ℂ W := finiteW
        (∀ x : H, x ∈ W ↔ (x,(s : ℂ) • x) ∈ P.graph) ∧
        W = Submodule.span ℂ (b '' {i : I | ev i ^ 2 = s}) ∧
        ∃ R : W →ₗ[ℂ] W,
          (∀ x : W, (R x : H) = Γ (L (x : H))) ∧
          LinearMap.trace ℂ W R =
            ∑' i : {i : I // ev i ^ 2 = s}, inner ℂ (b i.1) (Γ (L (b i.1))) ∧
          (0 < s → LinearMap.trace ℂ W R = 0) := by
  classical
  intro H _ _ _ I b ev D P Γ L hDense hSelfAdj hΓ2 hΓD hSquare hP_diag hBands hLD hLΓ s hs
  obtain ⟨W, hW_mem, finiteW, hW_span, _⟩ :=
    SameDiracSquareActualFiniteSpectralBlocks.original_same_square_spectral_blocks_are_exactly_finite_basis_bands
      H I b ev P hP_diag hBands s hs
  let : FiniteDimensional ℂ W := finiteW
  have hΓW : ∀ x : H, x ∈ W → Γ x ∈ W := by
    intro x hx
    apply (hW_mem (Γ x)).mpr
    have h := gamma_preserves_square_graph D P Γ hΓD hSquare ((hW_mem x).mp hx)
    simpa only [map_smul] using h
  have hLW : ∀ x : H, x ∈ W → L x ∈ W := by
    intro x hx
    apply (hW_mem (L x)).mpr
    have h := map_preserves_square_graph D P L hLD hSquare ((hW_mem x).mp hx)
    simpa only [map_smul] using h
  let R : W →ₗ[ℂ] W :=
    { toFun := fun x => ⟨Γ (L (x : H)), hΓW _ (hLW _ x.2)⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add])
      map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  let S : Set I := {i : I | ev i ^ 2 = s}
  have hS_fin : S.Finite := by
    refine (hBands (Real.sqrt s) (Real.sqrt_nonneg s)).subset ?_
    intro i hi
    have hsq : ev i ^ 2 = s := hi
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, hsq, Real.sq_sqrt hs])
  let : Fintype {i : I // ev i ^ 2 = s} := hS_fin.fintype
  let e : {i : I // ev i ^ 2 = s} → W := fun i => ⟨b i.1, by
    rw [hW_span]
    exact Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hIndep : LinearIndependent ℂ e := by
    have hB : LinearIndependent ℂ (fun i : {i : I // ev i ^ 2 = s} => b i.1) :=
      b.orthonormal.linearIndependent.comp (fun i : {i : I // ev i ^ 2 = s} => i.1) Subtype.val_injective
    exact LinearIndependent.of_comp W.subtype hB
  have hSpanTop : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro w _
    have himg : (W.subtype '' Set.range e : Set H) = b '' {i : I | ev i ^ 2 = s} := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨e ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    have hw : (w : H) ∈ (Submodule.span ℂ (Set.range e)).map W.subtype := by
      rw [Submodule.map_span, himg, ← hW_span]
      exact w.2
    rcases hw with ⟨u, hu, huw⟩
    exact (Subtype.ext huw : u = w) ▸ hu
  let B : Basis {i : I // ev i ^ 2 = s} ℂ W := Basis.mk hIndep hSpanTop
  have hB_coe : ∀ i : {i : I // ev i ^ 2 = s}, (B i : H) = b i.1 := by
    intro i
    simp [B, Basis.mk_apply, e]
  have hB_repr : ∀ (w : W) (i : {i : I // ev i ^ 2 = s}), B.repr w i = inner ℂ (b i.1) (w : H) := by
    intro w i
    have hw : w = ∑ j : {i : I // ev i ^ 2 = s}, B.repr w j • B j := (B.sum_repr w).symm
    have hsum : (w : H) = ∑ j : {i : I // ev i ^ 2 = s}, B.repr w j • b j.1 := by
      have hcoe := congrArg W.subtype hw
      rw [map_sum] at hcoe
      simpa only [Submodule.coe_subtype, SetLike.val_smul, hB_coe] using hcoe
    rw [hsum]
    symm
    have hinner := map_sum (innerSL ℂ (b i.1))
      (fun j : {i : I // ev i ^ 2 = s} => B.repr w j • b j.1) Finset.univ
    change innerSL ℂ (b i.1) (∑ j : {i : I // ev i ^ 2 = s}, B.repr w j • b j.1) = B.repr w i
    rw [hinner]
    have hterm : ∀ j : {i : I // ev i ^ 2 = s},
        innerSL ℂ (b i.1) (B.repr w j • b j.1) = if j = i then B.repr w i else 0 := by
      intro j
      rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i.1 j.1]
      by_cases hij : j = i
      · subst hij
        simp
      · have hne : i.1 ≠ j.1 := fun hval => hij (Subtype.ext hval.symm)
        simp [hij, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hTraceEq :
      LinearMap.trace ℂ W R =
        ∑' i : {i : I // ev i ^ 2 = s}, inner ℂ (b i.1) (Γ (L (b i.1))) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B R]
    change (∑ i : {i : I // ev i ^ 2 = s}, LinearMap.toMatrix B B R i i) = _
    have hdiag : ∀ i : {i : I // ev i ^ 2 = s},
        LinearMap.toMatrix B B R i i = inner ℂ (b i.1) (Γ (L (b i.1))) := by
      intro i
      rw [LinearMap.toMatrix_apply, hB_repr (R (B i)) i]
      change inner ℂ (b i.1) (Γ (L (B i : H))) = _
      rw [hB_coe i]
    simp only [hdiag]
    exact (tsum_fintype _).symm
  refine ⟨W, finiteW, hW_mem, hW_span, R, fun _ => rfl, hTraceEq, ?_⟩
  intro hs_pos
  obtain ⟨Wplus, Wminus, J, hWp_mem, hWm_mem, _, _, hInter⟩ :=
    original_same_positive_square_chiral_blocks_paired_by_dirac H D P Γ hDense hSelfAdj hΓD hSquare s hs_pos
  obtain ⟨hPlus, hMinus, hJ_comm⟩ := hInter L hLD hLΓ
  let Lp : Wplus →ₗ[ℂ] Wplus :=
    { toFun := fun x => ⟨L (x : H), hPlus x⟩
      map_add' := fun _ _ => Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
  let Lm : Wminus →ₗ[ℂ] Wminus :=
    { toFun := fun y => ⟨L (y : H), hMinus y⟩
      map_add' := fun _ _ => Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
  have hWpW : ∀ x : H, x ∈ Wplus ↔ x ∈ W ∧ Γ x = x := by
    intro x
    rw [hWp_mem x, hW_mem x]
  have hWmW : ∀ x : H, x ∈ Wminus ↔ x ∈ W ∧ Γ x = -x := by
    intro x
    rw [hWm_mem x, hW_mem x]
  obtain ⟨_, _, hSub⟩ :=
    graded_trace_eq_sub_traces Γ L hΓ2 hLΓ W Wplus Wminus hWpW hWmW hΓW R Lp Lm
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hLmConj : Lm = J.toLinearEquiv.conj Lp := by
    apply LinearMap.ext
    intro y
    have hy : J (J.symm y) = y := J.apply_symm_apply y
    rw [← hy]
    set x : Wplus := J.symm y
    rw [LinearEquiv.conj_apply_apply]
    change Lm (J x) = J (Lp (J.symm (J x)))
    rw [J.symm_apply_apply]
    exact (hJ_comm x).symm
  rw [hSub, hLmConj, LinearMap.trace_conj', sub_self]

theorem original_same_cyclic_heat_supertrace_and_kernel_character :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : Type v) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
    (D P : H →ₗ.[ℂ] H) (Γ : H ≃ₗᵢ[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H),
    Dense (D.domain : Set H) → D.adjoint = D →
    (∀ x : H, Γ (Γ x) = x) →
    (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ i : I, b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
    (∀ (t : ℝ≥0) (x : H) (i : I), b.repr (HT t x) i =
      (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
    ∀ C : ℝ, 0 ≤ C →
      (∀ R : ℝ, 0 ≤ R →
        Set.Finite {i : I | |ev i| ≤ R} ∧
        (Set.ncard {i : I | |ev i| ≤ R} : ℝ) ≤ C * (1 + R) ^ 4) →
      ∃ (Vplus Vminus : Submodule ℂ H)
        (finitePlus : FiniteDimensional ℂ Vplus) (finiteMinus : FiniteDimensional ℂ Vminus)
        (Q : H →L[ℂ] H),
        letI : FiniteDimensional ℂ Vplus := finitePlus
        letI : FiniteDimensional ℂ Vminus := finiteMinus
        (∀ x : H, x ∈ Vplus ↔ (x,0) ∈ D.graph ∧ Γ x = x) ∧
        (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
        (∀ (x : H) (i : I), b.repr (Q x) i = if ev i = 0 then b.repr x i else 0) ∧
        (∀ x : H, (Q x,0) ∈ D.graph) ∧
        (∀ x : H, (x,0) ∈ D.graph → Q x = x) ∧
        (∀ L : H →L[ℂ] H,
          (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
          (∀ x : H, L (Γ x) = Γ (L x)) →
          ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
            (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
            (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
            ∀ (J : Type w) (f : HilbertBasis J ℂ H),
              (∀ t : ℝ≥0, 0 < t →
                Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
                (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                  LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
              Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Q (f k))))‖) ∧
              (∑' k : J, inner ℂ (f k) (Γ (L (Q (f k))))) =
                LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
        (∀ (ν : ℕ), 0 < ν → ∀ (U : H ≃ₗᵢ[ℂ] H) (core : Set (H × H)),
          closure core = (D.graph : Set (H × H)) →
          (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
          (∀ x : H, U (Γ x) = Γ (U x)) →
          (∀ x : H, ((fun z : H => U z)^[ν]) x = -x) →
          (∀ x : Vplus, (x : H) = 0) →
          ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus,
            (∀ (r : ℕ) (x : Vminus),
              (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) =
                ((fun z : H => U z)^[r]) (x : H)) ∧
            (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : Vminus),
              inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
            (∀ x : Vminus, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
            LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
              -(Module.finrank ℂ Vminus : ℂ) ∧
            ∀ (J : Type w) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
              Summable (fun k : J => ‖inner ℂ (f k)
                (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
              (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) := by
  classical
  intro H _ _ _ I b ev D P Γ HT hDense hSelfAdj hΓ2 hΓD hSquare hP_diag hHT C hC hCountR
  have hBands : ∀ R : ℝ, 0 ≤ R → Set.Finite {i : I | |ev i| ≤ R} :=
    fun R hR => (hCountR R hR).1
  have hCountN : ∀ N : ℕ, Set.Finite {i : I | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : I | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4 := by
    intro N
    obtain ⟨hfin, hle⟩ := hCountR (N : ℝ) (Nat.cast_nonneg N)
    exact ⟨hfin, by simpa only [add_comm] using hle⟩
  obtain ⟨Q, hQ_coeff, hQ_P, hQ_fixP, hAGY02_W⟩ :=
    SameHeatHilbertTraceAndKernelLimit.original_same_heat_trace_and_kernel_limit.{u, v, w}
      H I b ev P HT hP_diag hHT C hC hCountN
  have hHeatExpSum : ∀ t : ℝ≥0, 0 < t → Summable (fun i : I => Real.exp (-(t : ℝ) * (ev i) ^ 2)) := by
    intro t ht
    obtain ⟨_, _, _, _, hAGY02_V⟩ :=
      SameHeatHilbertTraceAndKernelLimit.original_same_heat_trace_and_kernel_limit.{u, v, v}
        H I b ev P HT hP_diag hHT C hC hCountN
    have hIdSum := ((hAGY02_V (ContinuousLinearMap.id ℂ H) I b).1 t ht).1
    have hterm : ∀ i : I,
        ‖inner ℂ (b i) (ContinuousLinearMap.id ℂ H (HT t (b i)))‖ =
          Real.exp (-(t : ℝ) * (ev i) ^ 2) := by
      intro i
      change ‖inner ℂ (b i) (HT t (b i))‖ = _
      rw [← b.repr_apply_apply, hHT t (b i) i, b.repr_apply_apply,
        orthonormal_iff_ite.mp b.orthonormal i i]
      simp only [↓reduceIte, mul_one, Complex.norm_of_nonneg (Real.exp_nonneg (-(t : ℝ) * (ev i) ^ 2))]
    simpa only [hterm] using hIdSum
  have hKerIff : ∀ x : H, (x, (0 : H)) ∈ P.graph ↔ (x, (0 : H)) ∈ D.graph :=
    ker_square_iff_ker_dirac D P hDense hSelfAdj hSquare
  have hQ_D : ∀ x : H, (Q x, (0 : H)) ∈ D.graph :=
    fun x => (hKerIff (Q x)).mp (hQ_P x)
  have hQ_fixD : ∀ x : H, (x, (0 : H)) ∈ D.graph → Q x = x :=
    fun x hx => hQ_fixP x ((hKerIff x).mpr hx)
  let Vplus : Submodule ℂ H :=
    { carrier := {x : H | (x, (0 : H)) ∈ D.graph ∧ Γ x = x}
      zero_mem' := ⟨D.graph.zero_mem, map_zero Γ⟩
      add_mem' := fun hx hy =>
        ⟨by simpa only [Prod.mk_add_mk, add_zero] using D.graph.add_mem hx.1 hy.1,
         by rw [map_add, hx.2, hy.2]⟩
      smul_mem' := fun c x hx =>
        ⟨by simpa only [Prod.smul_mk, smul_zero] using D.graph.smul_mem c hx.1,
         by rw [map_smul, hx.2]⟩ }
  let Vminus : Submodule ℂ H :=
    { carrier := {x : H | (x, (0 : H)) ∈ D.graph ∧ Γ x = -x}
      zero_mem' := ⟨D.graph.zero_mem, by simp⟩
      add_mem' := fun hx hy =>
        ⟨by simpa only [Prod.mk_add_mk, add_zero] using D.graph.add_mem hx.1 hy.1,
         by rw [map_add, hx.2, hy.2, neg_add]⟩
      smul_mem' := fun c x hx =>
        ⟨by simpa only [Prod.smul_mk, smul_zero] using D.graph.smul_mem c hx.1,
         by rw [map_smul, hx.2, smul_neg]⟩ }
  obtain ⟨W0, hW0_mem, finiteW0, _, _⟩ :=
    SameDiracSquareActualFiniteSpectralBlocks.original_same_square_spectral_blocks_are_exactly_finite_basis_bands
      H I b ev P hP_diag hBands 0 le_rfl
  let : FiniteDimensional ℂ W0 := finiteW0
  have hW0_D : ∀ x : H, x ∈ W0 ↔ (x, (0 : H)) ∈ D.graph := by
    intro x
    rw [hW0_mem x, Complex.ofReal_zero, zero_smul, hKerIff x]
  have finitePlus : FiniteDimensional ℂ Vplus := by
    let inc : Vplus →ₗ[ℂ] W0 :=
      { toFun := fun x => ⟨x.1, (hW0_D x.1).mpr x.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective inc (fun _ _ h => Subtype.ext (congrArg (fun u : W0 => (u : H)) h))
  have finiteMinus : FiniteDimensional ℂ Vminus := by
    let inc : Vminus →ₗ[ℂ] W0 :=
      { toFun := fun x => ⟨x.1, (hW0_D x.1).mpr x.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective inc (fun _ _ h => Subtype.ext (congrArg (fun u : W0 => (u : H)) h))
  let : FiniteDimensional ℂ Vplus := finitePlus
  let : FiniteDimensional ℂ Vminus := finiteMinus
  have hMcKean :
      ∀ L : H →L[ℂ] H,
        (∀ x y : H, (x, y) ∈ D.graph → (L x, L y) ∈ D.graph) →
        (∀ x : H, L (Γ x) = Γ (L x)) →
        ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
          (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
          (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
          ∀ (J : Type w) (f : HilbertBasis J ℂ H),
            (∀ t : ℝ≥0, 0 < t →
              Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
              (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
            Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Q (f k))))‖) ∧
            (∑' k : J, inner ℂ (f k) (Γ (L (Q (f k))))) =
              LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm := by
    intro L hLD hLΓ
    have hLpMem : ∀ x : Vplus, L (x : H) ∈ Vplus := by
      intro x
      refine ⟨by simpa only [map_zero] using hLD x.1 0 x.2.1, ?_⟩
      rw [← hLΓ x.1, x.2.2]
    have hLmMem : ∀ x : Vminus, L (x : H) ∈ Vminus := by
      intro x
      refine ⟨by simpa only [map_zero] using hLD x.1 0 x.2.1, ?_⟩
      rw [← hLΓ x.1, x.2.2, map_neg]
    let Lp : Vplus →ₗ[ℂ] Vplus :=
      { toFun := fun x => ⟨L (x : H), hLpMem x⟩
        map_add' := fun _ _ => Subtype.ext (map_add L _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
    let Lm : Vminus →ₗ[ℂ] Vminus :=
      { toFun := fun x => ⟨L (x : H), hLmMem x⟩
        map_add' := fun _ _ => Subtype.ext (map_add L _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
    obtain ⟨W0', finiteW0', hW0'_mem, _, R0, hR0_val, hR0_tr, _⟩ :=
      same_positive_spectral_blocks_have_zero_graded_trace H I b ev D P Γ L
        hDense hSelfAdj hΓ2 hΓD hSquare hP_diag hBands hLD hLΓ 0 le_rfl
    let : FiniteDimensional ℂ W0' := finiteW0'
    have hW0'_D : ∀ x : H, x ∈ W0' ↔ (x, (0 : H)) ∈ D.graph := by
      intro x
      rw [hW0'_mem x, Complex.ofReal_zero, zero_smul, hKerIff x]
    have hΓW0' : ∀ x : H, x ∈ W0' → Γ x ∈ W0' := by
      intro x hx
      apply (hW0'_D (Γ x)).mpr
      have h := (hΓD x 0).mp ((hW0'_D x).mp hx)
      simpa only [map_zero, neg_zero] using h
    have hZeroBand :
        (∑' i : {i : I // ev i ^ 2 = 0}, inner ℂ (b i.1) (Γ (L (b i.1)))) =
          LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm := by
      rw [← hR0_tr]
      exact (graded_trace_eq_sub_traces Γ L hΓ2 hLΓ W0' Vplus Vminus
        (fun x => by rw [hW0'_D x]; exact Iff.rfl)
        (fun x => by rw [hW0'_D x]; exact Iff.rfl)
        hΓW0' R0 Lp Lm hR0_val (fun _ => rfl) (fun _ => rfl)).2.2
    refine ⟨Lp, Lm, fun _ => rfl, fun _ => rfl, ?_⟩
    intro J f
    let A : H →L[ℂ] H := Γ.toContinuousLinearEquiv.toContinuousLinearMap.comp L
    have hA_apply : ∀ x : H, A x = Γ (L x) := fun _ => rfl
    obtain ⟨hAT, hAQ_sum, hAQ_tr, _⟩ := hAGY02_W A J f
    simp only [hA_apply] at hAT hAQ_sum hAQ_tr
    have hZeroIte :
        (∑' i : I, if ev i = 0 then inner ℂ (b i) (Γ (L (b i))) else 0) =
          ∑' i : {i : I // ev i ^ 2 = 0}, inner ℂ (b i.1) (Γ (L (b i.1))) := by
      let S0 : Set I := {i : I | ev i ^ 2 = 0}
      have hS0_fin : S0.Finite := by
        refine (hBands 0 le_rfl).subset ?_
        intro i hi
        have h0 : ev i = 0 := sq_eq_zero_iff.mp hi
        simp [h0]
      let : Fintype {i : I // ev i ^ 2 = 0} := hS0_fin.fintype
      rw [tsum_eq_sum (s := hS0_fin.toFinset) (fun i hi => by
        have hne : ev i ≠ 0 := by
          intro h0
          apply hi
          rw [Set.Finite.mem_toFinset]
          show ev i ^ 2 = 0
          simp [h0]
        simp [hne])]
      rw [tsum_fintype]
      have hsum_eq :
          (∑ i ∈ hS0_fin.toFinset, if ev i = 0 then inner ℂ (b i) (Γ (L (b i))) else 0) =
            ∑ i ∈ hS0_fin.toFinset, inner ℂ (b i) (Γ (L (b i))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have h0 : ev i = 0 := sq_eq_zero_iff.mp (hS0_fin.mem_toFinset.mp hi)
        simp [h0]
      rw [hsum_eq]
      symm
      refine Finset.sum_bij (fun (i : {i : I // ev i ^ 2 = 0}) _ => i.1) ?_ ?_ ?_ ?_
      · intro i _
        exact hS0_fin.mem_toFinset.mpr i.2
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, hS0_fin.mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    refine ⟨?_, hAQ_sum, ?_⟩
    · intro t ht
      obtain ⟨hsumT, htrT⟩ := hAT t ht
      refine ⟨hsumT, ?_⟩
      rw [htrT]
      let F : I → ℂ := fun i =>
        (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * inner ℂ (b i) (Γ (L (b i)))
      have hF_sum : Summable F := by
        refine Summable.of_norm (((hHeatExpSum t ht).mul_left ‖A‖).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun i => ?_)
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have hIn : ‖inner ℂ (b i) (Γ (L (b i)))‖ ≤ ‖A‖ := by
          calc
            ‖inner ℂ (b i) (A (b i))‖ ≤ ‖b i‖ * ‖A (b i)‖ := norm_inner_le_norm (b i) (A (b i))
            _ = ‖A (b i)‖ := by rw [hbi, one_mul]
            _ ≤ ‖A‖ * ‖b i‖ := A.le_opNorm (b i)
            _ = ‖A‖ := by rw [hbi, mul_one]
        calc
          ‖F i‖ = Real.exp (-(t : ℝ) * (ev i) ^ 2) * ‖inner ℂ (b i) (Γ (L (b i)))‖ := by
            simp only [F, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg (-(t : ℝ) * (ev i) ^ 2))]
          _ ≤ Real.exp (-(t : ℝ) * (ev i) ^ 2) * ‖A‖ :=
            mul_le_mul_of_nonneg_left hIn (Real.exp_nonneg _)
          _ = ‖A‖ * Real.exp (-(t : ℝ) * (ev i) ^ 2) := mul_comm _ _
      have hFiber : HasSum (fun s : ℝ => ∑' i : ((fun i : I => (ev i) ^ 2) ⁻¹' {s}), F i.1) (∑' i : I, F i) :=
        hF_sum.hasSum.tsum_fiberwise (fun i : I => (ev i) ^ 2)
      have hFiberZero : ∀ s : ℝ, s ≠ 0 →
          (∑' i : ((fun i : I => (ev i) ^ 2) ⁻¹' {s}), F i.1) = 0 := by
        intro s hs_ne
        rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
        · have : IsEmpty ((fun i : I => (ev i) ^ 2) ⁻¹' {s}) :=
            ⟨fun i => by
              have hi : (ev i.1) ^ 2 = s := i.2
              linarith [sq_nonneg (ev i.1)]⟩
          exact tsum_empty
        · obtain ⟨Ws, finiteWs, _, _, Rs, _, hRs_tr, hRs_zero⟩ :=
            same_positive_spectral_blocks_have_zero_graded_trace H I b ev D P Γ L
              hDense hSelfAdj hΓ2 hΓD hSquare hP_diag hBands hLD hLΓ s hs_pos.le
          have hBandZero : (∑' i : {i : I // ev i ^ 2 = s}, inner ℂ (b i.1) (Γ (L (b i.1)))) = 0 := by
            rw [← hRs_tr]
            exact hRs_zero hs_pos
          have hPull :
              (∑' i : ((fun i : I => (ev i) ^ 2) ⁻¹' {s}), F i.1) =
                (Real.exp (-(t : ℝ) * s) : ℂ) *
                  ∑' i : {i : I // ev i ^ 2 = s}, inner ℂ (b i.1) (Γ (L (b i.1))) := by
            have hcongr :
                (fun i : {i : I // ev i ^ 2 = s} => F i.1) =
                  fun i : {i : I // ev i ^ 2 = s} =>
                    (Real.exp (-(t : ℝ) * s) : ℂ) * inner ℂ (b i.1) (Γ (L (b i.1))) := by
              funext i
              have hi : (ev i.1) ^ 2 = s := i.2
              simp only [F, hi]
            change (∑' i : {i : I // ev i ^ 2 = s}, F i.1) = _
            rw [hcongr, tsum_mul_left]
          rw [hPull, hBandZero, mul_zero]
      have hSumAll :
          (∑' i : I, F i) = ∑' i : ((fun i : I => (ev i) ^ 2) ⁻¹' {(0 : ℝ)}), F i.1 := by
        rw [← hFiber.tsum_eq]
        exact tsum_eq_single (0 : ℝ) hFiberZero
      change (∑' i : I, F i) = _
      rw [hSumAll]
      have h0eq :
          (∑' i : ((fun i : I => (ev i) ^ 2) ⁻¹' {(0 : ℝ)}), F i.1) =
            ∑' i : {i : I // ev i ^ 2 = 0}, inner ℂ (b i.1) (Γ (L (b i.1))) := by
        change (∑' i : {i : I // ev i ^ 2 = 0}, F i.1) = _
        congr 1
        funext i
        have hi : (ev i.1) ^ 2 = 0 := i.2
        simp only [F, hi, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      rw [h0eq, hZeroBand]
    · rw [hAQ_tr, hZeroIte]
      exact hZeroBand
  refine ⟨Vplus, Vminus, finitePlus, finiteMinus, Q,
    fun _ => Iff.rfl, fun _ => Iff.rfl, hQ_coeff, hQ_D, hQ_fixD, hMcKean, ?_⟩
  intro ν hν U core hClosure hCoreU hUΓ hUν hVplus0
  obtain ⟨hUD, _, _, hU_iter⟩ :=
    same_cyclic_action_on_closed_graph_and_heat H I b ev D P HT core U
      hClosure hCoreU hSquare hP_diag hHT
  have hU_iter_Γ : ∀ (r : ℕ) (x : H),
      ((fun z : H => U z)^[r]) (Γ x) = Γ (((fun z : H => U z)^[r]) x) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro x
      simp only [Function.iterate_succ_apply']
      rw [ih x, hUΓ]
  have hU2ν : ∀ x : H, ((fun z : H => U z)^[2 * ν]) x = x := by
    intro x
    have h2 : 2 * ν = ν + ν := two_mul ν
    rw [h2, Function.iterate_add_apply, hUν x, hUν (-x), neg_neg]
  have hUsymm_eq : ∀ x : H, U.symm x = ((fun z : H => U z)^[2 * ν - 1]) x := by
    intro x
    apply U.injective
    rw [U.apply_symm_apply]
    have hsucc : 2 * ν - 1 + 1 = 2 * ν := Nat.sub_add_cancel (by omega)
    have hiter : U (((fun z : H => U z)^[2 * ν - 1]) x) = ((fun z : H => U z)^[2 * ν]) x := by
      calc
        U (((fun z : H => U z)^[2 * ν - 1]) x) = ((fun z : H => U z)^[(2 * ν - 1) + 1]) x :=
          (Function.iterate_succ_apply' (fun z : H => U z) (2 * ν - 1) x).symm
        _ = ((fun z : H => U z)^[2 * ν]) x := by rw [hsucc]
    rw [hiter, hU2ν x]
  have hU_iter_zero : ∀ r : ℕ, ((fun z : H => U z)^[r]) (0 : H) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [Function.iterate_succ_apply', ih, map_zero]
  have hU_iter_neg : ∀ (r : ℕ) (x : H), ((fun z : H => U z)^[r]) (-x) = -(((fun z : H => U z)^[r]) x) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro x
      simp only [Function.iterate_succ_apply', ih, map_neg]
  have hU_Vm : ∀ x : Vminus, U (x : H) ∈ Vminus := by
    intro x
    refine ⟨by simpa only [map_zero] using hUD x.1 0 x.2.1, ?_⟩
    rw [← hUΓ x.1, x.2.2, map_neg]
  have hUsymm_Vm : ∀ x : Vminus, U.symm (x : H) ∈ Vminus := by
    intro x
    rw [hUsymm_eq x.1]
    refine ⟨by simpa only [hU_iter_zero] using hU_iter (2 * ν - 1) x.1 0 x.2.1, ?_⟩
    rw [← hU_iter_Γ (2 * ν - 1) x.1, x.2.2, hU_iter_neg]
  let tU : Vminus ≃ₗᵢ[ℂ] Vminus :=
    { toFun := fun x => ⟨U (x : H), hU_Vm x⟩
      invFun := fun x => ⟨U.symm (x : H), hUsymm_Vm x⟩
      map_add' := fun _ _ => Subtype.ext (map_add U _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul U _ _)
      left_inv := fun x => Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (U.apply_symm_apply x.1)
      norm_map' := fun x => U.norm_map x.1 }
  have htU_iter : ∀ (r : ℕ) (x : Vminus),
      (Nat.iterate (fun y : Vminus => tU y) r x).1 = ((fun z : H => U z)^[r]) x.1 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro x
      simp only [Function.iterate_succ_apply']
      exact congrArg U (ih x)
  have htU_ν : ∀ x : Vminus, Nat.iterate (fun y : Vminus => tU y) ν x = -x := by
    intro x
    apply Subtype.ext
    rw [htU_iter ν x, hUν x.1]
    rfl
  have htU_2ν : ∀ x : Vminus, Nat.iterate (fun y : Vminus => tU y) (2 * ν) x = x := by
    intro x
    apply Subtype.ext
    rw [htU_iter (2 * ν) x, hU2ν x.1]
  obtain ⟨ρ, hρ_act, hρ_unit, hρ_cent, hρ_tr⟩ :=
    FiniteKernelCyclicCentralRepresentation.original_finite_kernel_generator_descends_with_central_trace
      Vminus ν hν tU htU_ν htU_2ν
  have hρ_coe : ∀ (r : ℕ) (x : Vminus),
      (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) = ((fun z : H => U z)^[r]) (x : H) := by
    intro r x
    rw [hρ_act r x, htU_iter r x]
  refine ⟨ρ, hρ_coe, hρ_unit, hρ_cent, hρ_tr, ?_⟩
  intro J f r t ht
  have hLD_r : ∀ x y : H, (x, y) ∈ D.graph → (isomIterCLM U r x, isomIterCLM U r y) ∈ D.graph := by
    intro x y hxy
    rw [isomIterCLM_apply U r x, isomIterCLM_apply U r y]
    exact hU_iter r x y hxy
  have hLΓ_r : ∀ x : H, isomIterCLM U r (Γ x) = Γ (isomIterCLM U r x) := by
    intro x
    rw [isomIterCLM_apply U r (Γ x), isomIterCLM_apply U r x]
    exact hU_iter_Γ r x
  obtain ⟨Lp, Lm, _, hLm_val, hMc_r⟩ := hMcKean (isomIterCLM U r) hLD_r hLΓ_r
  obtain ⟨hSum_r, hTr_r⟩ := (hMc_r J f).1 t ht
  have hLp_zero : Lp = 0 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hVplus0 (Lp x))
  have hLm_eq : Lm = ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hLm_val x, isomIterCLM_apply U r x.1, hρ_coe r x]
  have hSum_r' : Summable (fun k : J => ‖inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) := by
    simpa only [isomIterCLM_apply] using hSum_r
  have hTr_r' :
      (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν)))) := by
    have h := hTr_r
    simp only [isomIterCLM_apply, hLp_zero, map_zero, zero_sub, hLm_eq] at h
    exact h
  exact ⟨hSum_r', hTr_r'⟩

end KnotHolonomy.ProofExecution20261113.SameEquivariantDiracHeatSupertrace

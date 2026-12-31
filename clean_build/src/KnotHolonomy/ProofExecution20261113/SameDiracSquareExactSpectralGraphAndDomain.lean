import KnotHolonomy.ProofExecution20261113.SameDiracGraphExactHilbertSpectralDomain

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.SameDiracSquareExactSpectralGraphAndDomain

universe u v

open Set
open Filter
open LinearMap
open Module
open Complex
open Submodule
open scoped BigOperators
open scoped Topology
open scoped ENNReal
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem square_summable_iff_lp {I : Type v} (a : I → ℂ) :
    Memℓp a 2 ↔ Summable (fun j : I => ‖a j‖ ^ 2) := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hPos : 0 < (2 : ℝ≥0∞).toReal := hTwo.symm ▸ zero_lt_two
  simpa only [hTwo, Real.rpow_two] using (memℓp_gen_iff (f := a) hPos)

private theorem exists_vector_with_coefficients {H : Type u} {I : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis I ℂ H) (a : I → ℂ) (ha : Summable (fun j : I => ‖a j‖ ^ 2)) :
    ∃ x : H, ∀ j : I, b.repr x j = a j := by
  let z : lp (fun _ : I => ℂ) 2 := ⟨a, (square_summable_iff_lp a).2 ha⟩
  refine ⟨b.repr.symm z, ?_⟩
  intro j
  exact congrArg (fun w : lp (fun _ : I => ℂ) 2 => w j) (b.repr.apply_symm_apply z)

private theorem actual_square_graph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) :
    ∃ P : H →ₗ.[ℂ] H, ∀ x y : H,
      (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph := by
  let Sdom : Submodule ℂ D.domain := D.domain.comap D.toFun
  let S : Submodule ℂ H := Sdom.map D.domain.subtype
  have hIncluded : S ≤ D.domain := by
    intro x hx
    obtain ⟨d, _, h⟩ := hx
    change (d : H) = x at h
    exact h ▸ d.property
  let J : S →ₗ[ℂ] D.domain := Submodule.inclusion hIncluded
  have hPreserved (x : S) : (D.toFun.comp J) x ∈ D.domain := by
    obtain ⟨d, hd, h⟩ := x.property
    have hJ : J x = d := Subtype.ext h.symm
    change D (J x) ∈ D.domain
    rw [hJ]
    exact hd
  let Q : S →ₗ[ℂ] D.domain := LinearMap.codRestrict D.domain (D.toFun.comp J) hPreserved
  let P : H →ₗ.[ℂ] H := ⟨S, D.toFun.comp Q⟩
  have hFirst (x : S) : ((x : H), (Q x : H)) ∈ D.graph := D.mem_graph (J x)
  have hSecond (x : S) : ((Q x : H), P x) ∈ D.graph := D.mem_graph (Q x)
  refine ⟨P, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨a, ha, hP⟩ := (LinearPMap.mem_graph_iff P).1 hxy
    change (a : H) = x at ha
    change P a = y at hP
    refine ⟨(Q a : H), ?_, ?_⟩
    · rw [← ha]
      exact hFirst a
    · rw [← hP]
      exact hSecond a
  · rintro ⟨z, hxz, hzy⟩
    obtain ⟨a, ha, hA⟩ := (LinearPMap.mem_graph_iff D).1 hxz
    change (a : H) = x at ha
    change D a = z at hA
    have haDom : a ∈ Sdom := by
      change D a ∈ D.domain
      rw [hA]
      exact LinearPMap.mem_domain_of_mem_graph hzy
    let xS : S := ⟨x, ⟨a, haDom, ha⟩⟩
    have hJ : J xS = a := Subtype.ext ha.symm
    have hQ : (Q xS : H) = z := by
      change D (J xS) = z
      rwa [hJ]
    exact (LinearPMap.mem_graph_iff P).2 ⟨xS, rfl, D.mem_graph_snd_inj (hSecond xS) hzy hQ⟩

run_cmd Lean.logInfo "B477_LITERAL_COMPOSED_GRAPH"

private theorem intermediate_square_bound (c z : ℂ) :
    ‖c * z‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖c ^ 2 * z‖ ^ 2 := by
  simp only [norm_mul, norm_pow, mul_pow]
  have h : ‖c‖ ^ 2 ≤ 1 + (‖c‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖c‖ ^ 2 - 1 / 2)]
  calc
    _ ≤ (1 + (‖c‖ ^ 2) ^ 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

run_cmd Lean.logInfo "B477_L2_INTERMEDIATE_COEFFICIENT_BOUND"

theorem original_same_dirac_square_has_exact_closed_spectral_graph :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (I : Type v) (D : H →ₗ.[ℂ] H) (b : HilbertBasis I ℂ H) (ev : I → ℝ),
      Dense (D.domain : Set H) → IsClosed (D.graph : Set (H × H)) → D.adjoint = D →
      (∀ j : I, (b j, (ev j : ℂ) • b j) ∈ D.graph) →
      ∃ P : H →ₗ.[ℂ] H,
        (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) ∧
        IsClosed (P.graph : Set (H × H)) ∧
        (∀ x y : H, (x,y) ∈ P.graph ↔
          ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j) ∧
        (∀ x : H, x ∈ P.domain ↔
          Summable (fun j : I => ‖(ev j : ℂ) ^ 2 * b.repr x j‖ ^ 2)) := by
  intro H _ _ _ I D b ev hDense hClosed hSelf hEigen
  obtain ⟨P, hSteps⟩ := actual_square_graph D
  obtain ⟨hDGraph, _⟩ :=
    SameDiracGraphExactHilbertSpectralDomain.original_same_dirac_exact_hilbert_spectral_graph_and_domain
      H I D b ev hDense hClosed hSelf hEigen
  have hSquareSum (x : H) : Summable (fun j : I => ‖b.repr x j‖ ^ 2) :=
    (square_summable_iff_lp (fun j : I => b.repr x j)).1 (lp.memℓp (b.repr x))
  have hCoeffs (x y : H) : (x,y) ∈ P.graph ↔
      ∀ j : I, b.repr y j = (ev j : ℂ) ^ 2 * b.repr x j := by
    rw [hSteps]
    constructor
    · rintro ⟨z, hxz, hzy⟩ j
      rw [(hDGraph z y).1 hzy j, (hDGraph x z).1 hxz j, pow_two, mul_assoc]
    · intro h
      let a := fun j : I => (ev j : ℂ) * b.repr x j
      have hSum : Summable (fun j : I => ‖a j‖ ^ 2) := by
        apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (f := fun j : I => ‖b.repr x j‖ ^ 2 + ‖b.repr y j‖ ^ 2)
        · intro j
          rw [h j]
          exact intermediate_square_bound (ev j : ℂ) (b.repr x j)
        · exact (hSquareSum x).add (hSquareSum y)
      obtain ⟨z, hz⟩ := exists_vector_with_coefficients b a hSum
      refine ⟨z, (hDGraph x z).2 hz, (hDGraph z y).2 ?_⟩
      intro j
      rw [h j, hz j, pow_two, mul_assoc]
  have hClosedP : IsClosed (P.graph : Set (H × H)) := by
    have hSet : (P.graph : Set (H × H)) =
        ⋂ j : I, {p : H × H | b.repr p.2 j = (ev j : ℂ) ^ 2 * b.repr p.1 j} := by
      apply Set.ext
      rintro ⟨x,y⟩
      rw [Set.mem_iInter]
      exact hCoeffs x y
    have hContinuous (j : I) : Continuous (fun x : H => b.repr x j) := by
      have hRead : (fun x : H => b.repr x j) = ⇑(innerSL ℂ (b j)) := by
        funext x
        exact b.repr_apply_apply x j
      rw [hRead]
      exact (innerSL ℂ (b j)).continuous
    rw [hSet]
    apply isClosed_iInter
    intro j
    exact isClosed_eq ((hContinuous j).comp continuous_snd)
      (continuous_const.mul ((hContinuous j).comp continuous_fst))
  refine ⟨P, hSteps, hClosedP, hCoeffs, ?_⟩
  intro x
  let a := fun j : I => (ev j : ℂ) ^ 2 * b.repr x j
  change x ∈ P.domain ↔ Summable (fun j : I => ‖a j‖ ^ 2)
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := (LinearPMap.mem_domain_iff (f := P)).1 hx
    have hEq : (fun j : I => b.repr y j) = a := funext ((hCoeffs x y).1 hxy)
    rw [← hEq]
    exact hSquareSum y
  · intro h
    obtain ⟨y, hy⟩ := exists_vector_with_coefficients b a h
    exact LinearPMap.mem_domain_of_mem_graph ((hCoeffs x y).2 hy)

end KnotHolonomy.ProofExecution20261113.SameDiracSquareExactSpectralGraphAndDomain

run_cmd Lean.logInfo "B477_SOURCE_EOF"

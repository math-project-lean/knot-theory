import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarL2HasActualInfiniteOrthonormalFamily
import KnotHolonomy.ProofExecution20261113.FinitePositiveSquareResolventLevels

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAngularScalarSquaresHaveTheirTrueCompleteEigenbasis

universe u

open Module LinearMap

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1118:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

set_option maxHeartbeats 1500000 in
private theorem finite_orthonormal_images_above
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {I : Type}
    (R : H →L[ℝ] H) (hCompact : IsCompactOperator R)
    (v : I → H) (hv : Orthonormal ℝ v) (t : I → ℝ)
    (hEigen : ∀ i, R (v i) = t i • v i) (ε : ℝ) (hε : 0 < ε) :
    Set.Finite {i : I | ε ≤ t i} := by
  classical
  let A : Set I := {i | ε ≤ t i}
  change A.Finite
  by_contra hInf
  let e : ℕ ↪ A := Set.Infinite.natEmbedding A hInf
  let j (n : ℕ) : I := (e n : I)
  have hj : Injective j := fun _ _ h => e.injective (Subtype.ext h)
  have ht (n : ℕ) : ε ≤ t (j n) := (e n).property
  let F (n : ℕ) : H := R (v (j n))
  have hF (n : ℕ) : F n = t (j n) • v (j n) := hEigen (j n)
  have hNorm (n : ℕ) : ‖F n‖ = t (j n) := by
    rw [hF, norm_smul, hv.norm_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hε.le.trans (ht n))]
  have hSeparated (m n : ℕ) (hmn : m ≠ n) : ε ≤ dist (F m) (F n) := by
    have hOrth : inner ℝ (F m) (F n) = 0 := by
      rw [hF m, hF n, real_inner_smul_left, real_inner_smul_right,
        hv.inner_eq_zero (fun he => hmn (hj he)), mul_zero, mul_zero]
    rw [dist_eq_norm]
    apply (sq_le_sq₀ hε.le (norm_nonneg _)).1
    rw [@norm_sub_sq ℝ, hOrth]
    simp only [map_zero, mul_zero, sub_zero]
    calc
      ε ^ 2 ≤ ‖F m‖ ^ 2 := pow_le_pow_left₀ hε.le (by rw [hNorm]; exact ht m) 2
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
  have hUnit (n : ℕ) : v (j n) ∈ Metric.closedBall (0 : H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hv.norm_eq_one]
  have hKCompact : IsCompact (closure (R '' Metric.closedBall (0 : H) 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := R.toLinearMap) hCompact 1
  have hMem (n : ℕ) : F n ∈ closure (R '' Metric.closedBall (0 : H) 1) :=
    subset_closure ⟨v (j n), hUnit n, rfl⟩
  obtain ⟨p, _, s, hs, hConv⟩ := hKCompact.isSeqCompact hMem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hConv.cauchySeq ε hε
  exact (not_lt_of_ge (hSeparated (s N) (s (N + 1)) (hs (Nat.lt_succ_self N)).ne))
    (hN N le_rfl (N + 1) (Nat.le_succ N))

run_cmd recordBoundary "FINITE_ORTHONORMAL_SPECTRAL_CAPS_DONE"

private theorem eigenspace_level_bounds
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) (hPos : ∀ x, 0 ≤ inner ℝ (R x) x)
    (hNorm : ‖R‖ ≤ 1) (hInj : Injective R)
    {t : ℝ} {x : H} (hx : R x = t • x) (hne : x ≠ 0) :
    0 < t ∧ t ≤ 1 := by
  have hi : 0 < inner ℝ x x := real_inner_self_pos.mpr hne
  have hp := hPos x
  rw [hx, real_inner_smul_left] at hp
  have h0 : 0 ≤ t := nonneg_of_mul_nonneg_left hp hi
  have hne0 : t ≠ 0 := by
    intro hz
    apply hne
    apply hInj
    rw [hx, hz, zero_smul, map_zero]
  have hOp := R.le_opNorm x
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at hOp
  exact ⟨lt_of_le_of_ne h0 hne0.symm,
    (le_of_mul_le_mul_right hOp (norm_pos_iff.mpr hne)).trans hNorm⟩

set_option maxHeartbeats 1800000 in
private theorem exists_complete_real_eigenbasis
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : H →L[ℝ] H) (hSym : R.IsSymmetric) (hPos : ∀ x, 0 ≤ inner ℝ (R x) x)
    (hNorm : ‖R‖ ≤ 1) (hCompact : IsCompactOperator R) (hInj : Injective R)
    (hInfDim : ¬FiniteDimensional ℝ H) :
    ∃ (b : HilbertBasis ℕ ℝ H) (t : ℕ → ℝ),
      (∀ j, 0 < t j ∧ t j ≤ 1) ∧ ∀ j, R (b j) = t j • b j := by
  classical
  let E (t : ℝ) := Module.End.eigenspace R.toLinearMap t
  let Levels : Type := {t : ℝ // Module.End.HasEigenvalue R.toLinearMap t}
  have hPick (t : Levels) : ∃ x : H, ‖x‖ = 1 ∧ R x = (t : ℝ) • x := by
    obtain ⟨w, hw⟩ := t.property.exists_hasEigenvector
    let x := (‖w‖⁻¹ : ℝ) • w
    refine ⟨x, ?_, ?_⟩
    · have hNonzero : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw.2).ne'
      rw [show x = (‖w‖⁻¹ : ℝ) • w from rfl, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
      exact inv_mul_cancel₀ hNonzero
    · exact Module.End.mem_eigenspace_iff.mp ((E (t : ℝ)).smul_mem _ hw.1)
  choose w hwNorm hwEigen using hPick
  have hBounds (t : Levels) : 0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 := by
    apply eigenspace_level_bounds R hPos hNorm hInj (hwEigen t)
    intro hz
    have hnormOne := hwNorm t
    rw [hz, norm_zero] at hnormOne
    exact (zero_ne_one (α := ℝ)) hnormOne
  have hLevelsOrtho : Orthonormal ℝ w := by
    refine ⟨hwNorm, ?_⟩
    intro s t hst
    exact hSym.orthogonalFamily_eigenspaces (fun h => hst (Subtype.ext h))
      ⟨w s, Module.End.mem_eigenspace_iff.mpr (hwEigen s)⟩
      ⟨w t, Module.End.mem_eigenspace_iff.mpr (hwEigen t)⟩
  let caps (n : ℕ) : Set Levels := {t | 1 / ((n : ℝ) + 1) ≤ (t : ℝ)}
  have hCaps (n : ℕ) : (caps n).Finite :=
    finite_orthonormal_images_above R hCompact w hLevelsOrtho Subtype.val hwEigen _ (by positivity)
  have hCount : (⋃ n, caps n).Countable := Set.countable_iUnion fun n => (hCaps n).countable
  have hAll : (Set.univ : Set Levels) ⊆ ⋃ n, caps n := by
    intro t _
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hBounds t).1
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  let : Countable Levels := Set.countable_univ_iff.mp (hCount.mono hAll)
  let I := Σ t : Levels, Fin (Module.finrank ℝ (E t.1))
  let b (t : Levels) : OrthonormalBasis (Fin (Module.finrank ℝ (E t.1))) ℝ (E t.1) :=
    let : FiniteDimensional ℝ (E t.1) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hCompact t.1 (hBounds t).1.ne'
    stdOrthonormalBasis ℝ (E t.1)
  let v (j : I) : H := (b j.1 j.2 : H)
  have hv : Orthonormal ℝ v := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t, i⟩
      exact (b t).norm_eq_one i
    · rintro ⟨s, i⟩ ⟨t, j⟩ hDifferent
      by_cases hst : s = t
      · subst t
        have hij : i ≠ j := fun h => hDifferent (by cases h; rfl)
        exact (b s).orthonormal.inner_eq_zero hij
      · exact hSym.orthogonalFamily_eigenspaces (fun h => hst (Subtype.ext h))
          (b s i) (b t j)
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hLocal (t : Levels) : E t.1 ≤ W := by
    intro x hx
    let z : E t.1 := ⟨x, hx⟩
    have hBasisSpan : Submodule.span ℝ (Set.range (b t).toBasis) ≤ W.comap (E t.1).subtype := by
      apply Submodule.span_le.2
      rintro _ ⟨j, rfl⟩
      change v ⟨t, j⟩ ∈ W
      exact Submodule.subset_span ⟨⟨t, j⟩, rfl⟩
    exact hBasisSpan ((b t).toBasis.mem_span z)
  have hTotal : (⨆ t : ℝ, E t) ≤ W := by
    apply iSup_le
    intro t x hx
    by_cases hz : x = 0
    · rw [hz]
      exact W.zero_mem
    · let level : Levels := ⟨t, Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hz⟩⟩
      exact hLocal level hx
  have hOrth : Wᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    have hAllOrth : (⨆ t : ℝ, E t)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hCompact hSym
    rw [← hAllOrth]
    exact Submodule.orthogonal_le hTotal
  let B : HilbertBasis I ℝ H := HilbertBasis.mkOfOrthogonalEqBot hv hOrth
  let : Infinite I := by
    by_contra h
    let : Finite I := not_infinite_iff_finite.mp h
    let : Fintype I := Fintype.ofFinite I
    exact hInfDim B.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let : Countable I := by
    change Countable (Σ t : Levels, Fin (Module.finrank ℝ (E t.1)))
    infer_instance
  let : Encodable I := Encodable.ofCountable I
  let e : I ≃ ℕ := Classical.choice ((Encodable.encode' I).antisymm (Infinite.natEmbedding I))
  let vNat : ℕ → H := v ∘ e.symm
  have hRange : Set.range vNat = Set.range v := by
    change Set.range (v ∘ e.symm) = Set.range v
    rw [Set.range_comp, Set.range_eq_univ.mpr e.symm.surjective, Set.image_univ]
  have hNatOrtho : Orthonormal ℝ vNat := hv.comp e.symm e.symm.injective
  have hNatOrth : (Submodule.span ℝ (Set.range vNat))ᗮ = ⊥ := by rw [hRange]; exact hOrth
  let BNat : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot hNatOrtho hNatOrth
  let tNat : ℕ → ℝ := fun j => (e.symm j).1.1
  refine ⟨BNat, tNat, fun j => hBounds (e.symm j).1, ?_⟩
  intro j
  have hB : BNat j = vNat j := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hNatOrtho hNatOrth) j
  rw [hB]
  exact Module.End.mem_eigenspace_iff.mp (b (e.symm j).1 (e.symm j).2).property

run_cmd recordBoundary "COMPLETE_REAL_BASIS_DONE"

set_option maxHeartbeats 1200000 in
private theorem hessian_graph_in_eigenbasis
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H) (R : H →L[ℝ] H)
    (hGraph : ∀ f x : H, R f = x ↔ (x, f - x) ∈ T.graph)
    (hSym : ∀ f g : H, inner ℝ (R f) g = inner ℝ f (R g))
    (hCompact : IsCompactOperator R)
    (b : HilbertBasis ℕ ℝ H) (t : ℕ → ℝ)
    (ht : ∀ j, 0 < t j ∧ t j ≤ 1) (hEigen : ∀ j, R (b j) = t j • b j) :
    ∃ freq : ℕ → ℝ,
      (∀ j : ℕ, 0 ≤ freq j ∧
        R (b j) = (1 + (freq j)^2)⁻¹ • b j ∧
        (b j, (freq j)^2 • b j) ∈ T.graph) ∧
      (∀ C : ℝ, Set.Finite {j : ℕ | freq j ≤ C}) ∧
      (∀ x y : H, (x,y) ∈ T.graph ↔
        ∀ j : ℕ, b.repr y j = (freq j)^2 * b.repr x j) := by
  let freq (j : ℕ) := Real.sqrt ((t j)⁻¹ - 1)
  have hNonneg (j : ℕ) : 0 ≤ freq j := Real.sqrt_nonneg _
  have hInv (j : ℕ) : 1 ≤ (t j)⁻¹ := (one_le_inv₀ (ht j).1).mpr (ht j).2
  have hShift (j : ℕ) : 1 + (freq j)^2 = (t j)⁻¹ := by
    change 1 + (Real.sqrt ((t j)⁻¹ - 1))^2 = (t j)⁻¹
    rw [Real.sq_sqrt (sub_nonneg.mpr (hInv j))]
    ring
  have hLevel (j : ℕ) : t j = (1 + (freq j)^2)⁻¹ := by rw [hShift, inv_inv]
  refine ⟨freq, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hNonneg j, (hEigen j).trans (congrArg (fun c : ℝ => c • b j) (hLevel j)), ?_⟩
    have hR : R ((1 + (freq j)^2) • b j) = b j := by
      rw [map_smul, hEigen j, smul_smul, hShift, inv_mul_cancel₀ (ht j).1.ne', one_smul]
    have hMem := (hGraph _ _).mp hR
    rwa [add_smul, one_smul, add_sub_cancel_left] at hMem
  · intro C
    by_cases hC : 0 ≤ C
    · have hε : 0 < (1 + C ^ 2)⁻¹ := inv_pos.mpr (by positivity)
      apply (finite_orthonormal_images_above R hCompact b b.orthonormal t hEigen _ hε).subset
      intro j hj
      change freq j ≤ C at hj
      change (1 + C ^ 2)⁻¹ ≤ t j
      rw [hLevel j]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (add_le_add_right (pow_le_pow_left₀ (hNonneg j) hj 2) 1)
    · apply Set.finite_empty.subset
      intro j hj
      exact (hC ((hNonneg j).trans hj)).elim
  · have hCoeff (x : H) (j : ℕ) : b.repr (R x) j = t j * b.repr x j := by
      simp only [HilbertBasis.repr_apply_apply]
      rw [← hSym (b j) x, hEigen j, real_inner_smul_left]
    have hAdd (x y : H) (j : ℕ) : b.repr (x + y) j = b.repr x j + b.repr y j := by
      simp only [HilbertBasis.repr_apply_apply, inner_add_right]
    intro x y
    have hGraphSum : R (x + y) = x ↔ (x, y) ∈ T.graph := by
      simpa only [add_sub_cancel_left] using hGraph (x + y) x
    constructor
    · intro h j
      have hEq := congrArg (fun z : H => b.repr z j) (hGraphSum.mpr h)
      change b.repr (R (x + y)) j = b.repr x j at hEq
      rw [hCoeff, hAdd, hLevel j, ← div_eq_inv_mul] at hEq
      have hn : (1 + (freq j)^2 : ℝ) ≠ 0 := by positivity
      have hCross := (div_eq_iff hn).mp hEq
      calc
        b.repr y j = b.repr x j * (1 + (freq j)^2) - b.repr x j := by rw [← hCross]; ring
        _ = (freq j)^2 * b.repr x j := by ring
    · intro h
      apply hGraphSum.mp
      apply b.repr.injective
      apply lp.ext
      funext j
      rw [hCoeff, hAdd, h j, hLevel j, ← div_eq_inv_mul]
      have hn : (1 + (freq j)^2 : ℝ) ≠ 0 := by positivity
      apply (div_eq_iff hn).mpr
      ring

theorem the_actual_real_scalar_square_has_its_complete_countable_diagonal_graph :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let μ := patchedConeMeasure K ν;
  let L := Lp SU2HilbertTrace.HilbertSU2 2 μ;
  ∀ (T : L →ₗ.[ℝ] L) (R : L →L[ℝ] L),
    (∀ f x : L, R f = x ↔ (x,f-x) ∈ T.graph) →
    (∀ f g : L, inner ℝ (R f) g = inner ℝ f (R g)) →
    (∀ f : L, 0 ≤ inner ℝ (R f) f) →
    ‖R‖ ≤ 1 → IsCompactOperator R → Function.Injective R →
    ∃ (b : HilbertBasis ℕ ℝ L) (freq : ℕ → ℝ),
      (∀ j : ℕ, 0 ≤ freq j ∧
        R (b j) = (1 + (freq j)^2)⁻¹ • b j ∧
        (b j, (freq j)^2 • b j) ∈ T.graph) ∧
      (∀ C : ℝ, Set.Finite {j : ℕ | freq j ≤ C}) ∧
      (∀ x y : L, (x,y) ∈ T.graph ↔
        ∀ j : ℕ, b.repr y j = (freq j)^2 * b.repr x j) := by
  intro K ν hν μ L T R hGraph hSym hPos hNorm hCompact hInj
  obtain ⟨_, _, _, _, _, _, hInfDim⟩ :=
    OriginalASDBoundaryScalarL2HasActualInfiniteOrthonormalFamily.the_actual_cone_scalar_carrier_has_a_disjoint_infinite_orthonormal_family
      K ν hν
  have hRSym : R.IsSymmetric := hSym
  obtain ⟨b, t, ht, hEigen⟩ := exists_complete_real_eigenbasis R hRSym hPos hNorm hCompact hInj hInfDim
  obtain ⟨freq, hValues, hCaps, hDiag⟩ := hessian_graph_in_eigenbasis T R hGraph hSym hCompact b t ht hEigen
  exact ⟨b, freq, hValues, hCaps, hDiag⟩

run_cmd recordBoundary "EXACT_ORIGINAL_DIAGONAL_GRAPH_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDAngularScalarSquaresHaveTheirTrueCompleteEigenbasis

import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBoundarySquaresHaveTheirActualCompactResolvents
import KnotHolonomy.ProofExecution20261113.OriginalASDAngularScalarSquaresHaveTheirTrueCompleteEigenbasis
import KnotHolonomy.ProofExecution20261113.OriginalASDCommonComplexHilbertModesReadBothRealPhysicalColors

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBothAngularScalarEndsSupplyTheSameComplexModeSpace

universe u

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1121:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev ModeSpace := lp (fun _ : ℕ => ℂ) 2

private def modeGraph (freq : ℕ → ℝ) : Submodule ℂ (ModeSpace × ModeSpace) where
  carrier := {p | ∀ j : ℕ, p.2 j = ((freq j : ℂ)^2) * p.1 j}
  zero_mem' := by
    intro j
    change (0 : ℂ) = ((freq j : ℂ)^2) * 0
    rw [mul_zero]
  add_mem' := by
    intro x y hx hy j
    change x.2 j + y.2 j = ((freq j : ℂ)^2) * (x.1 j + y.1 j)
    rw [hx j, hy j, mul_add]
  smul_mem' := by
    intro r x hx j
    change r * x.2 j = ((freq j : ℂ)^2) * (r * x.1 j)
    rw [hx j]
    ring

private def modeOperator (freq : ℕ → ℝ) : ModeSpace →ₗ.[ℂ] ModeSpace :=
  (modeGraph freq).toLinearPMap

private theorem modeOperator_graph (freq : ℕ → ℝ) (x y : ModeSpace) :
    (x,y) ∈ (modeOperator freq).graph ↔ ∀ j : ℕ, y j = ((freq j : ℂ)^2) * x j := by
  have hSingle (p : ModeSpace × ModeSpace) (hp : p ∈ modeGraph freq) (h₀ : p.1 = 0) :
      p.2 = 0 := by
    apply lp.ext
    funext j
    change p.2 j = 0
    change ∀ j : ℕ, p.2 j = ((freq j : ℂ)^2) * p.1 j at hp
    rw [hp j, h₀]
    exact mul_zero _
  change (x,y) ∈ (modeGraph freq).toLinearPMap.graph ↔ _
  rw [(modeGraph freq).toLinearPMap_graph_eq hSingle]
  rfl

private theorem same_basis_vector_in_mode_graph (freq : ℕ → ℝ) (eb : HilbertBasis ℕ ℂ ModeSpace)
    (hId : ∀ x : ModeSpace, ∀ j : ℕ, eb.repr x j = x j) (j : ℕ) :
    (eb j, ((freq j : ℂ)^2) • eb j) ∈ (modeOperator freq).graph := by
  rw [modeOperator_graph]
  intro k
  change ((freq j : ℂ)^2) * (eb j) k = ((freq k : ℂ)^2) * (eb j) k
  by_cases h : k = j
  · subst k
    rfl
  · have hEval : eb.repr (eb j) k = (lp.single 2 j (1 : ℂ) : ModeSpace) k :=
      congrArg (fun w : ModeSpace => w k) (eb.repr_self j)
    have hZero : (eb j) k = 0 := by
      rw [← hId (eb j) k, hEval]
      simp [lp.single_apply, h]
    rw [hZero, mul_zero, mul_zero]

run_cmd recordBoundary "EXACT_COMPLEX_COORDINATE_GRAPH_DONE"

private theorem complex_coordinates_iff
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (b : HilbertBasis ℕ ℝ L) (read : ModeSpace ≃ₗᵢ[ℝ] WithLp 2 (L × L))
    (hRead : ∀ (x : ModeSpace) (j : ℕ),
      b.repr (read x).fst j = (x j).re ∧ b.repr (read x).snd j = (x j).im)
    (freq : ℕ → ℝ) (x y : ModeSpace) :
    (∀ j : ℕ, y j = ((freq j : ℂ)^2) * x j) ↔
      (∀ j : ℕ, b.repr (read y).fst j = (freq j)^2 * b.repr (read x).fst j) ∧
      (∀ j : ℕ, b.repr (read y).snd j = (freq j)^2 * b.repr (read x).snd j) := by
  have hre (j : ℕ) : (((freq j : ℂ)^2) * x j).re = (freq j)^2 * (x j).re := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him (j : ℕ) : (((freq j : ℂ)^2) * x j).im = (freq j)^2 * (x j).im := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  constructor
  · intro h
    constructor <;> intro j
    · rw [(hRead y j).1, (hRead x j).1, ← hre j]
      exact congrArg Complex.re (h j)
    · rw [(hRead y j).2, (hRead x j).2, ← him j]
      exact congrArg Complex.im (h j)
  · rintro ⟨hreJ, himJ⟩ j
    apply Complex.ext
    · rw [hre j, ← (hRead y j).1, ← (hRead x j).1]
      exact hreJ j
    · rw [him j, ← (hRead y j).2, ← (hRead x j).2]
      exact himJ j

private theorem positive_gap_of_finite_low_frequencies (freq : ℕ → ℝ)
    (hFinite : Set.Finite {j : ℕ | freq j ≤ 1}) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ j : ℕ, 0 < freq j → gap ≤ freq j := by
  classical
  let lows := hFinite.toFinset
  let positive := (lows.filter fun j => 0 < freq j).image freq
  let values := insert 1 positive
  have hOne : (1 : ℝ) ∈ values := Finset.mem_insert_self _ _
  let hNonempty : values.Nonempty := ⟨1, hOne⟩
  let gap := values.min' hNonempty
  have hPos : 0 < gap := by
    have hm : gap ∈ values := Finset.min'_mem values hNonempty
    rcases Finset.mem_insert.mp hm with hh | hh
    · rw [hh]
      exact zero_lt_one
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hh
      rw [← heq]
      exact (Finset.mem_filter.mp hi).2
  refine ⟨gap, hPos, ?_⟩
  intro j hj
  by_cases h : freq j ≤ 1
  · have hLow : j ∈ lows := hFinite.mem_toFinset.mpr h
    have hVal : freq j ∈ values := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hLow, hj⟩, rfl⟩)
    exact Finset.min'_le values _ hVal
  · exact (Finset.min'_le values 1 hOne).trans (lt_of_not_ge h).le

private theorem common_positive_gap (freq : Bool → ℕ → ℝ)
    (hFinite : ∀ e, Set.Finite {j : ℕ | freq e j ≤ 1}) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ e j, 0 < freq e j → gap ≤ freq e j := by
  obtain ⟨g₀, hg₀, h₀⟩ := positive_gap_of_finite_low_frequencies (freq false) (hFinite false)
  obtain ⟨g₁, hg₁, h₁⟩ := positive_gap_of_finite_low_frequencies (freq true) (hFinite true)
  refine ⟨min g₀ g₁, lt_min hg₀ hg₁, ?_⟩
  intro e j hj
  cases e
  · exact (min_le_left g₀ g₁).trans (h₀ j hj)
  · exact (min_le_right g₀ g₁).trans (h₁ j hj)

run_cmd recordBoundary "REAL_IMAGINARY_AND_FINITE_GAP_DONE"

set_option maxHeartbeats 3500000 in

theorem the_actual_two_angular_scalar_squares_supply_the_common_complex_graph :
∀ (a b omega : ℝ),
  0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν omega),
      ASDReference.BoundaryNormalForm ν ell S.boundary → S.BoundaryIsFlat →
      ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
        let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
        let A := S.boundary;
        let baseVol := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
        let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (baseVol e);
        let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
        let H := fun e : Bool => minimalHessian (Kb e) hν (z₀ e) (A e).val
          (A e).property.1 (A e).property.2;
        let V := lp (fun _ : ℕ => ℂ) 2;
        ∃ (eb : HilbertBasis ℕ ℂ V)
          (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
          (freq : Bool → ℕ → ℝ)
          (ι : ∀ e : Bool, EndR e →ₗᵢ[ℝ] EndH e)
          (TB : Bool → V →ₗ.[ℂ] V),
          (∀ x : V, ∀ j : ℕ, eb.repr x j = x j) ∧
          (∀ e x, readScalar e ((Complex.I : ℂ) • x) =
            WithLp.toLp 2 (-(readScalar e x).snd,(readScalar e x).fst)) ∧
          (∀ e, (H e).adjoint = H e) ∧
          (∀ (e : Bool) (f : EndR e),
            (fun p => ι e f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) ∧
          (∀ e j, 0 ≤ freq e j) ∧
          (∀ (e : Bool) (C : ℝ), Set.Finite {j : ℕ | freq e j ≤ C}) ∧
          (∃ gap : ℝ, 0 < gap ∧ ∀ e j, 0 < freq e j → gap ≤ freq e j) ∧
          let squared := fun (e : Bool) (x y : EndR e) =>
            ∃ m : EndH e, (ι e x,m) ∈ (H e).graph ∧ (m,ι e y) ∈ (H e).graph;
          (∀ e (x : EndR e), squared e x 0 ↔ (ι e x,0) ∈ (H e).graph) ∧
          (∀ e x y, (x,y) ∈ (TB e).graph ↔
            squared e (readScalar e x).fst (readScalar e y).fst ∧
            squared e (readScalar e x).snd (readScalar e y).snd) ∧
          (∀ e x y, (x,y) ∈ (TB e).graph ↔
            ∀ j : ℕ, y j = ((freq e j : ℂ)^2) * x j) ∧
          (∀ e j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ (TB e).graph) := by
  intro a b omega ha hab hb hmem
  obtain ⟨N, hN, hSupply⟩ :=
    OriginalASDScalarBoundarySquaresHaveTheirActualCompactResolvents.the_same_original_scalar_boundary_squares_have_compact_positive_resolvents
      a b omega ha hab hb hmem
  refine ⟨N, hN, ?_⟩
  intro ν hνN ell hCompat K disk S hNormal hFlat hν z₀ Kb A baseVol EndR EndH H V
  have hEach (e : Bool) :
      (H e).adjoint = H e ∧
      ∃ (ι : EndR e →ₗᵢ[ℝ] EndH e) (b : HilbertBasis ℕ ℝ (EndR e)) (freq : ℕ → ℝ),
        (∀ f : EndR e, (fun p => ι f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) ∧
        (∀ j, 0 ≤ freq j) ∧ (∀ C : ℝ, Set.Finite {j : ℕ | freq j ≤ C}) ∧
        ∀ x y : EndR e,
          (∃ m : EndH e, (ι x,m) ∈ (H e).graph ∧ (m,ι y) ∈ (H e).graph) ↔
            ∀ j : ℕ, b.repr y j = (freq j)^2 * b.repr x j := by
    obtain ⟨hSA, ι, _, T, R, hι, _, _, _, hT, _, hInverse, hSym, hPos, hNorm, hCompact, hInj⟩ :=
      hSupply ν hνN ell hCompat S hNormal hFlat e (z₀ e) hν
    obtain ⟨b, freq, hEv, hCaps, hDiag⟩ :=
      OriginalASDAngularScalarSquaresHaveTheirTrueCompleteEigenbasis.the_actual_real_scalar_square_has_its_complete_countable_diagonal_graph
        (Kb e) (ν : ℝ) hν T R hInverse hSym hPos hNorm hCompact hInj
    exact ⟨hSA, ι, b, freq, hι, fun j => (hEv j).1, hCaps,
      fun x y => (hT x y).symm.trans (hDiag x y)⟩
  have hSA (e : Bool) : (H e).adjoint = H e := (hEach e).1
  choose ι b freq hι hNonneg hCaps hRealDiag using fun e => (hEach e).2
  obtain ⟨eb, hEb, hReads⟩ :=
    OriginalASDCommonComplexHilbertModesReadBothRealPhysicalColors.the_fixed_complex_sequence_basis_reads_each_actual_real_hilbert_basis
  have hReadEach (e : Bool) :
      ∃ read : ModeSpace ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e),
        (∀ (x : ModeSpace) (j : ℕ),
          (b e).repr (read x).fst j = (x j).re ∧ (b e).repr (read x).snd j = (x j).im) ∧
        (∀ x : ModeSpace, read ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(read x).snd,(read x).fst)) := by
    obtain ⟨read, hCoord, _, hImag, _⟩ := hReads (EndR e) (b e)
    exact ⟨read, hCoord, hImag⟩
  choose readScalar hRead hImag using hReadEach
  let TB (e : Bool) := modeOperator (freq e)
  let squared (e : Bool) (x y : EndR e) :=
    ∃ m : EndH e, (ι e x,m) ∈ (H e).graph ∧ (m,ι e y) ∈ (H e).graph
  have hZero (e : Bool) (x : EndR e) : squared e x 0 ↔ (ι e x,0) ∈ (H e).graph := by
    constructor
    · rintro ⟨m, hm, hm₀⟩
      let G := closedCompactHessianGraph (Kb e) hν (z₀ e)
        (A e).val (A e).property.1 (A e).property.2
      have hGraphSet : ((H e).graph : Set (EndH e × EndH e)) = G :=
        FixedCone.minimalHessian_graph (Kb e) hν (z₀ e) (A e).val (A e).property.1 (A e).property.2
      have hFirst : (ι e x,m) ∈ G :=
        Eq.mp (congrArg (fun C : Set (EndH e × EndH e) => (ι e x,m) ∈ C) hGraphSet) hm
      have hGraphZero : (m,0) ∈ (H e).graph := by
        simpa only [map_zero] using hm₀
      have hSecond : (m,0) ∈ G :=
        Eq.mp (congrArg (fun C : Set (EndH e × EndH e) => (m,0) ∈ C) hGraphSet) hGraphZero
      have hEnergy := closedCompactHessianGraph_green (Kb e) hν (z₀ e)
        (A e).val (A e).property.1 (A e).property.2 hFirst hSecond
      change inner ℝ m m = inner ℝ (ι e x) 0 at hEnergy
      rw [inner_zero_right, real_inner_self_eq_norm_sq] at hEnergy
      have hM : m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hEnergy)
      rwa [hM] at hm
    · intro h
      refine ⟨0, h, ?_⟩
      rw [map_zero]
      exact (H e).graph.zero_mem
  have hPhysical (e : Bool) (x y : ModeSpace) :
      (x,y) ∈ (TB e).graph ↔
        squared e (readScalar e x).fst (readScalar e y).fst ∧
        squared e (readScalar e x).snd (readScalar e y).snd := by
    rw [modeOperator_graph]
    exact (complex_coordinates_iff (b e) (readScalar e) (hRead e) (freq e) x y).trans
      (and_congr (hRealDiag e _ _).symm (hRealDiag e _ _).symm)
  exact ⟨eb, readScalar, freq, ι, TB, hEb, hImag, hSA, hι, hNonneg, hCaps,
    common_positive_gap freq (fun e => hCaps e 1), hZero, hPhysical,
    fun e => modeOperator_graph (freq e),
    fun e j => same_basis_vector_in_mode_graph (freq e) eb hEb j⟩

run_cmd recordBoundary "SAME_TWO_PHYSICAL_MODE_GRAPHS_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDBothAngularScalarEndsSupplyTheSameComplexModeSpace

import KnotHolonomy.ProofExecution20261113.NativeDiagonalEndHessianGapAndWeight

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarL2HasActualInfiniteOrthonormalFamily

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1116:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_192cf9fdc9de_B1116_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem disjoint_open_regions_in_the_actual_complement (K : Representative) :
    ∃ U : ℕ → Set (Complement K),
      (∀ j, IsOpen (U j) ∧ (U j).Nonempty) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) := by
  obtain ⟨p⟩ := complement_nonempty K
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) p
  let z := c p
  have hz : z ∈ c.target := mem_chart_target _ p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target z hz
  let a (j : ℕ) : ℝ := r / ((j : ℝ) + 2)
  have hPos (j : ℕ) : 0 < a j := div_pos hr (by positivity)
  have hLt (j : ℕ) : a j < r := by
    apply div_lt_self hr
    have h : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hAnti : StrictAnti a := by
    intro i j hij
    refine div_lt_div_of_pos_left hr (by positivity) ?_
    have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  let W (j : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball z r ∩ (fun x => dist x z) ⁻¹' Ioo (a (j + 1)) (a j)
  have hWOpen (j : ℕ) : IsOpen (W j) :=
    Metric.isOpen_ball.inter (isOpen_Ioo.preimage (continuous_id.dist continuous_const))
  have hWNonempty (j : ℕ) : (W j).Nonempty := by
    let v := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
    let t := (a (j + 1) + a j) / 2
    have hsucc := hAnti (Nat.lt_succ_self j)
    have hLow : a (j + 1) < t := by dsimp [t]; linarith
    have hHigh : t < a j := by dsimp [t]; linarith
    have ht : 0 < t := (hPos (j + 1)).trans hLow
    have hDist : dist (z + t • v) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    refine ⟨z + t • v, Metric.mem_ball.mpr ?_, ?_⟩
    · rw [hDist]
      exact hHigh.trans (hLt j)
    · change a (j + 1) < dist (z + t • v) z ∧ dist (z + t • v) z < a j
      rw [hDist]
      exact ⟨hLow,hHigh⟩
  have hDisjOfLt (i j : ℕ) (hij : i < j) : Disjoint (W i) (W j) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have h1 : a (i + 1) < dist x z := hxi.2.1
    have h2 : dist x z < a j := hxj.2.2
    have h3 : a j ≤ a (i + 1) := hAnti.antitone (Nat.succ_le_of_lt hij)
    exact (not_lt_of_ge h3) (h1.trans h2)
  let U (j : ℕ) : Set (Complement K) := c.source ∩ c ⁻¹' W j
  refine ⟨U, fun j => ⟨c.isOpen_inter_preimage (hWOpen j), ?_⟩, ?_⟩
  · obtain ⟨w, hw⟩ := hWNonempty j
    have hwt : w ∈ c.target := hball hw.1
    refine ⟨c.symm w, c.map_target hwt, ?_⟩
    change c (c.symm w) ∈ W j
    rw [c.right_inv hwt]
    exact hw
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hd : Disjoint (W i) (W j) :=
      (lt_or_gt_of_ne hij).elim (hDisjOfLt i j) (fun h => (hDisjOfLt j i h).symm)
    exact Set.disjoint_left.mp hd hx.2 hx'.2

run_cmd recordBoundary "ACTUAL_OPEN_REGIONS_IN_ONE_COMPLEMENT_CHART"

theorem the_actual_cone_scalar_carrier_has_a_disjoint_infinite_orthonormal_family :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement K;
  let μ := patchedConeMeasure K ν;
  let V := SU2HilbertTrace.HilbertSU2;
  let L := Lp V 2 μ;
  ∃ (U : ℕ → Set B) (f : ℕ → L),
    (∀ j : ℕ, IsOpen (U j) ∧ (U j).Nonempty ∧ 0 < μ (U j) ∧ μ (U j) < ⊤) ∧
    Pairwise (fun i j : ℕ => Disjoint (U i) (U j)) ∧
    (∀ j : ℕ, (fun q : B => f j q) =ᵐ[μ]
      (U j).indicator (fun _ => (Real.sqrt (μ.real (U j)))⁻¹ • FixedCone.referenceColor)) ∧
    Orthonormal ℝ f ∧ ¬FiniteDimensional ℝ L
:= by

  intro K ν hν B μ V L
  let : μ.IsOpenPosMeasure := patchedConeMeasure_fullSupport K hν.ne'
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  obtain ⟨U,hOpen,hDisj⟩ := disjoint_open_regions_in_the_actual_complement K
  have hMass (j : ℕ) : 0 < μ (U j) ∧ μ (U j) < ⊤ :=
    ⟨IsOpen.measure_pos μ (hOpen j).1 (hOpen j).2, measure_lt_top μ (U j)⟩
  let c (j : ℕ) : V := (Real.sqrt (μ.real (U j)))⁻¹ • FixedCone.referenceColor
  let f (j : ℕ) : L :=
    indicatorConstLp 2 (hOpen j).1.measurableSet (hMass j).2.ne (c j)
  have hf (j : ℕ) : (fun q : B => f j q) =ᵐ[μ] (U j).indicator (fun _ => c j) :=
    indicatorConstLp_coeFn
  have hNorm (j : ℕ) : ‖f j‖ = 1 := by
    have hReal : 0 < μ.real (U j) :=
      ENNReal.toReal_pos (hMass j).1.ne' (hMass j).2.ne
    have hSqrt := Real.sqrt_pos.2 hReal
    rw [show ‖f j‖ = ‖c j‖ * μ.real (U j) ^ (1 / (2 : ℝ)) from
      norm_indicatorConstLp (by norm_num) (by simp)]
    rw [← Real.sqrt_eq_rpow]
    dsimp only [c]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSqrt.le), referenceColor_norm,
      mul_one, inv_mul_cancel₀ hSqrt.ne']
  have hOrtho : Orthonormal ℝ f := by
    refine ⟨hNorm, ?_⟩
    intro i j hij
    change ⟪indicatorConstLp 2 (hOpen i).1.measurableSet (hMass i).2.ne (c i),
      indicatorConstLp 2 (hOpen j).1.measurableSet (hMass j).2.ne (c j)⟫_ℝ = 0
    rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ)
      (hOpen i).1.measurableSet (hOpen j).1.measurableSet (hMass i).2.ne (hMass j).2.ne,
      Set.disjoint_iff_inter_eq_empty.mp (hDisj hij)]
    simp
  refine ⟨U,f,fun j => ⟨(hOpen j).1,(hOpen j).2,(hMass j).1,(hMass j).2⟩,hDisj,hf,hOrtho,?_⟩
  intro hFinite
  exact (Module.Finite.not_linearIndependent_of_infinite f) hOrtho.linearIndependent

run_cmd recordBoundary "NORMALIZED_ACTUAL_L2_FAMILY_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarL2HasActualInfiniteOrthonormalFamily

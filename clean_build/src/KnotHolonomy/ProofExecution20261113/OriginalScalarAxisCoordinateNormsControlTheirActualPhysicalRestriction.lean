import KnotHolonomy.ProofExecution20261113.OriginalScalarFullAxisLpPullbackUsesItsActualMeasure
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisMetricHasItsActualNormalizedCell
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet

noncomputable section
open Set Function Manifold Bundle Filter MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateNormsControlTheirActualPhysicalRestriction
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2328 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let E := Model 4;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let V := {q : P | q.val ∈ C.chart.target};
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := ((volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict U;
    ∀ Q : Set E, IsCompact Q → Q ⊆ U →
    ∃ c : ℝ, 0 < c ∧
    ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
      (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
      (∀ z ∈ U, z ∉ Q → lift z = 0) →
      (∀ z : D, z.val ∈ Q →
        ‖readZero β (φ z)‖ ≤ c * ∑ i : Fin 6,
          |lift z.val ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]|) ∧
      (MemLp (readZero β) 2 μ →
        ∀ Frow : Fin 6 → Lp ℝ 2 μc,
          (∀ i : Fin 6, (fun z : E => Frow i z) =ᵐ[μc]
            fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) →
          ENNReal.toReal (eLpNorm (readZero β) 2 (μ.restrict V)) ≤
            c * ∑ i : Fin 6, ‖Frow i‖)


open private alternate_pair_swap sum_slots_two pairSquare same_physical_energies_in_local_axes from
  KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet

local notation "E4" => Model 4

private theorem ordered_pair_abs (r : Fin 4 → Fin 4 → ℝ)
    (hSkew : ∀ i j, r j i = -r i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, |r i j|) =
      2 * ∑ k : Fin 6, |r (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)| := by
  have diag (i : Fin 4) : r i i = 0 := by linarith only [hSkew i i]
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  change _ = 2 * (|r 0 1| + |r 0 2| + |r 0 3| + |r 2 3| + |r 3 1| + |r 1 2|)
  rw [diag 0, diag 1, diag 2, diag 3, hSkew 0 1, hSkew 0 2, hSkew 0 3,
    hSkew 2 3, hSkew 3 1, hSkew 1 2]
  simp only [abs_zero, abs_neg]
  ring

private theorem coordinate_bound_in_two_axes
    (T : E4 [⋀^Fin 2]→L[ℝ] ℝ) {R : ℝ} (hR : 0 ≤ R)
    (x y : E4) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    |T ![x,y]| ≤ 32 * R ^ 2 * ∑ k : Fin 6,
      |T ![b (ASDGeometry.pairFirst k), b (ASDGeometry.pairSecond k)]| := by
  classical
  intro b
  let S := ∑ k : Fin 6, |T ![b (ASDGeometry.pairFirst k), b (ASDGeometry.pairSecond k)]|
  let r (i j : Fin 4) := T ![b i, b j]
  have hAbs : ∀ i j, |r i j| ≤ 2 * S := by
    intro i j
    rw [← ordered_pair_abs r (fun a d => alternate_pair_swap T (b a) (b d))]
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (r i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun k _ => abs_nonneg (r a k)))
        (Finset.mem_univ i))
  have hRep (v : E4) : (∑ i : Fin 4, v i • b i) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  let v : Fin 2 → E4 := ![x,y]
  let Tm := T.toContinuousMultilinearMap.toMultilinearMap
  have hScale (i j : Fin 4) :
      T (fun k => v k (![i,j] k) • b (![i,j] k)) = (x i * y j) * r i j := by
    have hArg : (fun k => v k (![i,j] k) • b (![i,j] k)) =
        (fun k => (![x i,y j] : Fin 2 → ℝ) k • (![b i,b j] : Fin 2 → E4) k) := by
      funext k
      fin_cases k <;> rfl
    rw [hArg]
    change Tm (fun k => (![x i,y j] : Fin 2 → ℝ) k • (![b i,b j] : Fin 2 → E4) k) = (x i * y j) * Tm ![b i,b j]
    have h := Tm.map_smul_univ (![x i,y j]) (![b i,b j])
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] using h
  have hExpand : T ![x,y] = ∑ i : Fin 4, ∑ j : Fin 4, (x i * y j) * r i j := by
    calc
      T ![x,y] = T (fun k => ∑ i : Fin 4, v k i • b i) :=
        congrArg T (funext fun k => (hRep (v k)).symm)
      _ = ∑ a : Fin 2 → Fin 4, T (fun k => v k (a k) • b (a k)) :=
        Tm.map_sum (fun (k : Fin 2) (i : Fin 4) => v k i • b i)
      _ = ∑ i : Fin 4, ∑ j : Fin 4, T (fun k => v k (![i,j] k) • b (![i,j] k)) :=
        sum_slots_two _
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hScale i j
  have hX (i : Fin 4) : |x i| ≤ R := (PiLp.norm_apply_le (p := 2) x i).trans hx
  have hY (j : Fin 4) : |y j| ≤ R := (PiLp.norm_apply_le (p := 2) y j).trans hy
  have hEach (i j : Fin 4) : |(x i * y j) * r i j| ≤ (R * R) * (2 * S) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hX i) (hY j) (abs_nonneg _) hR)
      (hAbs i j) (abs_nonneg _) (mul_nonneg hR hR)
  calc
    |T ![x,y]| ≤ ∑ i : Fin 4, |∑ j : Fin 4, (x i * y j) * r i j| := by
      rw [hExpand]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |(x i * y j) * r i j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (R * R) * (2 * S) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEach i j
    _ = 32 * R ^ 2 * S := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring


private theorem euclidean_norm_le_coordinate_abs_sum {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ k, |x k| := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  have hRep : (∑ k, x k • b k) = x := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc
    ‖x‖ = ‖∑ k, x k • b k‖ := congrArg norm hRep.symm
    _ ≤ ∑ k, ‖x k • b k‖ := norm_sum_le _ _
    _ = ∑ k, |x k| := Finset.sum_congr rfl fun k _ => by
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]

private theorem lp_norm_le_coordinate_abs_sum {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] {μ : Measure α}
    (f : Lp V 2 μ) (Frow : Fin 6 → Lp ℝ 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (hPoint : ∀ᵐ z ∂μ, ‖f z‖ ≤ c * ∑ k : Fin 6, |Frow k z|) :
    ‖f‖ ≤ c * ∑ k : Fin 6, ‖Frow k‖ := by
  let R (k : Fin 6) (z : α) := ‖Frow k z‖
  have hMem (k : Fin 6) : MemLp (R k) 2 μ := (Lp.memLp (Frow k)).norm
  let a (k : Fin 6) := (hMem k).toLp (R k)
  let h := ∑ k : Fin 6, a k
  have hRowNorm (k : Fin 6) : ‖a k‖ = ‖Frow k‖ := by
    rw [Lp.norm_toLp _ (hMem k), Lp.norm_def (Frow k)]
    exact congrArg ENNReal.toReal (eLpNorm_norm _ (Lp.aestronglyMeasurable (Frow k)))
  have hAll : ∀ᵐ z ∂μ, ∀ k : Fin 6, a k z = R k z :=
    Filter.eventually_all.mpr fun k => (hMem k).coeFn_toLp
  have hSum : ∀ᵐ z ∂μ, h z = ∑ k : Fin 6, |Frow k z| := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ a, hAll] with z hz hza
    rw [hz]
    exact Finset.sum_congr rfl fun k _ => hza k
  have hUpper : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖(c • h) z‖ := by
    filter_upwards [hPoint, hSum, Lp.coeFn_smul c h] with z hz hzh hScale
    rw [hScale, Pi.smul_apply, smul_eq_mul, hzh, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc (Finset.sum_nonneg fun k _ => abs_nonneg (Frow k z)))]
    exact hz
  calc
    ‖f‖ ≤ ‖c • h‖ := by
      rw [Lp.norm_def f, Lp.norm_def (c • h)]
      exact ENNReal.toReal_mono (Lp.memLp (c • h)).eLpNorm_ne_top
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable f) hUpper)
    _ = c * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    _ ≤ c * ∑ k : Fin 6, ‖a k‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
    _ = _ := congrArg (fun q : ℝ => c * q) (Finset.sum_congr rfl fun k _ => hRowNorm k)

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows

/-- The six coordinate rows control the original metric-frame L² norm on the same chart. -/
theorem the_same_original_scalar_axis_coordinate_norms_control_their_actual_physical_restriction :
    ExpectedWholeB2328.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g
  let _ : MeasurableSpace P := borel P
  intro μ E F Dref b e tensor readZero readOne hG s C U D φ j V ρ μc Q hCompact hQU
  obtain ⟨σ, _, _, _, hLocal⟩ :=
    OriginalScalarAxisMetricHasItsActualNormalizedCell.the_original_scalar_axis_metric_has_its_actual_normalized_cell S hG s
  let rows (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) (z : E) :=
    ∑ i : Fin 6, |lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]|
  let Read (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) :=
    ∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))
  have hRows (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) (z : E) : 0 ≤ rows lift z :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCells (p : Q) : ∃ (W : Set E) (k : ℝ), IsOpen W ∧ p.val ∈ W ∧ 0 < k ∧
      ∀ (z : D), z.val ∈ W → ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        Read β lift → ‖readZero β (φ z)‖ ≤ k * rows lift z := by
    obtain ⟨W, A, _, _, _, _, hW, hp, hCW, hCU, hSmooth, _, hON, _⟩ :=
      hLocal p.val (hQU p.property) 1 zero_lt_one
    obtain ⟨B, hB⟩ :=
      hCW.bddAbove_image (show ContinuousOn (fun x => ‖A x‖) (closure W) from
        hSmooth.continuousOn.norm.mono hCU)
    let R := max B 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right B 1)
    let k := 192 * R ^ 2
    have hk : 0 < k := mul_pos (by norm_num) (sq_pos_of_pos hR)
    refine ⟨W, k, hW, hp, hk, ?_⟩
    intro z hz β lift hRead
    let f (i : Fin 4) := A z.val (b i)
    have hF (i : Fin 4) : ‖f i‖ ≤ R := by
      have hOp : ‖A z.val‖ ≤ B := hB ⟨z.val, subset_closure hz, rfl⟩
      calc
        ‖f i‖ ≤ ‖A z.val‖ * ‖b i‖ := (A z.val).le_opNorm (b i)
        _ = ‖A z.val‖ := by rw [b.norm_eq_one, mul_one]
        _ ≤ R := hOp.trans (le_max_left B 1)
    have hOrtho (i l : Fin 4) : g.tensor (φ z) (j z (f i)) (j z (f l)) =
        if i = l then 1 else 0 :=
      (actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z (f i) (f l)).trans
        (hON z.val (subset_closure hz) i l)
    have hEnergy :=
      (same_physical_energies_in_local_axes g (φ z) (fun i => j z (f i)) hOrtho (β (φ z)) 0).1
    have hValue (i l : Fin 4) :
        β (φ z) ![j z (f i), j z (f l)] = lift z.val ![f i, f l] := by
      rw [hRead z ![f i,f l]]
      congr 1
      funext a
      fin_cases a <;> rfl
    let row : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i : Fin 6 =>
      lift z.val ![f (ASDGeometry.pairFirst i), f (ASDGeometry.pairSecond i)])
    have hSq : ‖readZero β (φ z)‖ ^ 2 = ‖row‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change pairSquare (fun i l => β (φ z) ![e (φ z) i,e (φ z) l]) =
        pairSquare (fun i l => lift z.val ![f i,f l])
      rw [hEnergy]
      unfold pairSquare
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => x ^ 2) (hValue _ _)
    have hEq : ‖readZero β (φ z)‖ = ‖row‖ :=
      le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.le)
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.ge)
    calc
      ‖readZero β (φ z)‖ = ‖row‖ := hEq
      _ ≤ ∑ i : Fin 6, |row i| := euclidean_norm_le_coordinate_abs_sum row
      _ ≤ ∑ _i : Fin 6, 32 * R ^ 2 * rows lift z.val := by
        apply Finset.sum_le_sum
        intro i _
        exact coordinate_bound_in_two_axes (lift z.val) hR.le _ _ (hF _) (hF _)
      _ = k * rows lift z.val := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k]
        ring
  choose W k hW hAt hk hCell using hCells
  have hCover : Q ⊆ ⋃ p : Q, W p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hAt ⟨x, hx⟩⟩
  obtain ⟨I, hI⟩ := hCompact.elim_finite_subcover W hW hCover
  let c := 1 + ∑ p ∈ I, k p
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ => (hk p).le)
  refine ⟨c, hc, ?_⟩
  intro β lift hRead hZero
  have hPhysical (z : D) (hz : z.val ∈ Q) : ‖readZero β (φ z)‖ ≤ c * rows lift z.val := by
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hI hz)
    obtain ⟨hpI, hpW⟩ := mem_iUnion.mp hp
    have hkc : k p ≤ c :=
      (Finset.single_le_sum (fun r _ => (hk r).le) hpI).trans (le_add_of_nonneg_left zero_le_one)
    exact (hCell p z hpW β lift hRead).trans (mul_le_mul_of_nonneg_right hkc (hRows lift z.val))
  refine ⟨hPhysical, ?_⟩
  intro hMem Frow hFrow
  obtain ⟨_, _, _, _, _, hChartMeasure, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality S hG s
  have hU (z : D) : z.val ∈ U := z.property.1
  have hBoundAll (z : D) : ‖readZero β (φ z)‖ ≤ c * rows lift z.val := by
    by_cases hz : z.val ∈ Q
    · exact hPhysical z hz
    · have hLiftZero := hZero z.val (hU z) hz
      have hβZero : β (φ z) = 0 := by
        ext v
        let T := actualOriginalCoverNativeFrameEquiv S hG s z
        let w : Fin 2 → E := fun i => T.symm (v i)
        have hV : (fun i => j z (w i)) = v := funext fun i => T.apply_symm_apply (v i)
        have hh := hRead z w
        rw [hLiftZero, hV] at hh
        exact hh.symm
      have hReadZero : readZero β (φ z) = 0 := by
        ext i
        change β (φ z) ![e (φ z) (ASDGeometry.pairFirst i), e (φ z) (ASDGeometry.pairSecond i)] = 0
        rw [hβZero]
        rfl
      rw [hReadZero, norm_zero]
      exact mul_nonneg hc.le (hRows lift z.val)
  let μraw := (volume : Measure E).withDensity (fun z => ENNReal.ofReal (ρ z))
  let ι : D → E := Subtype.val
  let μd := Measure.comap ι μraw
  obtain ⟨hRestrict, A, _, hNorm, hAe, _⟩ :=
    OriginalScalarFullAxisLpPullbackUsesItsActualMeasure.the_same_original_scalar_full_axis_lp_pullback_uses_its_actual_measure
      S hG s (EuclideanSpace ℝ (Fin 6))
  let f := hMem.toLp (readZero β)
  have hD : MeasurableSet D := (original_off_axis_source_isOpen G ν C).measurableSet
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hD
  have hMap : Measure.map ι μd = μc := (map_comap_subtype_coe hD μraw).trans hRestrict
  have hCoverAE {P' : E → Prop} : (∀ᵐ z ∂μc, P' z) ↔ ∀ᵐ z ∂μd, P' (ι z) := by
    rw [← hMap]
    exact hι.ae_map_iff
  have hRep : (fun q : P => f q) =ᵐ[μ.restrict V] readZero β :=
    ae_mono Measure.restrict_le_self hMem.coeFn_toLp
  have hPullRep : ∀ᵐ z ∂μd, f (φ z) = readZero β (φ z) :=
    hChartMeasure.quasiMeasurePreserving.ae hRep
  have hRowAll : ∀ᵐ z ∂μc, ∀ i : Fin 6,
      Frow i z = lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] :=
    Filter.eventually_all.mpr hFrow
  have hUpper : ∀ᵐ z ∂μc, ‖A f z‖ ≤ c * ∑ i : Fin 6, |Frow i z| := by
    apply hCoverAE.mpr
    filter_upwards [hAe f, hPullRep, hCoverAE.mp hRowAll] with z hz hβ hRow
    change ‖A f z.val‖ ≤ c * ∑ i : Fin 6, |Frow i z.val|
    rw [hz, hβ]
    have hSum : (∑ i : Fin 6, |Frow i z.val|) = rows lift z.val :=
      Finset.sum_congr rfl fun i _ => congrArg abs (hRow i)
    rw [hSum]
    exact hBoundAll z
  have hNormId : ‖A f‖ = ENNReal.toReal (eLpNorm (readZero β) 2 (μ.restrict V)) :=
    (hNorm f).trans (congrArg ENNReal.toReal (eLpNorm_congr_ae hRep))
  rw [← hNormId]
  exact lp_norm_le_coordinate_abs_sum (A f) Frow hc.le hUpper

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateNormsControlTheirActualPhysicalRestriction

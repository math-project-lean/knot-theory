import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoverJetIsItsActualCovariantPullback
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet

noncomputable section
open Set Function Manifold Bundle Filter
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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2326 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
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
    ∀ (Q : Set E), IsCompact Q → Q ⊆ U →
      ∃ c : ℝ, 0 < c ∧
      ∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
        CovariantSobolev.SmoothTensor ℝ (tensor β) →
        ContDiffOn ℝ ∞ lift U →
        (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
        ∀ z : D, z.val ∈ Q → ∀ i : Fin 6,
          let f := fun y => lift y ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)];
          |f z.val| ≤ c * ‖readZero β (φ z)‖ ∧
          ∀ k : Fin 4, |fderiv ℝ f z.val (b k)| ≤
            c * (‖readZero β (φ z)‖ + ‖readOne β (φ z)‖)


open PhysicalTangentMetric

open private pairSquare pair_entry_square_le alternate_pair_swap from
  KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet

private theorem multilinear_value_le_from_orthonormal_coefficients
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℕ}
    (e : OrthonormalBasis (Fin 4) ℝ H)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => H) ℝ)
    (v : Fin p → H) {R B : ℝ} (hR : 0 ≤ R) (hv : ∀ i, ‖v i‖ ≤ R)
    (hT : ∀ a : Fin p → Fin 4, |T (fun i => e (a i))| ≤ B) :
    |T v| ≤ (4 : ℝ) ^ p * R ^ p * B := by
  classical
  let r (i : Fin p) (k : Fin 4) := e.repr (v i) k
  have hRep (i : Fin p) : ∑ k : Fin 4, r i k • e k = v i := e.sum_repr (v i)
  have hr (i : Fin p) (k : Fin 4) : |r i k| ≤ R := by
    have h := PiLp.norm_apply_le (e.repr (v i)) k
    rw [e.repr.norm_map] at h
    exact (by simpa only [Real.norm_eq_abs, r] using h : |r i k| ≤ ‖v i‖).trans (hv i)
  have hExpand : T v = ∑ a : Fin p → Fin 4, T (fun i => r i (a i) • e (a i)) := by
    calc
      _ = T (fun i => ∑ k : Fin 4, r i k • e k) := congrArg T (funext hRep).symm
      _ = _ := T.toMultilinearMap.map_sum (fun i k => r i k • e k)
  rw [hExpand]
  calc
    _ ≤ ∑ a : Fin p → Fin 4, |T (fun i => r i (a i) • e (a i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin p → Fin 4, R ^ p * B := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hProd : (∏ i : Fin p, |r i (a i)|) ≤ R ^ p := by
        calc
          _ ≤ ∏ _i : Fin p, R :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg (r i (a i))) (fun i _ => hr i (a i))
          _ = _ := by simp
      rw [T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
      exact mul_le_mul hProd (hT a) (abs_nonneg _) (pow_nonneg hR _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The literal scalar cover coefficients and their ordinary first partials
are controlled by the actual physical value and first-jet readouts. -/
theorem the_same_original_scalar_axis_coordinate_rows_have_their_actual_physical_bounds :
    ExpectedWholeB2326.{u} := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g E F Dref b e tensor readZero readOne hG s C U D φ j Q hQ _hQU
  let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let Γ := originalCoverChristoffelLinear gc
  obtain ⟨M, hM, hMetricBound⟩ := original_cover_metric_coordinates_bounded_on_compact gc Q hQ
  have hΓSmooth (a d : E) : ContDiff ℝ ∞ (fun x => Γ x a d) := by
    change ContDiff ℝ ∞ (fun x => originalCoverChristoffelLinear gc x a d)
    simpa only [original_cover_christoffel_linear_value] using original_cover_christoffel_smooth gc a d
  have hΓBounds (ij : Fin 4 × Fin 4) :
      ∃ l : ℝ, ∀ x ∈ Q, ‖Γ x (b ij.1) (b ij.2)‖ ≤ l := by
    obtain ⟨l, hl⟩ := hQ.bddAbove_image ((hΓSmooth (b ij.1) (b ij.2)).continuous.norm.continuousOn)
    exact ⟨l, fun x hx => hl ⟨x, hx, rfl⟩⟩
  choose l hl using hΓBounds
  let L := 1 + ∑ ij : Fin 4 × Fin 4, |l ij|
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hLPos : 0 ≤ L := zero_le_one.trans hL
  have hΓLe (x : E) (hx : x ∈ Q) (i k : Fin 4) : ‖Γ x (b i) (b k)‖ ≤ L := by
    calc
      _ ≤ l (i, k) := hl (i, k) x hx
      _ ≤ |l (i, k)| := le_abs_self _
      _ ≤ ∑ ij : Fin 4 × Fin 4, |l ij| :=
        Finset.single_le_sum (fun ij _ => abs_nonneg (l ij)) (Finset.mem_univ (i, k))
      _ ≤ L := by dsimp only [L]; exact le_add_of_nonneg_left zero_le_one
  have hBasisLe (i : Fin 4) : ‖b i‖ ≤ L := (b.orthonormal.norm_eq_one i).le.trans hL
  let R := M * L
  have hR : 0 < R := mul_pos hM (lt_of_lt_of_le zero_lt_one hL)
  let physical (z : D) (v : E) := (PhysicalTangent.toNative g (φ z)).symm (j z v)
  have hPhysical (z : D) (hz : z.val ∈ Q) (v : E) (hv : ‖v‖ ≤ L) :
      ‖physical z v‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
    rw [PhysicalTangent.norm_sq_eq_g]
    change g.tensor (φ z) (j z v) (j z v) ≤ R ^ 2
    calc
      _ = gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) :=
        actual_raw_original_metric_is_same_bundled_cover_pullback S hG s z v v
      _ ≤ M ^ 2 * ‖v‖ ^ 2 := hMetricBound z.val hz v
      _ ≤ R ^ 2 := by
        dsimp only [R]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hLPos).mpr hv) (sq_nonneg M)
  let c := 64 * R ^ 2 + 64 * R ^ 3
  refine ⟨c, by dsimp only [c]; positivity, ?_⟩
  intro β lift hSmooth hLift hRead z hz i f
  obtain ⟨_, hLC, _⟩ :=
    OriginalScalarAxisCoverJetIsItsActualCovariantPullback.the_same_original_scalar_axis_cover_jet_is_its_actual_covariant_pullback
      S hG s β lift hSmooth hLift hRead
  let q := φ z
  let J : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace (𝓡 4) q) ℝ :=
    FirstCovariantTensor.firstTensor ℝ g Dref (tensor β) hSmooth q
  have hJ : ⇑J = CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q :=
    FirstCovariantTensor.firstTensor_full_value ℝ g Dref (tensor β) hSmooth q
  let H := PhysicalTangent g q
  let eH := CFCMetricReadout.originalMetricONB g q
  have hFrame (k : Fin 4) : (eH k).val = e q k := by
    have h := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) k
    change PhysicalTangent.toNative g q ((CFCMetricReadout.originalMetricONB g q) k) = e q k
    rw [h, LinearEquiv.apply_symm_apply]
  let T₂ := PhysicalTangent.physicalTensor g q (β q).toContinuousMultilinearMap
  let T₃ := PhysicalTangent.physicalTensor g q J
  have hT₂ (v : Fin 2 → H) : T₂ v = β q ![(v 0).val, (v 1).val] := by
    rw [show T₂ v = β q (fun k => (v k).val) from rfl]
    apply congrArg (β q)
    funext k
    fin_cases k <;> rfl
  have hT₃ (v : Fin 3 → H) : T₃ v = J ![(v 0).val, (v 1).val, (v 2).val] := by
    rw [show T₃ v = J (fun k => (v k).val) from rfl]
    apply congrArg J
    funext k
    fin_cases k <;> rfl
  have hSquare : pairSquare (fun a d => β q ![e q a, e q d]) = ‖readZero β q‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rfl
  have hPairCoef (a : Fin 2 → Fin 4) :
      |T₂ (fun k => eH (a k))| ≤ 2 * ‖readZero β q‖ := by
    rw [hT₂, hFrame, hFrame]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have h := pair_entry_square_le (fun a d => β q ![e q a, e q d])
      (fun a d => alternate_pair_swap (β q) (e q a) (e q d)) (a 0) (a 1)
    rw [hSquare] at h
    exact h.trans (by nlinarith only [sq_nonneg ‖readZero β q‖])
  have hJetCoef (a : Fin 3 → Fin 4) :
      |T₃ (fun k => eH (a k))| ≤ ‖readOne β q‖ := by
    rw [hT₃, hFrame, hFrame, hFrame, hJ]
    change |readOne β q (a 0, a 1, a 2)| ≤ ‖readOne β q‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (readOne β q) (a 0, a 1, a 2)
  have hPairBound (v w : E) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) :
      |lift z.val ![v,w]| ≤ 32 * R ^ 2 * ‖readZero β q‖ := by
    have hVect (a : Fin 2) : ‖(![physical z v, physical z w] : Fin 2 → H) a‖ ≤ R := by
      fin_cases a
      · exact hPhysical z hz v hv
      · exact hPhysical z hz w hw
    have h := multilinear_value_le_from_orthonormal_coefficients eH T₂ _ hR.le hVect hPairCoef
    rw [hT₂] at h
    change |β q ![j z v, j z w]| ≤ _ at h
    have hPair : lift z.val ![v,w] = β q ![j z v, j z w] := by
      rw [hRead z]
      apply congrArg (β q)
      funext a
      fin_cases a <;> rfl
    rw [hPair]
    calc
      _ ≤ 4 ^ (2 : ℕ) * R ^ (2 : ℕ) * (2 * ‖readZero β q‖) := h
      _ = _ := by ring
  have hJetBound (u v w : E) (hu : ‖u‖ ≤ L) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ L) :
      |J ![j z u, j z v, j z w]| ≤ 64 * R ^ 3 * ‖readOne β q‖ := by
    have hVect (a : Fin 3) : ‖(![physical z u, physical z v, physical z w] : Fin 3 → H) a‖ ≤ R := by
      fin_cases a
      · exact hPhysical z hz u hu
      · exact hPhysical z hz v hv
      · exact hPhysical z hz w hw
    have h := multilinear_value_le_from_orthonormal_coefficients eH T₃ _ hR.le hVect hJetCoef
    rw [hT₃] at h
    change |J ![j z u, j z v, j z w]| ≤ _ at h
    norm_num at h
    exact h
  let a := ASDGeometry.pairFirst i
  let d := ASDGeometry.pairSecond i
  let v := b a
  let w := b d
  have hZeroConst : 32 * R ^ 2 ≤ c := by
    dsimp only [c]
    nlinarith only [sq_nonneg R, pow_nonneg hR.le 3]
  have hZeroConst' : 64 * R ^ 2 ≤ c := le_add_of_nonneg_right (by positivity)
  have hOneConst : 64 * R ^ 3 ≤ c := le_add_of_nonneg_left (by positivity)
  refine ⟨(hPairBound v w (hBasisLe a) (hBasisLe d)).trans
    (mul_le_mul_of_nonneg_right hZeroConst (norm_nonneg _)), ?_⟩
  intro k
  let u := b k
  let g₁ := Γ z.val u v
  let g₂ := Γ z.val u w
  have hDerivative : fderiv ℝ f z.val u =
      J ![j z u, j z v, j z w] + lift z.val ![g₁,w] + lift z.val ![v,g₂] := by
    rw [hJ]
    have h := hLC z u v w
    change CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![j z u, j z v, j z w] =
      fderiv ℝ f z.val u - lift z.val ![g₁,w] - lift z.val ![v,g₂] at h
    linarith only [h]
  rw [show fderiv ℝ f z.val (b k) = _ from hDerivative]
  calc
    _ ≤ |J ![j z u, j z v, j z w]| + |lift z.val ![g₁,w]| + |lift z.val ![v,g₂]| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ 64 * R ^ 3 * ‖readOne β q‖ + 32 * R ^ 2 * ‖readZero β q‖ +
          32 * R ^ 2 * ‖readZero β q‖ :=
      add_le_add
        (add_le_add (hJetBound u v w (hBasisLe k) (hBasisLe a) (hBasisLe d))
          (hPairBound g₁ w (hΓLe z.val hz k a) (hBasisLe d)))
        (hPairBound v g₂ (hBasisLe a) (hΓLe z.val hz k d))
    _ = 64 * R ^ 2 * ‖readZero β q‖ + 64 * R ^ 3 * ‖readOne β q‖ := by ring
    _ ≤ c * ‖readZero β q‖ + c * ‖readOne β q‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hZeroConst' (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hOneConst (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateRowsHaveTheirActualPhysicalBounds

import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCellHasItsActualCodifferentialDefect
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoverJetIsItsActualCovariantPullback
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000


namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisPhysicalCellsControlTheirActualFirstJet
universe u

def ExpectedWholeB2309 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ : D → P := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let Γ₀ := originalCoverChristoffelLinear gc;
    let tan := fun (x v : E) => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
    let h := fun (x v w : E) => gc.tensor x (tan x v) (tan x w);
    ∃ σ : E → ℝ,
      ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, σ x = 1 ∨ σ x = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
          then (1 : ℝ) else -1) ∧
      ∀ (x₀ : E), x₀ ∈ U →
        let ε : ℝ := 1 / 64;
        ∃ (W : Set E) (A : E → E →L[ℝ] E) (A₀ : E ≃L[ℝ] E) (lo hi L : ℝ),
          let f := fun (i : Fin 4) (x : E) => A x (b i);
          let Γ := fun (i j k : Fin 4) (x : E) =>
            h x (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x);
          let z := fun y : E => x₀ + A₀ y;
          let V := z ⁻¹' W;
          let B := fun y : E => A₀.symm.toContinuousLinearMap.comp (A (z y));
          IsOpen W ∧ x₀ ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
          ContDiffOn ℝ ∞ A U ∧ A₀.toContinuousLinearMap = A x₀ ∧
          (∀ x ∈ closure W, ∀ i j : Fin 4, h x (f i x) (f j x) = if i = j then 1 else 0) ∧
          (∀ x ∈ closure W, 0 < σ x * LinearMap.det (A x).toLinearMap) ∧
          (∀ y ∈ V, ‖B y - ContinuousLinearMap.id ℝ E‖ < ε) ∧
          0 < lo ∧ lo ≤ hi ∧ 0 ≤ L ∧
          (∀ x ∈ closure W, lo ≤ ρ x ∧ ρ x ≤ hi) ∧
          (∀ x ∈ closure W, ∀ i j k : Fin 4, |Γ i j k x| ≤ L) ∧
          (∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
            ContDiffOn ℝ ∞ lift U →
            (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
            (∀ q : P, ASDGeometry.hodgeAt G S.metricData.metric q (β q) = β q) →
            ∀ x ∈ W, ∀ i : Fin 6,
              lift x ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x] =
                lift x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]) ∧
          let Dref := KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative
            (M := P) (𝓡 4) ℝ;
          (∀ (β : F) (lift : E → (E [⋀^Fin 2]→L[ℝ] ℝ)),
            let tensor := fun q => (β q).toContinuousMultilinearMap;
            CovariantSobolev.SmoothTensor ℝ tensor →
            ContDiffOn ℝ ∞ lift U →
            (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
            ∀ (z : D) (u v w : E),
              CovariantSobolev.jetAt ℝ S.metricData.metric Dref tensor 1 (φ z)
                ![j z u,j z v,j z w] =
                fderiv ℝ (fun y => lift y ![v,w]) z.val u -
                  lift z.val ![Γ₀ z.val u v,w] - lift z.val ![v,Γ₀ z.val u w]) ∧
          ∃ c : ℝ, 0 < c ∧
          ∀ (α : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) (Q : Set E),
            ContDiffOn ℝ ∞ α U → IsCompact Q → Q ⊆ W →
            (∀ x ∈ U, x ∉ Q → α x = 0) →
            (∀ x ∈ W, ∀ i : Fin 6,
              α x ![f (ASDGeometry.pairFirst i) x, f (ASDGeometry.pairSecond i) x] =
                α x ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) x,
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) x]) →
            let row := fun (x u v w : E) =>
              fderiv ℝ (fun y => α y ![v,w]) x u -
                α x ![Γ₀ x u v,w] - α x ![v,Γ₀ x u w];
            let form := fun (i j : Fin 4) (y : E) => if z y ∈ U then
              α (z y) ![f i (z y),f j (z y)] else 0;
            let Df := fun y : E => (WithLp.toLp 2 (fun i : Fin 4 => if z y ∈ U then
              -(∑ j : Fin 4, row (z y) (f j (z y)) (f j (z y)) (f i (z y))) else 0) : E);
            (∀ i j, ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
              tsupport (form i j) ⊆ V) ∧
            (∀ y i j, form j i y = -form i j y) ∧
            (∀ (y : E) (i : Fin 6),
              form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) y =
                form (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
                  (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) y) ∧
            ContDiff ℝ ∞ Df ∧ HasCompactSupport Df ∧ tsupport Df ⊆ V ∧
            (∀ y ∈ V, ∀ i j k : Fin 4,
              row (z y) (f i (z y)) (f j (z y)) (f k (z y)) =
                fderiv ℝ (form j k) y (B y (b i)) -
                  ∑ l : Fin 4,
                    (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y)) ∧
            let part := fun (i : Fin 4) (y : E) =>
              -(∑ j : Fin 4, fderiv ℝ (form j i) y (b j));
            let formSquare := fun y : E => ∑ k : Fin 6,
              (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) y) ^ 2;
            let jetSquare := fun y : E => ∑ j : Fin 4, ∑ k : Fin 6,
              (fderiv ℝ
                (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) y (b j)) ^ 2;
            (∀ y : E, (∑ i : Fin 4, (Df y i - part i y) ^ 2) ≤
              (128 * ε ^ 2) * jetSquare y + (2048 * L ^ 2) * formSquare y) ∧
            let μc := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (ρ x));
            let actualForm := fun x : E => if x ∈ U then ∑ k : Fin 6,
              (α x ![f (ASDGeometry.pairFirst k) x,f (ASDGeometry.pairSecond k) x]) ^ 2 else 0;
            let actualJet := fun x : E => if x ∈ U then ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
              (row x (f i x) (f j x) (f k x)) ^ 2 else 0;
            let actualDelta := fun x : E => if x ∈ U then
              ∑ i : Fin 4, (-(∑ j : Fin 4, row x (f j x) (f j x) (f i x))) ^ 2 else 0;
            Integrable actualForm μc ∧ Integrable actualJet μc ∧ Integrable actualDelta μc ∧
              (∫ x, actualJet x ∂μc) ≤ c * ((∫ x, actualDelta x ∂μc) + ∫ x, actualForm x ∂μc)


open OriginalScalarSelfDualMetricChartAbsorbsItsActualFirstJetDefect
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open scoped Matrix.Norms.Elementwise

private abbrev E4 := Model 4
private abbrev Idx := Fin 4

-- The same finite ordered-slot estimate as in the physical regular cell. It
-- depends only on the signed pairs, direction norms and two correction sums.
private def pairSquare (f : Idx → Idx → ℝ) : ℝ :=
  ∑ k : Fin 6, (f (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) ^ 2

private def orderedSquare (f : Idx → Idx → Idx → ℝ) : ℝ :=
  ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, (f i j k) ^ 2

private theorem pairSquare_nonneg (f : Idx → Idx → ℝ) : 0 ≤ pairSquare f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ordered_pair_square (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j) :
    (∑ i : Idx, ∑ j : Idx, (f i j) ^ 2) = 2 * pairSquare f := by
  have diag (i : Idx) : f i i = 0 := by linarith only [skew i i]
  simp only [pairSquare, Fin.sum_univ_six, Fin.sum_univ_four]
  change _ = 2 * (f 0 1 ^ 2 + f 0 2 ^ 2 + f 0 3 ^ 2 + f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2)
  rw [diag 0, diag 1, diag 2, diag 3, skew 0 1, skew 0 2, skew 0 3, skew 2 3,
    skew 3 1, skew 1 2]
  ring

private theorem pair_entry_square_le (f : Idx → Idx → ℝ)
    (skew : ∀ i j, f j i = -f i j) (i j : Idx) : (f i j)^2 ≤ 2 * pairSquare f := by
  rw [← ordered_pair_square f skew]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg (f i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun k _ => sq_nonneg (f l k)))
      (Finset.mem_univ i))

private theorem directional_square_le (D : E4 →L[ℝ] ℝ) {v : E4} (hv : ‖v‖ ≤ 2) :
    (D v)^2 ≤ 4 * ∑ i : Idx, (D (EuclideanSpace.basisFun (Fin 4) ℝ i))^2 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hRep : (∑ i : Idx, v i • b i) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  have hExpand : D v = ∑ i : Idx, v i * D (b i) := by
    calc
      D v = D (∑ i : Idx, v i • b i) := congrArg D hRep.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hNorm : (∑ i : Idx, (v i)^2) ≤ 4 := by
    rw [← EuclideanSpace.real_norm_sq_eq v]
    nlinarith only [hv, norm_nonneg v]
  rw [hExpand]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i) (fun i => D (b i))).trans
    (mul_le_mul_of_nonneg_right hNorm (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem correction_square_le (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j)
    (r s : Idx → Idx) (Γ : Idx → ℝ) {L : ℝ} (_hL : 0 ≤ L)
    (hΓ : ∀ k, |Γ k| ≤ L) :
    (∑ k : Idx, Γ k * f (r k) (s k))^2 ≤ 32 * L^2 * pairSquare f := by
  have hBound (k : Idx) : (Γ k)^2 ≤ L^2 := by
    rw [← sq_abs (Γ k)]
    nlinarith only [hΓ k, abs_nonneg (Γ k), _hL]
  calc
    _ ≤ (∑ k : Idx, (Γ k)^2) * ∑ k : Idx, (f (r k) (s k))^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Γ (fun k => f (r k) (s k))
    _ ≤ (4 * L^2) * (4 * (2 * pairSquare f)) := by
      apply mul_le_mul
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset Idx))
          (fun k _ => hBound k)
      · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset Idx))
          (fun k _ => pair_entry_square_le f skew (r k) (s k))
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity
    _ = _ := by ring

private theorem normalized_ordered_jet_bound
    (f : Idx → Idx → ℝ) (skew : ∀ i j, f j i = -f i j)
    (partials : Idx → Idx → E4 →L[ℝ] ℝ)
    (dskew : ∀ (v : E4) i j, partials j i v = -partials i j v)
    (v : Idx → E4) (hv : ∀ i, ‖v i‖ ≤ 2)
    (Γ : Idx → Idx → Idx → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hΓ : ∀ i j k, |Γ i j k| ≤ L) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    orderedSquare (fun i j k => partials j k (v i) -
      (∑ l : Idx, Γ i j l * f l k) - (∑ l : Idx, Γ i k l * f j l)) ≤
      1536 * (∑ d : Idx, pairSquare (fun j k => partials j k (b d))) +
        12288 * L^2 * pairSquare f := by
  intro b
  let J : ℝ := ∑ d : Idx, pairSquare (fun j k => partials j k (b d))
  have hDerivative (i j k : Idx) : (partials j k (v i))^2 ≤ 8 * J := by
    have hPoint (d : Idx) : (partials j k (b d))^2 ≤
        2 * pairSquare (fun a c => partials a c (b d)) :=
      pair_entry_square_le _ (dskew (b d)) j k
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset Idx)) (fun d _ => hPoint d)
    rw [← Finset.mul_sum] at hSum
    have hDirectional := directional_square_le (partials j k) (hv i)
    change (partials j k (v i))^2 ≤ 4 * (∑ d : Idx, (partials j k (b d))^2) at hDirectional
    dsimp only [J]
    linarith only [hSum, hDirectional]
  have each (i j k : Idx) :
      (partials j k (v i) - (∑ l : Idx, Γ i j l * f l k) -
        (∑ l : Idx, Γ i k l * f j l))^2 ≤ 24 * J + 192 * L^2 * pairSquare f := by
    let a := partials j k (v i)
    let r := ∑ l : Idx, Γ i j l * f l k
    let s := ∑ l : Idx, Γ i k l * f j l
    have ha : a^2 ≤ 8 * J := hDerivative i j k
    have hr : r^2 ≤ 32 * L^2 * pairSquare f :=
      correction_square_le f skew id (fun _ => k) (Γ i j) hL (hΓ i j)
    have hs : s^2 ≤ 32 * L^2 * pairSquare f :=
      correction_square_le f skew (fun _ => j) id (Γ i k) hL (hΓ i k)
    change (a - r - s)^2 ≤ _
    nlinarith only [ha, hr, hs, sq_nonneg (a + r), sq_nonneg (a + s), sq_nonneg (r - s)]
  calc
    _ ≤ ∑ _ : Idx, ∑ _ : Idx, ∑ _ : Idx, (24 * J + 192 * L^2 * pairSquare f) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => each i j k)))
    _ = _ := by simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


private theorem integral_le_scaled_sum {μ : Measure E4} {f g h : E4 → ℝ}
    (a b : ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hBound : ∀ᵐ x ∂μ, f x ≤ a * g x + b * h x) :
    (∫ x, f x ∂μ) ≤ a * (∫ x, g x ∂μ) + b * (∫ x, h x ∂μ) := by
  have hg' : Integrable (fun x => a * g x) μ := hg.const_mul a
  have hh' : Integrable (fun x => b * h x) μ := hh.const_mul b
  have hAdd : Integrable (fun x => a * g x + b * h x) μ := hg'.add hh'
  calc
    _ ≤ ∫ x, (a * g x + b * h x) ∂μ := integral_mono_ae hf hAdd hBound
    _ = _ := by rw [integral_add hg' hh', integral_const_mul, integral_const_mul]

private theorem combine_cell_energy (K C L A D F : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hAbs : A ≤ K * (D + C * F)) :
    1536 * A + (12288 * L^2) * F ≤
      (1536 * K + (1536 * K * C + 12288 * L^2) + 1) * (D + F) := by
  let p : ℝ := 1536 * K
  let q : ℝ := 1536 * K * C + 12288 * L^2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  change _ ≤ (p + q + 1) * (D + F)
  calc
    _ ≤ 1536 * (K * (D + C * F)) + (12288 * L^2) * F :=
      add_le_add (mul_le_mul_of_nonneg_left hAbs (show (0 : ℝ) ≤ 1536 by norm_num)) le_rfl
    _ = p * D + q * F := by dsimp [p,q]; ring
    _ ≤ (p + q + 1) * D + (p + q + 1) * F := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hq]) hD)
        (mul_le_mul_of_nonneg_right (by linarith only [hp]) hF)
    _ = _ := by ring

/-- Reparametrize the full physical density, including its original affine Jacobian. -/
private theorem integral_in_the_actual_affine_cover
    (x₀ : E4) (A₀ : E4 ≃L[ℝ] E4) (ρ f : E4 → ℝ)
    (hρ : Measurable ρ) (hρNonneg : ∀ x, 0 ≤ ρ x)
    (hf : Measurable (fun y => f (x₀ + A₀ y)))
    (hWeighted : Integrable (fun y : E4 => ρ (x₀ + A₀ y) * f (x₀ + A₀ y))
      (volume : Measure E4)) :
    let μc := (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (ρ x))
    let jac := |LinearMap.det A₀.toLinearEquiv.toLinearMap|
    Integrable f μc ∧ (∫ x, f x ∂μc) =
      jac * ∫ y, ρ (x₀ + A₀ y) * f (x₀ + A₀ y) := by
  intro μc jac
  let a := actualAffineCoordinateEquiv x₀ A₀
  let w (y : E4) := jac * ρ (a y)
  let μa := (volume : Measure E4).withDensity (fun y => ENNReal.ofReal (w y))
  have hjac : 0 ≤ jac := abs_nonneg _
  have hw : Measurable w := measurable_const.mul (hρ.comp a.continuous.measurable)
  have hwNonneg (y : E4) : 0 ≤ w y := mul_nonneg hjac (hρNonneg (a y))
  have hMap : Measure.map a μa = μc := by
    have h := same_affine_coordinate_pushes_its_actual_restricted_density
      x₀ A₀ (univ : Set E4) (fun x => ENNReal.ofReal (ρ x))
    change Measure.map a ((volume.restrict univ).withDensity
      (fun y => ENNReal.ofReal jac * ENNReal.ofReal (ρ (a y)))) =
      (volume.restrict (a '' univ)).withDensity _ at h
    have hImage : a '' (univ : Set E4) = univ := Set.image_univ_of_surjective a.surjective
    simpa only [μa, μc, w, hImage, Measure.restrict_univ, ENNReal.ofReal_mul hjac] using h
  have hfNative : Measurable f := by
    have hf' : Measurable (fun y : E4 => f (a y)) := hf
    have h := hf'.comp a.symm.continuous.measurable
    have hEq : (fun y : E4 => f (a y)) ∘ a.symm = f :=
      funext fun x => congrArg f (a.apply_symm_apply x)
    exact hEq ▸ h
  have hwFinite : ∀ᵐ y ∂(volume : Measure E4), ENNReal.ofReal (w y) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hInt : Integrable (fun y => f (a y)) μa := by
    apply (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hwFinite).2
    have hWeighted' : Integrable (fun y : E4 => ρ (a y) * f (a y)) (volume : Measure E4) :=
      hWeighted
    simpa only [ENNReal.toReal_ofReal (hwNonneg _), smul_eq_mul, w, mul_assoc] using
      hWeighted'.const_mul jac
  refine ⟨?_, ?_⟩
  · rw [← hMap]
    exact (integrable_map_measure hfNative.aestronglyMeasurable
      a.continuous.measurable.aemeasurable).2 hInt
  · calc
      (∫ x, f x ∂μc) = ∫ y, f (a y) ∂μa := by
        rw [← hMap, integral_map a.continuous.measurable.aemeasurable hfNative.aestronglyMeasurable]
      _ = ∫ y, w y * f (a y) := by
        rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hwFinite]
        simp only [ENNReal.toReal_ofReal (hwNonneg _), smul_eq_mul]
      _ = _ := by simp only [w, mul_assoc, integral_const_mul]; rfl

set_option linter.style.haveILetI false in
/-- The actual full-axis moving frame controls every ordered native first-jet slot. -/
theorem the_original_scalar_axis_physical_cells_control_their_actual_first_jet :
    ExpectedWholeB2309.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E b F hG s C U D φ j ρ gc Γ₀ tan h
  obtain ⟨σ, hσSmooth, hσUnit, hσRead, hCells⟩ := OriginalScalarAxisCellHasItsActualCodifferentialDefect.the_original_scalar_axis_cell_has_its_actual_codifferential_defect S hG s
  refine ⟨σ, hσSmooth, hσUnit, hσRead, ?_⟩
  intro x₀ hx₀ ε
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨W, A, A₀, lo, hi, L, hW, hxW, hCompact, hClU, hASmooth, hA₀,
    hOrtho, hOrient, hNear, hlo, hlohi, hL, hρBound, hΓBound, hSelfDualRead, hCore⟩ :=
    hCells x₀ hx₀ ε hε
  refine ⟨W, A, A₀, lo, hi, L, ?_⟩
  intro f Γ z V B
  refine ⟨hW, hxW, hCompact, hClU, hASmooth, hA₀, hOrtho, hOrient, hNear, hlo, hlohi, hL,
    hρBound, hΓBound, hSelfDualRead, ?_⟩
  intro Dref
  let η := 128 * ε ^ 2
  let Cdef := 2048 * L ^ 2
  let Kabs := 4 * hi / (lo * (1 - 4 * η))
  let c := 1536 * Kabs + (1536 * Kabs * Cdef + 12288 * L ^ 2) + 1
  have hη : 0 ≤ η := by positivity
  have hηSmall : 4 * η < 1 := by norm_num [η, ε]
  have hCdef : 0 ≤ Cdef := by positivity
  have hKabs : 0 ≤ Kabs := by
    have hgap : 0 < 1 - 4 * η := sub_pos.mpr hηSmall
    exact div_nonneg (mul_nonneg (by norm_num) (hlo.trans_le hlohi).le)
      (mul_nonneg hlo.le hgap.le)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨?_, c, hc, ?_⟩
  · intro β lift tensor hβ hLift hRead
    exact (OriginalScalarAxisCoverJetIsItsActualCovariantPullback.the_same_original_scalar_axis_cover_jet_is_its_actual_covariant_pullback
      S hG s β lift hβ hLift hRead).2.1
  intro α Q hα hQ hQW hSupport hSelf row form Df
  obtain ⟨hForm, hSkew, hFormSelf, hDSmooth, hDCompact, hDInside, hOrdered, hDefect⟩ :=
    hCore α Q hα hQ hQW hSupport hSelf
  refine ⟨hForm, hSkew, hFormSelf, hDSmooth, hDCompact, hDInside, hOrdered, ?_⟩
  intro part formSquare jetSquare
  refine ⟨hDefect, ?_⟩
  intro μc actualForm actualJet actualDelta
  let a := actualAffineCoordinateEquiv x₀ A₀
  have hZ : Continuous z := a.continuous
  have hV : IsOpen V := hW.preimage hZ
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hInU (y : E) (hy : y ∈ V) : z y ∈ U := hClU (subset_closure hy)
  have hρSmooth : ContDiff ℝ ∞ ρ :=
    actual_normalized_cover_density_smooth ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  have hρPos (x : E) : 0 ≤ ρ x :=
    (actual_normalized_cover_density_pos ν hG.metric.1 (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) x).le
  let ρN := V.piecewise (fun y => ρ (z y)) (fun _ => lo)
  have hρNMeas : Measurable ρN :=
    (hρSmooth.continuous.comp hZ).measurable.piecewise hV.measurableSet measurable_const
  have hρN (y : E) : lo ≤ ρN y ∧ ρN y ≤ hi := by
    by_cases hy : y ∈ V
    · rw [show ρN y = ρ (z y) from V.piecewise_eq_of_mem _ _ hy]
      exact hρBound (z y) (subset_closure hy)
    · rw [show ρN y = lo from V.piecewise_eq_of_notMem _ _ hy]
      exact ⟨le_rfl, hlohi⟩
  have hWeightNonneg (y : E) : 0 ≤ ρN y := hlo.le.trans (hρN y).1
  have hDMem : MemLp Df 2 volume := hDSmooth.continuous.memLp_of_hasCompactSupport hDCompact
  obtain ⟨hjWeighted, hdWeighted, hfWeighted, _, _, hEstimate⟩ :=
    the_original_scalar_self_dual_metric_chart_absorbs_its_actual_first_jet_defect
      form Df ρN lo hi η Cdef (fun i j => (hForm i j).1) (fun i j => (hForm i j).2.1)
      hSkew hFormSelf hDMem hρNMeas.aemeasurable hlo hlohi hη hηSmall hCdef
      (Filter.Eventually.of_forall hρN) (Filter.Eventually.of_forall hDefect)
  let pJ (y : E) := actualJet (z y)
  let pD (y : E) := actualDelta (z y)
  let pF (y : E) := actualForm (z y)
  let flatD (y : E) := ‖Df y‖ ^ 2
  have hFormPull (y : E) : pF y = formSquare y := by
    by_cases hzy : z y ∈ U <;> simp [pF, actualForm, formSquare, form, hzy]
  have hDPull (y : E) : pD y = flatD y := by
    dsimp only [pD, flatD]
    rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hzy : z y ∈ U <;> simp [actualDelta, Df, hzy]
  have hRowZero (x : E) (hx : x ∈ U) (hxQ : x ∉ Q) (u v w : E) :
      row x u v w = 0 := by
    have hNear : (fun y => α y ![v,w]) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx, hQ.isClosed.isOpen_compl.mem_nhds hxQ] with y hyU hyQ
      rw [hSupport y hyU hyQ]
      rfl
    dsimp only [row]
    rw [hNear.fderiv_eq, fderiv_const_apply, hSupport x hx hxQ]
    simp
  have hPJetZero (y : E) (hy : y ∉ V) : pJ y = 0 := by
    by_cases hzy : z y ∈ U
    · have hzQ : z y ∉ Q := fun hq => hy (hQW hq)
      simp [pJ, actualJet, hzy, hRowZero (z y) hzy hzQ]
    · simp only [pJ, actualJet, ite_eq_right hzy]
  have hPFormZero (y : E) (hy : y ∉ V) : pF y = 0 := by
    rw [hFormPull]
    have hf (i j : Fin 4) : form i j y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy' => hy ((hForm i j).2.2 hy'))
    simp [formSquare, hf]
  have hPDeltaZero (y : E) (hy : y ∉ V) : pD y = 0 := by
    rw [hDPull]
    have hd : Df y = 0 := image_eq_zero_of_notMem_tsupport (fun hy' => hy (hDInside hy'))
    simp [flatD, hd]
  have hJetSquareZero (y : E) (hy : y ∉ V) : jetSquare y = 0 := by
    have hd (i j : Fin 4) : fderiv ℝ (form i j) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hy' => hy ((hForm i j).2.2 (tsupport_fderiv_subset ℝ hy')))
    simp [jetSquare, hd]
  have hF (i : Fin 4) : ContDiffOn ℝ ∞ (f i) U :=
    (ContinuousLinearMap.apply ℝ E (b i)).contDiff.comp_contDiffOn hASmooth
  have hΓ (i j k : Fin 4) : ContDiffOn ℝ ∞ (Γ i j k) U := by
    have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (f j) x (f i x)) U :=
      ((hF j).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply (hF i)
    have hc : ContDiffOn ℝ ∞ (fun x => Γ₀ x (f i x) (f j x)) U :=
      (((original_cover_christoffel_linear_smooth gc).contDiffOn).clm_apply (hF i)).clm_apply (hF j)
    change ContDiffOn ℝ ∞ (fun x => h x
      (fderiv ℝ (f j) x (f i x) + Γ₀ x (f i x) (f j x)) (f k x)) U
    simp_rw [show ∀ x v w, h x v w = originalCoverMetricLinear gc x v w from
      fun x v w => (original_cover_metric_linear_value gc x v w).symm]
    exact (((original_cover_metric_linear_smooth gc).contDiffOn).clm_apply (hd.add hc)).clm_apply (hF k)
  let hCLM := (ContinuousLinearMap.compL ℝ E E E) A₀.symm.toContinuousLinearMap
  have hB : ContinuousOn B V :=
    hCLM.continuous.comp_continuousOn (hASmooth.continuousOn.comp hZ.continuousOn hInU)
  let affRow (i j k : Fin 4) (y : E) :=
    fderiv ℝ (form j k) y (B y (b i)) - ∑ l : Fin 4,
      (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y)
  let jAux (y : E) := orderedSquare (fun i j k => affRow i j k y)
  have hRowValue (y : E) (hy : y ∈ V) (i j k : Fin 4) :
      row (z y) (f i (z y)) (f j (z y)) (f k (z y)) = affRow i j k y :=
    hOrdered y hy i j k
  have hAffRowCont (i j k : Fin 4) : ContinuousOn (affRow i j k) V := by
    have hDirection := (ContinuousLinearMap.apply ℝ E (b i)).continuous.comp_continuousOn hB
    have hDiff := (((hForm j k).1.fderiv_right (m := ∞) (by simp)).continuous.continuousOn).clm_apply hDirection
    apply hDiff.sub
    apply continuousOn_finsetSum
    intro l _
    exact (((hΓ i j l).continuousOn.comp hZ.continuousOn hInU).mul (hForm l k).1.continuous.continuousOn).add
      (((hΓ i k l).continuousOn.comp hZ.continuousOn hInU).mul (hForm j l).1.continuous.continuousOn)
  have hJAux : ContinuousOn jAux V := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro k _
    exact (hAffRowCont i j k).pow 2
  have hpJIdent : pJ = V.piecewise jAux (fun _ => 0) := by
    funext y
    by_cases hy : y ∈ V
    · rw [V.piecewise_eq_of_mem jAux _ hy]
      change (if z y ∈ U then orderedSquare (fun i j k =>
        row (z y) (f i (z y)) (f j (z y)) (f k (z y))) else 0) = jAux y
      rw [ite_eq_left (hInU y hy)]
      apply congrArg orderedSquare
      funext i j k
      exact hRowValue y hy i j k
    · rw [V.piecewise_eq_of_notMem jAux _ hy]
      exact hPJetZero y hy
  have hpJMeas : Measurable pJ :=
    hpJIdent.symm ▸ ContinuousOn.measurable_piecewise hJAux continuousOn_const hV.measurableSet
  have hpFMeas : Measurable pF := by
    rw [show pF = formSquare from funext hFormPull]
    apply Continuous.measurable
    apply continuous_finsetSum
    intro i _
    exact (hForm _ _).1.continuous.pow 2
  have hpDMeas : Measurable pD := by
    rw [show pD = flatD from funext hDPull]
    exact (hDSmooth.continuous.norm.pow 2).measurable
  have hpJNonneg (y : E) : 0 ≤ pJ y := by
    dsimp only [pJ, actualJet]
    split
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    · exact le_rfl
  have hJBound (y : E) : pJ y ≤ 1536 * jetSquare y + (12288 * L ^ 2) * formSquare y := by
    by_cases hy : y ∈ V
    · have hId : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hBnorm : ‖B y‖ ≤ 2 := by
        have hClose := hNear y hy
        have hTri := norm_add_le (B y - ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)
        rw [sub_add_cancel] at hTri
        change ‖B y - ContinuousLinearMap.id ℝ E‖ < (1 / 64 : ℝ) at hClose
        linarith only [hClose, hTri, hId]
      have hDirections (i : Idx) : ‖B y (b i)‖ ≤ 2 := by
        have hUnit : ‖b i‖ = 1 := b.norm_eq_one i
        have hOp := ContinuousLinearMap.le_opNorm (B y) (b i)
        rw [hUnit, mul_one] at hOp
        exact hOp.trans hBnorm
      have hDiffSkew (v : E) (i j : Idx) :
          fderiv ℝ (form j i) y v = - fderiv ℝ (form i j) y v := by
        have hh : form j i = -(form i j) := funext (fun t => hSkew t i j)
        have hNeg : fderiv ℝ (-(form i j)) y = -(fderiv ℝ (form i j) y) := fderiv_neg
        exact congrArg (fun op : E →L[ℝ] ℝ => op v)
          ((congrArg (fun fn : E → ℝ => fderiv ℝ fn y) hh).trans hNeg)
      have hRowSplit (i j k : Idx) :
          row (z y) (f i (z y)) (f j (z y)) (f k (z y)) =
            fderiv ℝ (form j k) y (B y (b i)) -
              (∑ l : Idx, Γ i j l (z y) * form l k y) -
              (∑ l : Idx, Γ i k l (z y) * form j l y) := by
        rw [hRowValue y hy i j k]
        simp only [affRow, Finset.sum_add_distrib, sub_sub]
      change (if z y ∈ U then orderedSquare (fun i j k =>
        row (z y) (f i (z y)) (f j (z y)) (f k (z y))) else 0) ≤ _
      rw [ite_eq_left (hInU y hy)]
      simp_rw [hRowSplit]
      exact normalized_ordered_jet_bound (fun i j => form i j y) (hSkew y)
        (fun i j => fderiv ℝ (form i j) y) hDiffSkew (fun i => B y (b i)) hDirections
        (fun i j k => Γ i j k (z y)) hL (hΓBound (z y) (subset_closure hy))
    · rw [hPJetZero y hy, hJetSquareZero y hy, ← hFormPull y, hPFormZero y hy]
      norm_num
  have hWeightedBound : ∀ᵐ y ∂(volume : Measure E),
      ρN y * pJ y ≤ 1536 * (ρN y * jetSquare y) +
        (12288 * L ^ 2) * (ρN y * formSquare y) := by
    apply Filter.Eventually.of_forall
    intro y
    calc
      _ ≤ ρN y * (1536 * jetSquare y + (12288 * L ^ 2) * formSquare y) :=
        mul_le_mul_of_nonneg_left (hJBound y) (hWeightNonneg y)
      _ = _ := by ring
  have hJPInt : Integrable (fun y => ρN y * pJ y) :=
    ((hjWeighted.const_mul 1536).add (hfWeighted.const_mul (12288 * L ^ 2))).mono_nonneg
      (hρNMeas.mul hpJMeas).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => mul_nonneg (hWeightNonneg y) (hpJNonneg y)))
      hWeightedBound
  have hpFInt : Integrable (fun y => ρN y * pF y) := by
    simpa only [hFormPull] using hfWeighted
  have hpDInt : Integrable (fun y => ρN y * pD y) := by
    simpa only [hDPull, flatD] using hdWeighted
  have hTransfer (u : E → ℝ) (hMeas : Measurable (fun y => u (z y)))
      (hVoid : ∀ y ∉ V, u (z y) = 0) (hInt : Integrable (fun y => ρN y * u (z y))) :
      Integrable u μc ∧ (∫ x, u x ∂μc) =
        |LinearMap.det A₀.toLinearEquiv.toLinearMap| * ∫ y, ρN y * u (z y) := by
    have hSame (y : E) : ρ (z y) * u (z y) = ρN y * u (z y) := by
      by_cases hy : y ∈ V
      · rw [show ρN y = ρ (z y) from V.piecewise_eq_of_mem _ _ hy]
      · rw [hVoid y hy, mul_zero, mul_zero]
    have hOriginalInt : Integrable (fun y => ρ (z y) * u (z y)) := by
      simpa only [hSame] using hInt
    have h := integral_in_the_actual_affine_cover x₀ A₀ ρ u hρSmooth.continuous.measurable
      hρPos hMeas hOriginalInt
    exact ⟨h.1, h.2.trans (congrArg (|LinearMap.det A₀.toLinearEquiv.toLinearMap| * ·)
      (integral_congr_ae (Filter.Eventually.of_forall hSame)))⟩
  obtain ⟨hPhysF, hPhysFI⟩ := hTransfer actualForm hpFMeas hPFormZero hpFInt
  obtain ⟨hPhysJ, hPhysJI⟩ := hTransfer actualJet hpJMeas hPJetZero hJPInt
  obtain ⟨hPhysD, hPhysDI⟩ := hTransfer actualDelta hpDMeas hPDeltaZero hpDInt
  have hFlatScale := integral_le_scaled_sum 1536 (12288 * L ^ 2)
    hJPInt hjWeighted hfWeighted hWeightedBound
  have hFlatDNonneg : 0 ≤ ∫ y, ρN y * flatD y :=
    integral_nonneg (fun y => mul_nonneg (hWeightNonneg y) (sq_nonneg _))
  have hFlatFNonneg : 0 ≤ ∫ y, ρN y * formSquare y :=
    integral_nonneg (fun y => mul_nonneg (hWeightNonneg y)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hFlatCompare : (∫ y, ρN y * pJ y) ≤
      c * ((∫ y, ρN y * pD y) + ∫ y, ρN y * pF y) := by
    simp only [hFormPull, hDPull]
    exact hFlatScale.trans (combine_cell_energy Kabs Cdef L _ _ _ hKabs hCdef hFlatDNonneg hFlatFNonneg
      hEstimate)
  refine ⟨hPhysF, hPhysJ, hPhysD, ?_⟩
  rw [hPhysJI, hPhysDI, hPhysFI]
  calc
    _ ≤ |LinearMap.det A₀.toLinearEquiv.toLinearMap| *
        (c * ((∫ y, ρN y * pD y) + ∫ y, ρN y * pF y)) :=
      mul_le_mul_of_nonneg_left hFlatCompare (abs_nonneg _)
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisPhysicalCellsControlTheirActualFirstJet

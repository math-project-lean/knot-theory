import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

noncomputable section
open Set Function MeasureTheory Manifold Bundle Filter
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect

universe u

open scoped Classical

def ExpectedWholeB2302 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let g := S.metricData.metric;
  S.GeometryConditions →
  ∀ p : P,
    let chart := extChartAt (𝓡 4) p;
    let x₀ := chart p;
    let q := fun z : E => chart.symm z;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let e := fun (i : Fin 4) (x : P) => LocalMetricFrame.frameField g p i x;
    let sign := if 0 < ASDGeometry.orientationForm G p (fun i => e i p) then (1 : ℝ) else -1;
    let κ := fun i : Fin 4 => if i = 0 then sign else (1 : ℝ);
    let f := fun (i : Fin 4) (x : P) => κ i • e i x;
    let Γ := fun (i j k : Fin 4) (z : E) =>
      (κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k (q z);
    let ρ := AdjointCoordinateDensity.density G g p;
    ∃ (A : E → E →L[ℝ] E) (A₀ : E ≃L[ℝ] E),
      ContDiffOn ℝ ∞ A chart.target ∧
      (∀ (z : E), z ∈ chart.target → ∀ i : Fin 4,
        A z (b i) =
          mfderiv (𝓡 4) 𝓘(ℝ,E) (fun x : P => chart x) (q z) (f i (q z))) ∧
      A₀.toContinuousLinearMap = A x₀ ∧
      (∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, f i x⟩ : TangentBundle (𝓡 4) P)) chart.source) ∧
      (∀ (z : E), z ∈ chart.target → ∀ i j : Fin 4,
        g.tensor (q z) (f i (q z)) (f j (q z)) = if i = j then 1 else 0) ∧
      Measure.map chart (S.measure.restrict chart.source) =
        ((volume : Measure E).restrict chart.target).withDensity
          (fun z => ENNReal.ofReal (ρ z)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (U : Set E) (lo hi L : ℝ),
          IsOpen U ∧ x₀ ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ chart.target ∧
          0 < lo ∧ lo ≤ hi ∧ 0 ≤ L ∧
          (∀ z ∈ closure U, lo ≤ ρ z ∧ ρ z ≤ hi) ∧
          (∀ z ∈ closure U, ∀ i j k, |Γ i j k z| ≤ L) ∧
          (∀ z ∈ closure U, ‖A₀.symm.toContinuousLinearMap.comp (A z) -
            ContinuousLinearMap.id ℝ E‖ < ε) ∧
          (∀ z ∈ closure U, 0 < ASDGeometry.orientationForm G (q z) (fun i => f i (q z))) ∧
          (∀ (z : E), z ∈ closure U →
            ∀ β : TangentSpace (𝓡 4) (q z) [⋀^Fin 2]→L[ℝ] ℝ,
              ASDGeometry.hodgeAt G g (q z) β = β → ∀ i : Fin 6,
              β ![f (ASDGeometry.pairFirst i) (q z), f (ASDGeometry.pairSecond i) (q z)] =
                β ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) (q z),
                  f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) (q z)] ) ∧
          ∀ (β : ∀ x : P, TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
            (Q : Set P),
            let tensor := fun x => (β x).toContinuousMultilinearMap;
            CovariantSobolev.SmoothTensor ℝ tensor →
            (∀ x : P, ASDGeometry.hodgeAt G g x (β x) = β x) →
            IsCompact Q → Q ⊆ q '' U → (∀ x : P, x ∉ Q → β x = 0) →
            let z := fun y : E => A₀ y + x₀;
            let W := z ⁻¹' U;
            let B := fun y : E => A₀.symm.toContinuousLinearMap.comp (A (z y));
            let Dref := KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative
              (M := P) (𝓡 4) ℝ;
            let form := fun (i j : Fin 4) (y : E) => if z y ∈ U then
              β (q (z y)) ![f i (q (z y)), f j (q (z y))] else 0;
            let D := fun y : E => (WithLp.toLp 2 (fun i : Fin 4 => if z y ∈ U then
              -(∑ j : Fin 4, CovariantSobolev.jetAt ℝ g Dref tensor 1 (q (z y))
                ![f j (q (z y)), f j (q (z y)), f i (q (z y))]) else 0) : E);
            (∀ i j, ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
              tsupport (form i j) ⊆ W) ∧
            (∀ y i j, form j i y = -form i j y) ∧
            (∀ (y : E) (i : Fin 6),
              form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) y =
                form (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
                  (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) y) ∧
            ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ tsupport D ⊆ W ∧
            (∀ y ∈ W, ∀ i : Fin 4,
              D y i = -(∑ j : Fin 4, fderiv ℝ (form j i) y (B y (b j))) +
                ∑ j : Fin 4, ∑ k : Fin 4,
                  (Γ j j k (z y) * form k i y + Γ j i k (z y) * form j k y)) ∧
            (∀ y ∈ W, ∀ i j k : Fin 4,
              CovariantSobolev.jetAt ℝ g Dref tensor 1 (q (z y))
                ![f i (q (z y)), f j (q (z y)), f k (q (z y))] =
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
            ∀ y : E, (∑ i : Fin 4, (D y i - part i y) ^ 2) ≤
              (128 * ε ^ 2) * jetSquare y + (2048 * L ^ 2) * formSquare y


open KnotHolonomy.ProofExecution20261113
open CovariantSobolev FirstCovariantTensor
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

set_option linter.style.haveILetI false
set_option maxHeartbeats 18000000

private abbrev Four := Model 4
private abbrev b4 := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem signed_pair_square (c : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, c j i = -c i j) :
    (∑ i, ∑ j, (c i j)^2) =
      2 * ∑ k : Fin 6, (c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))^2 := by
  have hd (i : Fin 4) : c i i = 0 := by linarith [hs i i]
  simp only [Fin.sum_univ_four, Fin.sum_univ_six]
  norm_num [ASDGeometry.pairFirst, ASDGeometry.pairSecond, hd, hs 0 1, hs 0 2, hs 0 3,
    hs 2 3, hs 3 1, hs 1 2]
  ring

private theorem directional_sq (d : Four →L[ℝ] ℝ) (w : Four) :
    (d w)^2 ≤ ‖w‖^2 * ∑ k : Fin 4, (d (b4 k))^2 := by
  have hw : w = ∑ k : Fin 4, w k • b4 k := by
    simpa only [EuclideanSpace.basisFun_repr] using (b4.sum_repr w).symm
  have h : d w = ∑ k : Fin 4, w k * d (b4 k) := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => w k) (fun k => d (b4 k))

private theorem sum_four_sq (v : Fin 4 → ℝ) :
    (∑ i, v i)^2 ≤ 4 * ∑ i, (v i)^2 := by
  simpa [Finset.sum_const] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ)) v)

private theorem two_sums_sq (v : Fin 4 → Fin 4 → ℝ) :
    (∑ j, ∑ k, v j k)^2 ≤ 16 * ∑ j, ∑ k, (v j k)^2 := by
  calc
    _ ≤ 4 * ∑ j, (∑ k, v j k)^2 := sum_four_sq _
    _ ≤ 4 * ∑ j, 4 * ∑ k, (v j k)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => sum_four_sq (v j))) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem bounded_weight_sq (c r : ℝ) (L : ℝ) (_hL : 0 ≤ L) (h : |c| ≤ L) :
    (c * r)^2 ≤ L^2 * r^2 := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs c]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

private theorem normalized_defect_bound
    (C : Fin 4 → Fin 4 → ℝ) (J : Fin 4 → Fin 4 → Four →L[ℝ] ℝ)
    (B : Four →L[ℝ] Four) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ε L : ℝ) (_hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hB : ‖B - ContinuousLinearMap.id ℝ Four‖ ≤ ε)
    (hΓ : ∀ i j k, |Γ i j k| ≤ L)
    (hC : ∀ i j, C j i = -C i j) (hJ : ∀ i j, J j i = -J i j) :
    (∑ i : Fin 4, ((-(∑ j : Fin 4, J j i (B (b4 j))) +
      ∑ j : Fin 4, ∑ k : Fin 4, (Γ j j k * C k i + Γ j i k * C j k)) -
      (-(∑ j : Fin 4, J j i (b4 j))))^2) ≤
      (128 * ε^2) * (∑ j : Fin 4, ∑ k : Fin 6,
        (J (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) (b4 j))^2) +
      (2048 * L^2) * (∑ k : Fin 6, (C (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))^2) := by
  let H := B - ContinuousLinearMap.id ℝ Four
  let d (i j : Fin 4) := J j i (H (b4 j))
  let lo (i : Fin 4) := ∑ j : Fin 4, ∑ k : Fin 4, (Γ j j k * C k i + Γ j i k * C j k)
  let cs := ∑ k : Fin 6, (C (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k))^2
  let js := ∑ a : Fin 4, ∑ k : Fin 6,
    (J (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) (b4 a))^2
  have hcs : 0 ≤ cs := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hjs : 0 ≤ js := Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hEach (i j : Fin 4) : (d i j)^2 ≤ ε^2 * ∑ a : Fin 4, (J j i (b4 a))^2 := by
    have hw : ‖H (b4 j)‖ ≤ ε := by
      calc
        _ ≤ ‖H‖ * ‖b4 j‖ := H.le_opNorm _
        _ = ‖H‖ := by rw [b4.orthonormal.norm_eq_one j, mul_one]
        _ ≤ ε := hB
    exact (directional_sq (J j i) (H (b4 j))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _)
        (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
  have hTriple : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, (J j i (b4 a))^2) = 2 * js := by
    calc
      _ = ∑ i : Fin 4, ∑ a : Fin 4, ∑ j : Fin 4, (J j i (b4 a))^2 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ a : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, (J j i (b4 a))^2 := Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, (J j i (b4 a))^2 :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = 2 * js := by
        dsimp only [js]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply signed_pair_square
        intro i j
        rw [hJ i j, neg_apply]
  have hD : (∑ i : Fin 4, (-(∑ j : Fin 4, d i j))^2) ≤ (8 * ε^2) * js := by
    calc
      _ ≤ 4 * ∑ i : Fin 4, ∑ j : Fin 4, (d i j)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => by rw [neg_sq]; exact sum_four_sq (d i))
      _ ≤ 4 * (ε^2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, (J j i (b4 a))^2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by simpa only [Finset.mul_sum] using hEach i j))
      _ = _ := by rw [hTriple]; ring
  have hLowerRow (i : Fin 4) : (lo i)^2 ≤ 16 * (2 * L^2 *
      ∑ j : Fin 4, ∑ k : Fin 4, ((C k i)^2 + (C j k)^2)) := by
    apply (two_sums_sq _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    have h₁ := bounded_weight_sq (Γ j j k) (C k i) L hL (hΓ j j k)
    have h₂ := bounded_weight_sq (Γ j i k) (C j k) L hL (hΓ j i k)
    nlinarith [sq_nonneg (Γ j j k * C k i - Γ j i k * C j k)]
  have hLowerSum : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      ((C k i)^2 + (C j k)^2)) = 16 * cs := by
    have hc := signed_pair_square C hC
    change (∑ i : Fin 4, ∑ j : Fin 4,(C i j)^2) = 2 * cs at hc
    have hc' : (∑ i : Fin 4, ∑ k : Fin 4, (C k i)^2) = 2 * cs := by
      rw [Finset.sum_comm]
      exact hc
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hc, hc']
    ring
  have hLo : (∑ i : Fin 4, (lo i)^2) ≤ (512 * L^2) * cs := by
    calc
      _ ≤ ∑ i : Fin 4, 16 * (2 * L^2 *
           ∑ j : Fin 4, ∑ k : Fin 4, ((C k i)^2 + (C j k)^2)) :=
        Finset.sum_le_sum (fun i _ => hLowerRow i)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hLowerSum]; ring
  have hEq (i : Fin 4) : (-(∑ j : Fin 4, J j i (B (b4 j))) +
      ∑ j : Fin 4, ∑ k : Fin 4, (Γ j j k * C k i + Γ j i k * C j k)) -
        (-(∑ j : Fin 4, J j i (b4 j))) = -(∑ j : Fin 4, d i j) + lo i := by
    simp only [d, H, sub_apply, ContinuousLinearMap.id_apply, map_sub,
      Finset.sum_sub_distrib, lo]
    ring
  simp_rw [hEq]
  change (∑ i : Fin 4, (-(∑ j : Fin 4, d i j) + lo i)^2) ≤
    (128 * ε^2) * js + (2048 * L^2) * cs
  calc
    _ ≤ 2 * ∑ i : Fin 4, (-(∑ j : Fin 4, d i j))^2 + 2 * ∑ i : Fin 4, (lo i)^2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (-(∑ j, d i j) - lo i)])
    _ ≤ 2 * ((8 * ε^2) * js) + 2 * ((512 * L^2) * cs) :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num)) (mul_le_mul_of_nonneg_left hLo (by norm_num))
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ε) hjs, mul_nonneg (sq_nonneg L) hcs]


open private scalar_tensor_evaluation_in_chart smooth_scalar_first_tensor scalar_first_tensor_zero_of_zero_germ
  from KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets
open private alternating_swap
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

section Geometry

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Four M] [IsManifold (𝓡 4) ∞ M]

local notation "D₀" => trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ
local notation "ST" => CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ)

private theorem signed_frame_LC (g : SmoothMetric (n := 4) M) (p x : M)
    (hx : x ∈ (extChartAt (𝓡 4) p).source) (κ : Fin 4 → ℝ)
    (hκ : ∀ k, κ k * κ k = 1) (i j : Fin 4) :
    let f := fun (k : Fin 4) (q : M) => κ k • LocalMetricFrame.frameField g p k q
    leviCivitaFormula g (f j) (f i) x =
      ∑ k : Fin 4, ((κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k x) • f k x := by
  intro f
  let e := LocalMetricFrame.frameField g p
  have hE : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q => (⟨q, e j q⟩ : TangentBundle (𝓡 4) M)) x :=
    ((LocalMetricFrame.frameField_contMDiffOn g p j x hx).contMDiffAt
      ((isOpen_extChartAt_source p).mem_nhds hx)).mdifferentiableAt (by simp)
  have hLC : leviCivitaFormula g (f j) (f i) x =
      (κ i * κ j) • leviCivitaFormula g (e j) (e i) x := by
    change leviCivitaFormula g ((fun _ : M => κ j) • e j) ((fun _ : M => κ i) • e i) x = _
    rw [leviCivitaFormula_direction_smul, leviCivitaFormula_smul g x (fun _ => κ j)
      mdifferentiableAt_const (e j) (e i) hE]
    simp [mfderiv_const, smul_smul]
  have hExpand := LocalMetricFrame.frameField_expansion g p x hx
    (leviCivitaFormula g (e j) (e i) x)
  change leviCivitaFormula g (e j) (e i) x =
    ∑ k : Fin 4, LocalMetricFrame.correctionCoefficient g p i j k x • e k x at hExpand
  rw [hLC, hExpand, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [f, smul_smul]
  congr 1
  symm
  calc
    _ = (κ i * κ j) * LocalMetricFrame.correctionCoefficient g p i j k x *
        (κ k * κ k) := by ring
    _ = _ := by rw [hκ k, mul_one]

omit [IsManifold (𝓡 4) ∞ M] in
private theorem scalar_tensor_change_slot (T : ST 2) (x : M) (w : Fin 2 → TangentSpace (𝓡 4) x)
    (j : Fin 2) (Γ : Fin 4 → ℝ) (v : Fin 4 → TangentSpace (𝓡 4) x) :
    T x (Function.update w j (∑ k, Γ k • v k)) =
      ∑ k : Fin 4, Γ k * T x (Function.update w j (v k)) := by
  classical
  change (T x).toMultilinearMap (Function.update w j (∑ k, Γ k • v k)) = _
  rw [MultilinearMap.map_update_sum]
  simp only [MultilinearMap.map_update_smul, smul_eq_mul]
  rfl

private theorem signed_frame_jet (g : SmoothMetric (n := 4) M) (T : ST 2)
    (hT : SmoothTensor ℝ T) (p x : M) (hx : x ∈ (extChartAt (𝓡 4) p).source)
    (κ : Fin 4 → ℝ) (hκ : ∀ k, κ k * κ k = 1)
    (hf : ∀ k, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q, κ k • LocalMetricFrame.frameField g p k q⟩ : TangentBundle (𝓡 4) M))
        (extChartAt (𝓡 4) p).source) (i j k : Fin 4) :
    let f := fun (k : Fin 4) (q : M) => κ k • LocalMetricFrame.frameField g p k q
    let Γ := fun a b c => (κ a * κ b * κ c) * LocalMetricFrame.correctionCoefficient g p a b c x
    jetAt ℝ g D₀ T 1 x ![f i x, f j x, f k x] =
      mvfderiv (𝓡 4) (fun q => T q ![f j q, f k q]) x (f i x) -
      (∑ l : Fin 4, Γ i j l * T x ![f l x, f k x]) -
      (∑ l : Fin 4, Γ i k l * T x ![f j x, f l x]) := by
  classical
  intro f Γ
  let X : Fin 3 → CovariantSobolev.VectorField (n := 4) (M := M) := ![f i, f j, f k]
  have hX (a : Fin 3) : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Four)) ∞
      (fun q => (⟨q, X a q⟩ : TangentBundle (𝓡 4) M)) x := by
    fin_cases a
    · exact (hf i x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
    · exact (hf j x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
    · exact (hf k x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
  have hxv : (fun a => X a x) = ![f i x, f j x, f k x] := by
    funext a
    fin_cases a <;> rfl
  have hStep := covariantStep_eq_firstTensor ℝ g D₀ T hT x X hX
  have hFull := congrFun (firstTensor_full_value ℝ g D₀ T hT x) (fun a => X a x)
  rw [hFull, hxv] at hStep
  rw [← hStep]
  let tail : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := M) := fun a => X a.succ
  have hTail (q : M) : (fun a => tail a q) = ![f j q, f k q] := by
    funext a
    fin_cases a <;> rfl
  have hCorrection (a : Fin 2) : (fun t => Function.update tail a
        (leviCivitaFormula g (tail a) (X 0)) t x) =
      Function.update (![f j x, f k x] : Fin 2 → TangentSpace (𝓡 4) x) a
        (leviCivitaFormula g (tail a) (X 0) x) := by
    funext t
    by_cases ht : t = a
    · subst t; simp
    · simp only [Function.update_of_ne ht]
      exact congrFun (hTail x) t
  change D₀ (fun q => T q (fun a => tail a q)) x (X 0 x) -
    (∑ a : Fin 2, T x (fun t => Function.update tail a
      (leviCivitaFormula g (tail a) (X 0)) t x)) = _
  simp only [trivialNativeCovariantDerivative_apply, hTail, hCorrection, Fin.sum_univ_two]
  change mvfderiv (𝓡 4) (fun q => T q ![f j q, f k q]) x (f i x) -
      (T x (Function.update ![f j x, f k x] 0 (leviCivitaFormula g (f j) (f i) x)) +
        T x (Function.update ![f j x, f k x] 1 (leviCivitaFormula g (f k) (f i) x))) = _
  rw [signed_frame_LC g p x hx κ hκ i j, signed_frame_LC g p x hx κ hκ i k]
  change _ - (T x (Function.update ![f j x,f k x] 0 (∑ l : Fin 4, Γ i j l • f l x)) +
    T x (Function.update ![f j x,f k x] 1 (∑ l : Fin 4, Γ i k l • f l x))) = _
  rw [scalar_tensor_change_slot T x, scalar_tensor_change_slot T x]
  have h0 (l : Fin 4) :
      Function.update ![f j x,f k x] 0 (f l x) = ![f l x,f k x] := by
    funext a
    fin_cases a <;> simp
  have h1 (l : Fin 4) :
      Function.update ![f j x,f k x] 1 (f l x) = ![f j x,f l x] := by
    funext a
    fin_cases a <;> simp
  simp only [h0,h1]
  ring

private theorem normalized_scalar_direction (p : M) (A₀ : Four ≃L[ℝ] Four) (x₀ y : Four)
    (σ : M → ℝ) (φ : Four → ℝ) (v : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) p).symm (A₀ y + x₀)))
    (hz : A₀ y + x₀ ∈ (extChartAt (𝓡 4) p).target)
    (hσ : MDifferentiableAt (𝓡 4) 𝓘(ℝ) σ ((extChartAt (𝓡 4) p).symm (A₀ y + x₀)))
    (hNear : φ =ᶠ[𝓝 y] (fun t => σ ((extChartAt (𝓡 4) p).symm (A₀ t + x₀)))) :
    mvfderiv (𝓡 4) σ ((extChartAt (𝓡 4) p).symm (A₀ y + x₀)) v =
      fderiv ℝ φ y (A₀.symm (mfderiv (𝓡 4) 𝓘(ℝ,Four) (extChartAt (𝓡 4) p)
        ((extChartAt (𝓡 4) p).symm (A₀ y + x₀)) v)) := by
  let z : Four → Four := fun t => A₀ t + x₀
  let chart := extChartAt (𝓡 4) p
  let q := chart.symm (z y)
  let w := A₀.symm (mfderiv (𝓡 4) 𝓘(ℝ,Four) chart q v)
  have hInv : MDifferentiableAt 𝓘(ℝ,Four) (𝓡 4) chart.symm (z y) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p (z y) hz).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hAz : HasFDerivAt z A₀.toContinuousLinearMap y :=
    (A₀.toContinuousLinearMap.hasFDerivAt).add_const x₀
  have hAz' := hAz.differentiableAt.mdifferentiableAt
  have hBack : mfderiv 𝓘(ℝ,Four) (𝓡 4) (chart.symm ∘ z) y w = v := by
    rw [mfderiv_comp_apply y hInv hAz' w, mfderiv_eq_fderiv, hAz.fderiv]
    change mfderiv 𝓘(ℝ,Four) (𝓡 4) chart.symm (z y)
      (A₀ (A₀.symm (mfderiv (𝓡 4) 𝓘(ℝ,Four) chart q v))) = v
    rw [A₀.apply_symm_apply]
    have hh := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 4) hz
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hh
    exact DFunLike.congr_fun hh v
  have he := mfderiv_comp_apply y hσ (hInv.comp y hAz') w
  rw [mfderiv_eq_fderiv, hBack] at he
  have hφ : fderiv ℝ φ y = fderiv ℝ (fun t => σ ((extChartAt (𝓡 4) p).symm (A₀ t + x₀))) y :=
    hNear.fderiv_eq
  change mvfderiv (𝓡 4) σ q v = fderiv ℝ φ y w
  rw [hφ]
  exact he.symm

end Geometry


private theorem extend_cell_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W K : Set Four) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (r : Four → F) (hs : ContDiffOn ℝ ∞ r W) (hz : ∀ x ∈ W, x ∉ K → r x = 0) :
    let a := W.indicator r
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ K := by
  classical
  intro a
  have hOff (x : Four) (hx : x ∉ K) : a x = 0 := by
    change W.indicator r x = 0
    by_cases hw : x ∈ W
    · rw [Set.indicator_of_mem hw]
      exact hz x hw hx
    · exact Set.indicator_of_notMem hw r
  have hSupp : tsupport a ⊆ K :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hOff x h)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), hK.of_isClosed_subset isClosed_closure hSupp, hSupp⟩
  by_cases hx : x ∈ W
  · apply ((hs x hx).contDiffAt (hW.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hW.mem_nhds hx] with y hy using Set.indicator_of_mem hy r
  · have hxK : x ∉ K := fun h => hx (hKW h)
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hOff y hy

section OriginalCell

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Four M]
  [IsManifold (𝓡 4) ∞ M]

private theorem same_scalar_cell (g : SmoothMetric (n := 4) M) (p : M)
    (A : Four → Four →L[ℝ] Four) (A₀ : Four ≃L[ℝ] Four) (x₀ : Four)
    (U : Set Four) (κ : Fin 4 → ℝ) (ε L : ℝ)
    (β : ∀ x : M, TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (Q : Set M)
    (hβ : SmoothTensor ℝ (fun x => (β x).toContinuousMultilinearMap))
    (hQ : IsCompact Q) (hQS : Q ⊆ (extChartAt (𝓡 4) p).symm '' U)
    (hZero : ∀ x : M, x ∉ Q → β x = 0)
    (hU : IsOpen U) (hTarget : U ⊆ (extChartAt (𝓡 4) p).target)
    (hκ : ∀ k, κ k * κ k = 1) (hε : 0 < ε) (hL : 0 ≤ L)
    (hB : ∀ z ∈ U, ‖A₀.symm.toContinuousLinearMap.comp (A z) -
      ContinuousLinearMap.id ℝ Four‖ < ε)
    (hΓ : ∀ z ∈ U, ∀ i j k,
      |(κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k
        ((extChartAt (𝓡 4) p).symm z)| ≤ L)
    (hFrame : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, κ i • LocalMetricFrame.frameField g p i x⟩ : TangentBundle (𝓡 4) M))
      (extChartAt (𝓡 4) p).source) :
    let chart := extChartAt (𝓡 4) p
    let q := fun z : Four => chart.symm z
    let f := fun (i : Fin 4) (x : M) => κ i • LocalMetricFrame.frameField g p i x
    let Γ := fun (i j k : Fin 4) (t : Four) =>
      (κ i * κ j * κ k) * LocalMetricFrame.correctionCoefficient g p i j k (q t)
    ∀ (_hComplement : ∀ t ∈ U, ∀ i : Fin 6,
      β (q t) ![f (ASDGeometry.pairFirst i) (q t), f (ASDGeometry.pairSecond i) (q t)] =
        β (q t) ![f (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) (q t),
          f (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) (q t)])
    (_hColumns : ∀ t ∈ U, ∀ i : Fin 4, A t (b4 i) =
      mfderiv (𝓡 4) 𝓘(ℝ, Four) (fun x : M => chart x) (q t) (f i (q t))),
    let tensor := fun x => (β x).toContinuousMultilinearMap
    let z := fun y : Four => A₀ y + x₀
    let W := z ⁻¹' U
    let B := fun y : Four => A₀.symm.toContinuousLinearMap.comp (A (z y))
    let Dref := trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ
    let form := fun (i j : Fin 4) (y : Four) => if z y ∈ U then
      β (q (z y)) ![f i (q (z y)), f j (q (z y))] else 0
    let D := fun y : Four => (WithLp.toLp 2 (fun i : Fin 4 => if z y ∈ U then
      -(∑ j : Fin 4, jetAt ℝ g Dref tensor 1 (q (z y))
        ![f j (q (z y)), f j (q (z y)), f i (q (z y))]) else 0) : Four)
    (∀ i j, ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧ tsupport (form i j) ⊆ W) ∧
    (∀ y i j, form j i y = -form i j y) ∧
    (∀ (y : Four) (i : Fin 6), form (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) y =
      form (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) y) ∧
    ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ tsupport D ⊆ W ∧
    (∀ y ∈ W, ∀ i : Fin 4,
      D y i = -(∑ j : Fin 4, fderiv ℝ (form j i) y (B y (b4 j))) +
        ∑ j : Fin 4, ∑ k : Fin 4,
          (Γ j j k (z y) * form k i y + Γ j i k (z y) * form j k y)) ∧
    (∀ y ∈ W, ∀ i j k : Fin 4,
      jetAt ℝ g Dref tensor 1 (q (z y)) ![f i (q (z y)), f j (q (z y)), f k (q (z y))] =
      fderiv ℝ (form j k) y (B y (b4 i)) -
        ∑ l : Fin 4, (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y)) ∧
    let part := fun (i : Fin 4) (y : Four) => -(∑ j : Fin 4, fderiv ℝ (form j i) y (b4 j));
    let formSquare := fun y : Four => ∑ k : Fin 6,
      (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) y) ^ 2;
    let jetSquare := fun y : Four => ∑ j : Fin 4, ∑ k : Fin 6,
      (fderiv ℝ (form (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)) y (b4 j)) ^ 2;
    ∀ y : Four, (∑ i : Fin 4, (D y i - part i y)^2) ≤
      (128 * ε^2) * jetSquare y + (2048 * L^2) * formSquare y := by
  classical
  intro chart q f Γ hComplement hColumns T z W B Dref form D
  have hZ : ContDiff ℝ ∞ z :=
    A₀.toContinuousLinearMap.contDiff.add contDiff_const
  have hW : IsOpen W := hU.preimage hZ.continuous
  let toCell (x : M) := A₀.symm (chart x - x₀)
  let K := toCell '' Q
  have hQsource : Q ⊆ chart.source := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hQS hx
    exact chart.map_target (hTarget ht)
  have hK : IsCompact K := hQ.image_of_continuousOn
    (A₀.symm.continuous.comp_continuousOn
      (((continuousOn_extChartAt (I := 𝓡 4) p).mono hQsource).sub
        (continuousOn_const (c := x₀))))
  have hKsub : K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hQS hx
    change A₀ (A₀.symm (chart (q t) - x₀)) + x₀ ∈ U
    rw [A₀.apply_symm_apply, sub_add_cancel, chart.right_inv (hTarget ht)]
    exact ht
  have hOutQ (y : Four) (hy : y ∈ W) (hK : y ∉ K) : q (z y) ∉ Q := by
    intro h
    apply hK
    refine ⟨q (z y), h, ?_⟩
    change A₀.symm (chart (q (z y)) - x₀) = y
    rw [chart.right_inv (hTarget hy)]
    change A₀.symm (A₀ y + x₀ - x₀) = y
    rw [add_sub_cancel_right, A₀.symm_apply_apply]
  let raw (i j : Fin 4) (t : Four) := T (q t) ![f i (q t), f j (q t)]
  let J (i j k : Fin 4) (t : Four) := jetAt ℝ g Dref T 1 (q t) ![f i (q t),f j (q t),f k (q t)]
  have hRaw (i j : Fin 4) : ContDiffOn ℝ ∞ (raw i j) chart.target := by
    refine scalar_tensor_evaluation_in_chart T hβ p ![f i, f j] ?_ |>.congr ?_
    · intro a
      fin_cases a
      · exact hFrame i
      · exact hFrame j
    · intro t _
      apply congrArg (T (q t))
      funext a
      fin_cases a <;> rfl
  let T₁ : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 3 :=
    fun x => firstTensor ℝ g Dref T hβ x
  have hT₁ : SmoothTensor ℝ T₁ := smooth_scalar_first_tensor g T hβ
  have hJValue (i j k : Fin 4) (t : Four) :
      J i j k t = T₁ (q t) ![f i (q t), f j (q t), f k (q t)] :=
    (congrFun (firstTensor_full_value ℝ g Dref T hβ (q t)) _).symm
  have hJ (i j k : Fin 4) : ContDiffOn ℝ ∞ (J i j k) chart.target := by
    refine scalar_tensor_evaluation_in_chart T₁ hT₁ p ![f i, f j, f k] ?_ |>.congr ?_
    · intro a
      fin_cases a
      · exact hFrame i
      · exact hFrame j
      · exact hFrame k
    · intro t _
      rw [hJValue]
      apply congrArg (T₁ (q t))
      funext a
      fin_cases a <;> rfl
  have hRawZero (i j : Fin 4) (y : Four) (hy : y ∈ W) (hn : y ∉ K) : raw i j (z y) = 0 := by
    change (β (q (z y))).toContinuousMultilinearMap _ = 0
    rw [hZero _ (hOutQ y hy hn)]
    rfl
  have hJZero (i j k : Fin 4) (y : Four) (hy : y ∈ W) (hn : y ∉ K) : J i j k (z y) = 0 := by
    rw [hJValue]
    have hv : T₁ (q (z y)) = 0 := by
      apply scalar_first_tensor_zero_of_zero_germ g T hβ
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds (hOutQ y hy hn)] with x hx
      change (β x).toContinuousMultilinearMap = 0
      rw [hZero x hx]
      rfl
    rw [hv, zero_apply]
  have hForm (i j : Fin 4) : ContDiff ℝ ∞ (form i j) ∧ HasCompactSupport (form i j) ∧
      tsupport (form i j) ⊆ K :=
    extend_cell_zero W K hW hK hKsub (fun y => raw i j (z y))
      ((hRaw i j).comp hZ.contDiffOn (fun _ hy => hTarget hy)) (hRawZero i j)
  let rawD (y : Four) := (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, J j j i (z y))) : Four)
  have hRawD : ContDiffOn ℝ ∞ rawD W := by
    apply (contDiffOn_piLp 2).2
    intro i
    exact (ContDiffOn.sum (fun (j : Fin 4) _ =>
      (hJ j j i).comp hZ.contDiffOn (fun _ hy => hTarget hy))).neg
  have hD : ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧ tsupport D ⊆ K := by
    have hd : D = W.indicator rawD := by
      funext y
      apply PiLp.ext
      intro i
      by_cases hy : z y ∈ U
      · have hw : y ∈ W := hy
        simp [D, rawD, J, hy, hw]
      · have hw : y ∉ W := hy
        simp [D, rawD, J, hy, hw]
    rw [hd]
    apply extend_cell_zero W K hW hK hKsub rawD hRawD
    intro y hy hn
    apply PiLp.ext
    intro i
    change -(∑ j : Fin 4, J j j i (z y)) = 0
    simp only [hJZero _ _ _ y hy hn, Finset.sum_const_zero, neg_zero]
  have hFormIn (y : Four) (hy : y ∈ W) (i j : Fin 4) :
      form i j y = β (q (z y)) ![f i (q (z y)), f j (q (z y))] :=
    ite_eq_left (show z y ∈ U from hy)
  have hFormOut (y : Four) (hy : y ∉ W) (i j : Fin 4) : form i j y = 0 :=
    ite_eq_right (show z y ∉ U from hy)
  have hSkew (y : Four) (i j : Fin 4) : form j i y = -form i j y := by
    by_cases hy : y ∈ W
    · simp only [hFormIn y hy]
      exact alternating_swap (β (q (z y))) (f i (q (z y))) (f j (q (z y)))
    · simp only [hFormOut y hy, neg_zero]
  have hOrdered (y : Four) (hy : y ∈ W) (i j k : Fin 4) :
      J i j k (z y) = fderiv ℝ (form j k) y (B y (b4 i)) -
        ∑ l : Fin 4, (Γ i j l (z y) * form l k y + Γ i k l (z y) * form j l y) := by
    let x := q (z y)
    have ht : z y ∈ chart.target := hTarget hy
    have hx : x ∈ chart.source := chart.map_target ht
    let σ (s : M) := T s ![f j s, f k s]
    let Y : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := M) := ![f j, f k]
    have hY (a : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun s => (⟨s, Y a s⟩ : TangentBundle (𝓡 4) M)) x := by
      fin_cases a
      · exact ((hFrame j x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)).mdifferentiableAt (by simp)
      · exact ((hFrame k x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)).mdifferentiableAt (by simp)
    have hσ' := (mdifferentiableAt_trivial_section_iff (𝓡 4) ℝ _ x).mp
      (tensorEvaluation_mdifferentiableAt ℝ T hβ x Y hY)
    have hσ : MDifferentiableAt (𝓡 4) 𝓘(ℝ) σ x := by
      apply hσ'.congr_of_eventuallyEq
      filter_upwards [] with s
      apply congrArg (T s)
      funext a
      fin_cases a <;> rfl
    have hNear : form j k =ᶠ[𝓝 y] (fun t => σ (q (z t))) := by
      filter_upwards [hW.mem_nhds hy] with t ht
      exact ite_eq_left ht
    have hDir := normalized_scalar_direction p A₀ x₀ y σ (form j k) (f i x) ht hσ hNear
    change mvfderiv (𝓡 4) σ x (f i x) = fderiv ℝ (form j k) y
      (A₀.symm (mfderiv (𝓡 4) 𝓘(ℝ,Four) chart x (f i x))) at hDir
    rw [← hColumns (z y) hy i] at hDir
    have hStep := signed_frame_jet g T hβ p x hx κ hκ hFrame i j k
    change J i j k (z y) = mvfderiv (𝓡 4) σ x (f i x) -
      (∑ l : Fin 4, Γ i j l (z y) * β x ![f l x, f k x]) -
      (∑ l : Fin 4, Γ i k l (z y) * β x ![f j x, f l x]) at hStep
    rw [hStep, hDir]
    change fderiv ℝ (form j k) y (B y (b4 i)) - _ - _ = _
    simp only [hFormIn y hy, x, Finset.sum_add_distrib]
    ring
  have hDRow (y : Four) (hy : y ∈ W) (i : Fin 4) :
      D y i = -(∑ j : Fin 4, fderiv ℝ (form j i) y (B y (b4 j))) +
        ∑ j : Fin 4, ∑ k : Fin 4,
          (Γ j j k (z y) * form k i y + Γ j i k (z y) * form j k y) := by
    change (if z y ∈ U then -(∑ j : Fin 4, J j j i (z y)) else 0) = _
    rw [ite_eq_left (show z y ∈ U from hy)]
    simp_rw [hOrdered y hy, Finset.sum_sub_distrib]
    ring
  refine ⟨fun i j => ⟨(hForm i j).1,(hForm i j).2.1,(hForm i j).2.2.trans hKsub⟩,
    hSkew, ?_, hD.1, hD.2.1, hD.2.2.trans hKsub, hDRow, hOrdered, ?_⟩
  · intro y i
    by_cases hy : y ∈ W
    · have hz : z y ∈ U := hy
      simpa only [form, ite_eq_left hz] using hComplement (z y) hz i
    · simp only [hFormOut y hy]
  · intro part formSquare jetSquare y
    by_cases hy : y ∈ W
    · simp_rw [hDRow y hy]
      have hJSkew (i j : Fin 4) : fderiv ℝ (form j i) y = -fderiv ℝ (form i j) y := by
        rw [show form j i = -(form i j) from funext fun t => hSkew t i j]
        exact fderiv_neg
      exact normalized_defect_bound (fun i j => form i j y) (fun i j => fderiv ℝ (form i j) y)
        (B y) (fun i j k => Γ i j k (z y)) ε L hε.le hL (hB _ hy).le (hΓ _ hy)
        (hSkew y) hJSkew
    · have hyK : y ∉ K := fun h => hy (hKsub h)
      have hd (i j : Fin 4) : fderiv ℝ (form i j) y = 0 := by
        have hN : form i j =ᶠ[𝓝 y] (fun _ => 0) := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with t ht
          exact image_eq_zero_of_notMem_tsupport (fun h => ht ((hForm i j).2.2 h))
        rw [hN.fderiv_eq]; simp
      have hdy (i : Fin 4) : D y i = 0 := ite_eq_right hy
      have hp (i : Fin 4) : part i y = 0 := by
        simp only [part, hd, zero_apply, Finset.sum_const_zero, neg_zero]
      simp only [hdy, hp, sub_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      unfold jetSquare formSquare
      positivity

end OriginalCell


/-- The unchanged normalized cell supplies the original ordered jet and its codifferential defect. -/
theorem the_original_scalar_regular_cell_has_its_actual_codifferential_defect :
    ExpectedWholeB2302.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro E g hGeom p chart x₀ q b e sign κ f Γ ρ
  obtain ⟨A, A₀, hA, hCols, hA₀, hFrame, hOrtho, hMeasure, hCell⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalScalarRegularMetricHasItsActualNormalizedCell.the_original_scalar_regular_metric_has_its_actual_normalized_cell S hGeom p
  refine ⟨A, A₀, hA, hCols, hA₀, hFrame, hOrtho, hMeasure, ?_⟩
  intro ε hε
  obtain ⟨U, lo, hi, L, hU, hx₀, hCompact, hTarget, hLo, hHi, hL, hDensity, hΓ, hB, hOrient, hSD⟩ :=
    hCell ε hε
  refine ⟨U, lo, hi, L, hU, hx₀, hCompact, hTarget, hLo, hHi, hL, hDensity, hΓ, hB, hOrient, hSD, ?_⟩
  intro β Q tensor hSmooth hStar hQ hLocations hZero
  have hκ (k : Fin 4) : κ k * κ k = 1 := by
    by_cases hk : k = 0
    · simp only [κ, ite_eq_left hk, sign]
      split <;> norm_num
    · simp [κ, hk]
  exact same_scalar_cell g p A A₀ x₀ U κ ε L β Q hSmooth hQ hLocations hZero hU
    (subset_closure.trans hTarget) hκ hε hL
    (fun t ht => hB t (subset_closure ht)) (fun t ht => hΓ t (subset_closure ht)) hFrame
    (fun t ht => hSD t (subset_closure ht) (β (q t)) (hStar (q t)))
    (fun t ht => hCols t (hTarget (subset_closure ht)))


end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCellHasItsActualCodifferentialDefect

end

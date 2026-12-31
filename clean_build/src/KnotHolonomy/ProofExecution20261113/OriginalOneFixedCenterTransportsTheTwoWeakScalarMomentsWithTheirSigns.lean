import KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns
import KnotHolonomy.ProofExecution20261113.OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether
import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedCenterTransportsTheTwoWeakScalarMomentsWithTheirSigns

open private product_as_row entry from
  KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns

/- The ordered triple is independent of the basis. In particular the
   same deletion rule applies on the chart basis and on the fixed
   columns. No derivative of a frame field occurs in this formula. -/
private theorem read_product
    (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ)
    (hB : ContDiffOn ℝ ∞ B U) (hψ : ContDiff ℝ ∞ ψ)
    (w : Model 4) (hw : w ∈ U)
    (v : Fin 4 → Model 4) (l m n : Fin 4) :
    extDeriv (fun q => ψ q • B q) w ![v l,v m,v n] =
      ψ w * extDeriv B w ![v l,v m,v n] +
      ∑ j : Fin 4, fderiv ℝ ψ w (v j) * entry (B w) v l m n j := by
  have hBw : ContDiffAt ℝ ∞ B w :=
    hB.contDiffAt (hU.mem_nhds hw)
  have hψw : DifferentiableAt ℝ ψ w :=
    hψ.differentiable (by simp) w
  exact product_as_row hψw (hBw.differentiableAt (by simp)) v l m n

/- Contract after evaluating the derivative. Keeping the row labels
   explicit makes the middle deletion and the cyclic order identical
   on both sides of the determinant formula. -/
private theorem contract_product
    (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ)
    (hB : ContDiffOn ℝ ∞ B U) (hψ : ContDiff ℝ ∞ ψ)
    (w : Model 4) (hw : w ∈ U)
    (a d u : Fin 4 → Fin 4) (v : Fin 4 → Model 4)
    (X : Fin 4 → ℝ) :
    (∑ i : Fin 4, X i *
      extDeriv (fun q => ψ q • B q) w ![v (a i),v (d i),v (u i)]) =
      ∑ i : Fin 4, X i *
        (ψ w * extDeriv B w ![v (a i),v (d i),v (u i)] +
          ∑ j : Fin 4, fderiv ℝ ψ w (v j) * entry (B w) v (a i) (d i) (u i) j) := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (X i * ·)
    (read_product U hU B ψ hB hψ w hw v (a i) (d i) (u i))

/- The sign already present in the chart moment is its own inverse.
   The center multiplier is arbitrary. In particular we never identify
   the two signs or replace the alternating determinant by a density. -/
private theorem reinsert_chart_sign
    (s₀ s₁ det value : ℝ) (hs : s₁ = 1 ∨ s₁ = -1) :
    s₀ * (det * value) = (s₀ * s₁ * det) * (s₁ * value) := by
  rcases hs with h | h <;> rw [h] <;> ring

private theorem signed_contraction
    (s₀ s₁ det : ℝ) (hs : s₁ = 1 ∨ s₁ = -1)
    (fixedThree chartThree fixedRow chartRow : ℝ)
    (hfixed : fixedThree = fixedRow)
    (hchart : chartThree = chartRow)
    (htransport : fixedThree = det * chartThree) :
    s₀ * fixedRow = (s₀ * s₁ * det) * (s₁ * chartRow) := by
  calc
    s₀ * fixedRow = s₀ * fixedThree := congrArg (s₀ * ·) hfixed.symm
    _ = s₀ * (det * chartThree) := congrArg (s₀ * ·) htransport
    _ = s₀ * (det * chartRow) := by rw [hchart]
    _ = _ := reinsert_chart_sign s₀ s₁ det chartRow hs

/- At the evaluation point the moving frame belongs to the variable
   metric. Use its inverse columns to recover the coordinate covector
   paired against an arbitrary scalar test differential. -/
private theorem physical_pairing
    (E : Fin 4 → Model 4) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (y : Model 4) (h : Model 4 →L[ℝ] ℝ) :
    let C : Matrix (Fin 4) (Fin 4) ℝ := fun i k => (E k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Y := fun i : Fin 4 => ∑ k : Fin 4, C⁻¹ k i * y k;
    Cᵀ * G * C = 1 →
      (∑ i : Fin 4, ∑ j : Fin 4, G⁻¹ i j * Y j * h (b i)) =
        ⟪y, (WithLp.toLp 2 (fun i : Fin 4 => h (E i)) : Model 4)⟫_ℝ := by
  intro C b Y hGram
  obtain ⟨_, _, _, _, hpair, _⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      E G hGram y
  exact (hpair h).symm

/- Only the equality on K enters the integrals. Neither arbitrary
   extension outside K needs to be integrable for unrestricted volume. -/
private theorem transport_integral
    (K : Set (Model 4)) (hK : MeasurableSet K)
    (f g : Model 4 → ℝ) (c : ℝ)
    (h : ∀ w ∈ K, g w = c * f w)
    (hf : Integrable f (volume.restrict K)) :
    Integrable g (volume.restrict K) ∧
    (∫ w in K, g w) = c * (∫ w in K, f w) := by
  have heq : g =ᵐ[volume.restrict K] (fun w => c * f w) := by
    filter_upwards [ae_restrict_mem (μ := volume) hK] with w hw
    exact h w hw
  refine ⟨(hf.const_mul c).congr heq.symm, ?_⟩
  calc
    (∫ w in K, g w) = ∫ w in K, c * f w := integral_congr_ae heq
    _ = c * (∫ w in K, f w) := by rw [integral_const_mul]

private theorem zero_moment
    (K : Set (Model 4)) (hK : MeasurableSet K)
    (J J' : Model 4 → ℝ) (det : ℝ)
    (h : ∀ w ∈ K, J' w = |det| * J w)
    (hi : Integrable J (volume.restrict K))
    (hz : (∫ w in K, J w) = 0) :
    Integrable J' (volume.restrict K) ∧ (∫ w in K, J' w) = 0 := by
  obtain ⟨hi', he⟩ := transport_integral K hK J J' |det| h hi
  refine ⟨hi', ?_⟩
  rw [he, hz, mul_zero]

private theorem exterior_moment
    (K : Set (Model 4)) (hK : MeasurableSet K)
    (T T' m : Model 4 → ℝ) (s₀ s₁ det : ℝ)
    (h : ∀ w ∈ K, T' w = (s₀ * s₁ * det) * T w)
    (hi : Integrable T (volume.restrict K))
    (he : (∫ w in K, T w) = -(∫ w in K, m w)) :
    Integrable T' (volume.restrict K) ∧
    (∫ w in K, T' w) = -(s₀ * s₁ * det) * (∫ w in K, m w) := by
  obtain ⟨hi', ht⟩ := transport_integral K hK T T' (s₀ * s₁ * det) h hi
  refine ⟨hi', ?_⟩
  rw [ht, he, mul_neg, neg_mul]

theorem one_fixed_center_transports_the_two_weak_scalar_moments_with_their_signs :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (u i)];
  let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun V i k => (V k).ofLp i;
  let Q := fun (v : Fin 4 → Model 4)
      (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ)
      (w : Model 4) (i : Fin 4) =>
    ψ w * W (extDeriv B w) v i +
      ∑ j : Fin 4, fderiv ℝ ψ w (v j) *
        ((if j = a i then B w ![v (d i),v (u i)] else 0) -
         (if j = d i then B w ![v (a i),v (u i)] else 0) +
         (if j = u i then B w ![v (a i),v (d i)] else 0));
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ) (ρ₀ : ℝ),
    let D := mat F;
    Dᵀ * A * D = 1 → |D.det| * ρ₀ = 1 →
    ∀ U : Set (Model 4), IsOpen U → ∀ K : Set (Model 4), K ⊆ U →
    ∀ (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ),
      ContDiffOn ℝ ∞ B U → ContDiff ℝ ∞ ψ →
    ∀ (ρ : Model 4 → ℝ) (G : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
      (E : Model 4 → Fin 4 → Model 4) (y : Model 4 → Model 4),
      (∀ w ∈ K, (mat (E w))ᵀ * G w * mat (E w) = 1) →
    ∀ (s₀ s₁ : ℝ) (m : Model 4 → ℝ), s₁ = 1 ∨ s₁ = -1 →
      let ν := volume.restrict K;
      let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (mat (E w))⁻¹ k i * y w k;
      let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
      let H := fun (w : Model 4) (i j : Fin 4) =>
        |D.det| * ρ w * (D⁻¹ * (G w)⁻¹ * (D⁻¹)ᵀ) j i;
      let dψ := fun w : Model 4 =>
        (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (E w i)) : Model 4);
      let J := fun w => ρ w * ⟪y w, dψ w⟫_ℝ;
      let T := fun w => s₁ * (∑ i : Fin 4, Y w i * Q b B ψ w i);
      MeasurableSet K → Integrable J ν → (∫ w, J w ∂ν) = 0 →
      Integrable T ν → Integrable m ν → (∫ w, T w ∂ν) = -(∫ w, m w ∂ν) →
      let J' := fun w => ∑ i : Fin 4, Z w i *
        (∑ j : Fin 4, H w i j * fderiv ℝ ψ w (F j));
      let T' := fun w => s₀ * (∑ i : Fin 4, Z w i * Q F B ψ w i);
      (∀ w ∈ K, J' w = |D.det| * J w ∧ T' w = (s₀ * s₁ * D.det) * T w) ∧
      Integrable J' ν ∧ (∫ w, J' w ∂ν) = 0 ∧ Integrable T' ν ∧
      (∫ w, T' w ∂ν) = -(s₀ * s₁ * D.det) * (∫ w, m w ∂ν) := by
  intro b a d u W mat Q F A ρ₀ D hGram hvol U hU K hsub B ψ hB hψ
    ρ G E y hE s₀ s₁ m hs ν Y Z H dψ J T hK hiJ hz hiT _hiM he J' T'
  obtain ⟨_, hread⟩ :=
    OriginalTheFrozenCenterReadsTheMetricDivergenceAndEveryThreeFormTogether.the_frozen_center_reads_the_metric_divergence_and_every_three_form_together
      F A hGram ρ₀ hvol
  have hpoint (w : Model 4) (hw : w ∈ K) :
      J' w = |D.det| * J w ∧ T' w = (s₀ * s₁ * D.det) * T w := by
    obtain ⟨_, hdiv, hthree⟩ := hread (Y w)
    constructor
    · have hp :
          (∑ i : Fin 4, ∑ j : Fin 4, (G w)⁻¹ i j * Y w j * fderiv ℝ ψ w (b i)) =
            ⟪y w, dψ w⟫_ℝ :=
        physical_pairing (E w) (G w) (y w) (fderiv ℝ ψ w) (hE w hw)
      calc
        J' w = |D.det| * (ρ w *
            (∑ i : Fin 4, ∑ j : Fin 4, (G w)⁻¹ i j * Y w j * fderiv ℝ ψ w (b i))) :=
          hdiv (G w) (ρ w) (fderiv ℝ ψ w)
        _ = |D.det| * J w :=
          congrArg (fun t => |D.det| * (ρ w * t)) hp
    · let R := extDeriv (fun q => ψ q • B q) w
      have hf : (∑ i : Fin 4, Z w i * W R F i) =
          ∑ i : Fin 4, Z w i * Q F B ψ w i :=
        contract_product U hU B ψ hB hψ w (hsub hw) a d u F (Z w)
      have hb : (∑ i : Fin 4, Y w i * W R b i) =
          ∑ i : Fin 4, Y w i * Q b B ψ w i :=
        contract_product U hU B ψ hB hψ w (hsub hw) a d u b (Y w)
      exact signed_contraction s₀ s₁ D.det hs _ _ _ _ hf hb (hthree R)
  obtain ⟨hiJ', hz'⟩ :=
    zero_moment K hK J J' D.det (fun w hw => (hpoint w hw).1) hiJ hz
  obtain ⟨hiT', he'⟩ :=
    exterior_moment K hK T T' m s₀ s₁ D.det (fun w hw => (hpoint w hw).2) hiT he
  exact ⟨hpoint, hiJ', hz', hiT', he'⟩

private theorem checkedExpected :
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let a : Fin 4 → Fin 4 := ![1,0,0,0];
  let d : Fin 4 → Fin 4 := ![2,3,1,2];
  let u : Fin 4 → Fin 4 := ![3,2,3,1];
  let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
    B ![f (a i),f (d i),f (u i)];
  let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun V i k => (V k).ofLp i;
  let Q := fun (v : Fin 4 → Model 4)
      (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ)
      (w : Model 4) (i : Fin 4) =>
    ψ w * W (extDeriv B w) v i +
      ∑ j : Fin 4, fderiv ℝ ψ w (v j) *
        ((if j = a i then B w ![v (d i),v (u i)] else 0) -
         (if j = d i then B w ![v (a i),v (u i)] else 0) +
         (if j = u i then B w ![v (a i),v (d i)] else 0));
  ∀ (F : Fin 4 → Model 4) (A : Matrix (Fin 4) (Fin 4) ℝ) (ρ₀ : ℝ),
    let D := mat F;
    Dᵀ * A * D = 1 → |D.det| * ρ₀ = 1 →
    ∀ U : Set (Model 4), IsOpen U → ∀ K : Set (Model 4), K ⊆ U →
    ∀ (B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (ψ : Model 4 → ℝ),
      ContDiffOn ℝ ∞ B U → ContDiff ℝ ∞ ψ →
    ∀ (ρ : Model 4 → ℝ) (G : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
      (E : Model 4 → Fin 4 → Model 4) (y : Model 4 → Model 4),
      (∀ w ∈ K, (mat (E w))ᵀ * G w * mat (E w) = 1) →
    ∀ (s₀ s₁ : ℝ) (m : Model 4 → ℝ), s₁ = 1 ∨ s₁ = -1 →
      let ν := volume.restrict K;
      let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (mat (E w))⁻¹ k i * y w k;
      let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
      let H := fun (w : Model 4) (i j : Fin 4) =>
        |D.det| * ρ w * (D⁻¹ * (G w)⁻¹ * (D⁻¹)ᵀ) j i;
      let dψ := fun w : Model 4 =>
        (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (E w i)) : Model 4);
      let J := fun w => ρ w * ⟪y w, dψ w⟫_ℝ;
      let T := fun w => s₁ * (∑ i : Fin 4, Y w i * Q b B ψ w i);
      MeasurableSet K → Integrable J ν → (∫ w, J w ∂ν) = 0 →
      Integrable T ν → Integrable m ν → (∫ w, T w ∂ν) = -(∫ w, m w ∂ν) →
      let J' := fun w => ∑ i : Fin 4, Z w i *
        (∑ j : Fin 4, H w i j * fderiv ℝ ψ w (F j));
      let T' := fun w => s₀ * (∑ i : Fin 4, Z w i * Q F B ψ w i);
      (∀ w ∈ K, J' w = |D.det| * J w ∧ T' w = (s₀ * s₁ * D.det) * T w) ∧
      Integrable J' ν ∧ (∫ w, J' w ∂ν) = 0 ∧ Integrable T' ν ∧
      (∫ w, T' w ∂ν) = -(s₀ * s₁ * D.det) * (∫ w, m w ∂ν) := one_fixed_center_transports_the_two_weak_scalar_moments_with_their_signs

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedCenterTransportsTheTwoWeakScalarMomentsWithTheirSigns

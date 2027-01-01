import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorJetStep
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorBound

/-!
All original covariant jets of the actual adjoint tensor commutator satisfy
the genuine Leibniz derivative-budget bound. The finite convolution records
each choice of which original factor is differentiated; its order-j terms
always have factor orders adding to j. It never demands j derivatives on
both factors at once. Every norm below is the literal original metric jet norm.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev

/-- The finite Leibniz convolution, retaining the exact derivative budget. -/
def nativeLeibnizConvolution : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0,A,B => A 0 * B 0
  | j+1,A,B => nativeLeibnizConvolution j (fun i => A (i+1)) B +
      nativeLeibnizConvolution j A (fun i => B (i+1))

/-- Only products whose two orders add to j enter the finite convolution. -/
theorem nativeLeibnizConvolution_bound (j : ℕ) (A B : ℕ → ℝ) (c : ℝ)
    (h : ∀ i k : ℕ, i+k=j → A i * B k ≤ c) :
    nativeLeibnizConvolution j A B ≤ (2 : ℝ)^j * c := by
  induction j generalizing A B with
  | zero => simpa only [nativeLeibnizConvolution,pow_zero,one_mul] using h 0 0 rfl
  | succ j ih =>
      have hleft := ih (fun i => A (i+1)) B (by
        intro i k hik
        exact h (i+1) k (by omega))
      have hright := ih A (fun k => B (k+1)) (by
        intro i k hik
        exact h i (k+1) (by omega))
      calc
        _ ≤ (2 : ℝ)^j * c + (2 : ℝ)^j * c := add_le_add hleft hright
        _ = _ := by rw [pow_succ]; ring

theorem nativeLeibnizConvolution_nonneg (j : ℕ) (A B : ℕ → ℝ)
    (h : ∀ i k : ℕ, i+k=j → 0 ≤ A i * B k) :
    0 ≤ nativeLeibnizConvolution j A B := by
  induction j generalizing A B with
  | zero => exact h 0 0 rfl
  | succ j ih =>
      apply add_nonneg
      · exact ih (fun i => A (i+1)) B (fun i k hik => h (i+1) k (by omega))
      · exact ih A (fun k => B (k+1)) (fun i k hik => h i (k+1) (by omega))

theorem nativeLeibnizConvolution_symmetric (j : ℕ) (A B : ℕ → ℝ) :
    nativeLeibnizConvolution j A B = nativeLeibnizConvolution j B A := by
  induction j generalizing A B with
  | zero => exact mul_comm _ _
  | succ j ih =>
      change nativeLeibnizConvolution j (fun i => A (i+1)) B +
        nativeLeibnizConvolution j A (fun i => B (i+1)) =
        nativeLeibnizConvolution j (fun i => B (i+1)) A +
          nativeLeibnizConvolution j B (fun i => A (i+1))
      calc
        _ = nativeLeibnizConvolution j B (fun i => A (i+1)) +
            nativeLeibnizConvolution j (fun i => B (i+1)) A :=
          congrArg₂ (fun x y : ℝ => x+y) (ih (fun i => A (i+1)) B)
            (ih A (fun i => B (i+1)))
        _ = _ := add_comm _ _

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

theorem nativeOriginalWeightedJet_zero_norm {p : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (weight : ASDGeometry.Complement G → ℝ)
      (q : ASDGeometry.Complement G),
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis weight a 0 q‖ =
      ‖weightedTensor AdjointModel g ASDDomains.coefficientBasis weight a q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha weight q
  exact (congrArg (fun f => ‖f q‖)
    (nativeSmoothTensorJet_weighted_eq AdjointModel ASDDomains.coefficientBasis
      g Dref.val Dref.property.1 a ha weight 0)).symm

/-- Actual all-order product estimate. The recursive sum contains precisely
the allowable derivative allocations, using only the original factors. -/
theorem nativeTensorCommutator_allJet_norm_bound (j : ℕ) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {p r : ℕ} (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
      (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b)
      (q : ASDGeometry.Complement G),
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
      (nativeTensorCommutator E a b) j q‖ ≤
      2 * nativeLeibnizConvolution j
        (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖)
        (fun k => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  induction j with
  | zero =>
      intro p r a b ha hb q
      simp only [nativeLeibnizConvolution]
      rw [nativeOriginalWeightedJet_zero_norm E J g Aref Dref
          (nativeTensorCommutator E a b) (nativeTensorCommutator_smooth E J a b ha hb),
        nativeOriginalWeightedJet_zero_norm E J g Aref Dref a ha,
        nativeOriginalWeightedJet_zero_norm E J g Aref Dref b hb]
      simpa only [mul_assoc] using nativeTensorCommutator_coefficient_norm_bound E J g a b q
  | succ j ih =>
      intro p r a b ha hb q
      let da := nativeCovariantTensor AdjointModel g Dref.val a ha
      let db := nativeCovariantTensor AdjointModel g Dref.val b hb
      have hda : SmoothTensor AdjointModel da :=
        nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
          Dref.property.1 a ha
      have hdb : SmoothTensor AdjointModel db :=
        nativeCovariantTensor_smooth AdjointModel ASDDomains.coefficientBasis g Dref.val
          Dref.property.1 b hb
      have hleft := ih da b hda hb q
      have hright := ih a db ha hdb q
      have hleftShift :
          (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) da i q‖) =
          (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) a (i+1) q‖) := by
        funext i
        exact nativeWeightedJet_nativeCovariantTensor_norm AdjointModel ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 a ha (fun _ => 1) i q
      have hrightShift :
          (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) db i q‖) =
          (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
            (fun _ => 1) b (i+1) q‖) := by
        funext i
        exact nativeWeightedJet_nativeCovariantTensor_norm AdjointModel ASDDomains.coefficientBasis
          g Dref.val Dref.property.1 b hb (fun _ => 1) i q
      have hstep := nativeTensorCommutator_weightedJet_succ_norm_le E J g Aref Dref
        a b ha hb (fun _ => 1) j q
      calc
        _ ≤ ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
              (fun _ => 1) (nativeTensorCommutator E da b) j q‖ +
            ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
              (fun _ => 1) (nativeTensorCommutator E a db) j q‖ := hstep
        _ ≤ _ := add_le_add hleft hright
        _ = _ := by
          rw [hleftShift,hrightShift]
          dsimp only [nativeLeibnizConvolution]
          ring

/-- A coarse finite constant after supplying exactly the order-compatible
factor products. This form can be integrated using the genuine Sobolev
product estimates without adding any missing analytic conclusion as input. -/
theorem nativeTensorCommutator_allJet_budget_bound (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b)
      (q : ASDGeometry.Complement G) (c : ℝ),
    (∀ i k : ℕ, i+k=j →
      ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a i q‖ *
        ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b k q‖ ≤ c) →
    ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
      (nativeTensorCommutator E a b) j q‖ ≤ (2 : ℝ)^(j+1) * c := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q c h
  calc
    _ ≤ 2 * nativeLeibnizConvolution j
        (fun i => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖)
        (fun k => ‖weightedJet AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) :=
      nativeTensorCommutator_allJet_norm_bound E J g Aref Dref j a b ha hb q
    _ ≤ 2 * ((2 : ℝ)^j * c) :=
      mul_le_mul_of_nonneg_left (nativeLeibnizConvolution_bound j _ _ c h) (by norm_num)
    _ = _ := by rw [pow_succ]; ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

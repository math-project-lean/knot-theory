import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
import KnotHolonomy.ProofExecution20261113.OriginalReflectedJetsHaveTheirActualSymmetricMollification

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallCapHasItsActualSmoothCore

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
  (E E3 half reflect reflectedSlot reflectionSign atBoundary flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
  (E4 V boundaryCap flatCollar extendedStrip)
open OriginalReflectedJetsHaveTheirActualSymmetricMollification (radius)

def ExpectedActualSmoothBallCapCore : Prop :=
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let μhalf := (volume : Measure E).restrict half
  let σ₀ : Measure E3 := volume
  let b := S4StereographicMetric.basis
  let dc := fun (f : E → ℝ) (k : Fin 4) (x : E) => fderiv ℝ f x (flatBasis k)
  ∃ η : ℕ → E → ℝ,
    (∀ n, ContDiff ℝ ∞ (η n) ∧ HasCompactSupport (η n) ∧
      tsupport (η n) ⊆ Metric.closedBall (0 : E) (radius n) ∧
      (∀ y : E, 0 ≤ η n y ∧ η n (reflect y) = η n y) ∧
      (∫ y : E, η n y) = 1) ∧
      ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
        let U := Lp V p μ
        let B₀ := Lp V p σ
        let Jets := U × (Fin 4 → U)
        let agrees := fun (a : Jets) (F : E4 → V) =>
          (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
          ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
        ∀ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
          (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
            (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) →
          (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
            (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
            Tendsto v atTop (nhds a)) →
          ∀ (a : Fin 4 → X),
            (fun θ : S => ∑ i : Fin 4, (θ : E4) i • tr (a i) θ) =ᵐ[σ] (0 : S → V) →
            ∀ (axis : Fin 4) (side : Bool) (χ : E → ℝ),
              ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ extendedStrip →
              let φ := flatCollar axis side
              let T := fun (j i : Fin 4) (x : E) => fderiv ℝ φ x (flatBasis j) i
              let val := fun (j : Fin 4) (x : E) =>
                χ x • (∑ i : Fin 4, T j i x • (a i).val.1 (φ x))
              let jet := fun (k j : Fin 4) (x : E) =>
                dc χ k x • (∑ i : Fin 4, T j i x • (a i).val.1 (φ x)) +
                  χ x • (∑ i : Fin 4, (dc (T j i) k x • (a i).val.1 (φ x) +
                    T j i x • (∑ l : Fin 4, T k l x • (a i).val.2 l (φ x))))
              let trace := fun (j : Fin 4) (z : E3) =>
                letI : Decidable (boundaryCap axis side z ∈ Metric.sphere (0 : E4) 1) :=
                  Classical.propDecidable _
                if h : boundaryCap axis side z ∈ Metric.sphere (0 : E4) 1 then
                  χ (atBoundary z) •
                    (∑ i : Fin 4, T j i (atBoundary z) • tr (a i) ⟨boundaryCap axis side z, h⟩)
                else 0
              let K' := tsupport χ ∪ reflect '' (tsupport χ)
              let F := fun i => reflectedSlot (reflectionSign i) (val i)
              let G := fun j i => reflectedSlot (reflectionSign j * reflectionSign i) (jet j i)
              let smoothRead := fun (f : E → V) (n : ℕ) (x : E) => ∫ y : E, η n y • f (x - y)
              let Fₙ := fun n i => smoothRead (F i) n
              let Jₙ := fun n j i => smoothRead (G j i) n
              ∃ (hF : ∀ i, MemLp (F i) p volume) (hG : ∀ j i, MemLp (G j i) p volume),
                (trace 0 =ᵐ[σ₀] (0 : E3 → V)) ∧
                (∀ i, F i =ᵐ[μhalf] val i) ∧
                (∀ j i, G j i =ᵐ[μhalf] jet j i) ∧
                (∀ n i, ContDiff ℝ ∞ (Fₙ n i) ∧ HasCompactSupport (Fₙ n i) ∧
                  tsupport (Fₙ n i) ⊆ K' + Metric.closedBall (0 : E) (radius n) ∧
                  ∀ x : E, Fₙ n i (reflect x) = reflectionSign i • Fₙ n i x) ∧
                (∀ n j i, ContDiff ℝ ∞ (Jₙ n j i) ∧ HasCompactSupport (Jₙ n j i) ∧
                  tsupport (Jₙ n j i) ⊆ K' + Metric.closedBall (0 : E) (radius n) ∧
                  ∀ x : E, fderiv ℝ (Fₙ n i) x (flatBasis j) = Jₙ n j i x) ∧
                (∀ n (z : E3), Fₙ n 0 (atBoundary z) = 0) ∧
                ∃ (f : ℕ → Fin 4 → Lp V p volume) (g : ℕ → Fin 4 → Fin 4 → Lp V p volume),
                  (∀ n i, (fun x : E => f n i x) =ᵐ[volume] Fₙ n i) ∧
                  (∀ n j i, (fun x : E => g n j i x) =ᵐ[volume] Jₙ n j i) ∧
                  Tendsto f atTop (𝓝 (fun i => (hF i).toLp (F i))) ∧
                  Tendsto g atTop (𝓝 (fun j i => (hG j i).toLp (G j i)))

open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows
  (the_same_normal_zero_ball_jets_have_their_actual_flat_cap_rows)
open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection
  (the_original_flat_collar_reflection_preserves_its_volume_and_directions
    the_same_normal_zero_half_space_field_has_its_actual_reflected_weak_jets)
open OriginalReflectedJetsHaveTheirActualSymmetricMollification
  (the_same_reflected_weak_jets_have_their_actual_symmetric_mollification)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem the_same_normal_zero_ball_cap_has_its_actual_smooth_core :
    ExpectedActualSmoothBallCapCore := by
  obtain ⟨η, hη, hMollify⟩ := the_same_reflected_weak_jets_have_their_actual_symmetric_mollification.{0}
  refine ⟨η, hη, ?_⟩
  dsimp only
  intro p _ hp X tr hTrace hDense a hNormal axis side χ hχ hχc hχs
  obtain ⟨hVal, hJet, hWeak, hTraceZero, hValSupport, hJetSupport⟩ :=
    the_same_normal_zero_ball_jets_have_their_actual_flat_cap_rows
      p hp X tr hTrace hDense a hNormal axis side χ hχ hχc hχs
  obtain ⟨hF, hG, hWhole, _, _, hSupport⟩ :=
    the_same_normal_zero_half_space_field_has_its_actual_reflected_weak_jets
      V p hp _ _ _ hVal hJet hWeak hTraceZero
  obtain ⟨hFs, hGs⟩ := hSupport (tsupport χ) hχc hValSupport hJetSupport
  have hR : Continuous reflect :=
    the_original_flat_collar_reflection_preserves_its_volume_and_directions.2.1.continuous
  have hK : IsCompact (tsupport χ ∪ reflect '' (tsupport χ)) :=
    hχc.union (hχc.image hR)
  refine ⟨fun i => (hF i).1, fun j i => (hG j i).1,
    hTraceZero, fun i => (hF i).2.1, fun j i => (hG j i).2.1, ?_⟩
  exact hMollify V p hp _ hK _ _ (fun i => (hF i).1) (fun j i => (hG j i).1)
    (fun i => ⟨(hFs i).1, (hF i).2.2.1⟩) (fun j i => (hGs j i).1) hWhole

#print axioms the_same_normal_zero_ball_cap_has_its_actual_smooth_core


end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroBallCapHasItsActualSmoothCore

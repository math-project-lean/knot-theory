import KnotHolonomy.ProofExecution20261113.OriginalScalarKernelClosesItsActualAxisExteriorCyclicReads
import KnotHolonomy.ProofExecution20261113.OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

open OriginalScalarHodgeHasItsActualCompactRestriction
open OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarKernelHasItsActualCoverHodgeDistributionalClosure

universe u


/-- Signed chart rows in physical pair order (01,02,03,23,31,12). -/
def signedDerivativeCycle (v : Fin 6 → Fin 4 → ℝ) (r : Fin 4) : ℝ :=
  (![v 3 1 + v 4 2 + v 5 3, -v 3 0 - v 1 3 + v 2 2,
    -v 4 0 - v 2 1 + v 0 3, -v 5 0 - v 0 2 + v 1 1] : Fin 4 → ℝ) r

/-- The coefficient test for exterior differentiation in the actual cover basis.
The distributional derivative pairs with the negative integral of this density. -/
def coordinateExteriorTestDensity (v : Fin 6 → Model 4 → ℝ) (r : Fin 4)
    (ψ : Model 4 → ℝ) (z : Model 4) : ℝ :=
  signedDerivativeCycle
    (fun i k => fderiv ℝ ψ z (EuclideanSpace.basisFun (Fin 4) ℝ k) * v i z) r

private theorem signed_cycle_const_mul (s : ℝ) (v : Fin 6 → Fin 4 → ℝ) (r : Fin 4) :
    signedDerivativeCycle (fun i k => s * v i k) r = s * signedDerivativeCycle v r := by
  fin_cases r <;> simp [signedDerivativeCycle] <;> ring

private theorem signed_cycle_neg (v : Fin 6 → Fin 4 → ℝ) (r : Fin 4) :
    signedDerivativeCycle (fun i k => -v i k) r = -signedDerivativeCycle v r := by
  fin_cases r <;> simp [signedDerivativeCycle] <;> ring

private theorem integrable_signed_cycle {V : Measure (Model 4)}
    (v : Fin 6 → Fin 4 → Model 4 → ℝ) (h : ∀ i k, Integrable (v i k) V) (r : Fin 4) :
    Integrable (fun z => signedDerivativeCycle (fun i k => v i k z) r) V := by
  fin_cases r
  · exact ((h 3 1).add (h 4 2)).add (h 5 3)
  · exact ((h 3 0).neg.sub (h 1 3)).add (h 2 2)
  · exact ((h 4 0).neg.sub (h 2 1)).add (h 0 3)
  · exact ((h 5 0).neg.sub (h 0 2)).add (h 1 1)

private theorem integral_signed_cycle {V : Measure (Model 4)}
    (v : Fin 6 → Fin 4 → Model 4 → ℝ) (h : ∀ i k, Integrable (v i k) V) (r : Fin 4) :
    (∫ z, signedDerivativeCycle (fun i k => v i k z) r ∂V) =
      signedDerivativeCycle (fun i k => ∫ z, v i k z ∂V) r := by
  fin_cases r
  · change (∫ z, (v 3 1 z + v 4 2 z) + v 5 3 z ∂V) =
      ((∫ z, v 3 1 z ∂V) + (∫ z, v 4 2 z ∂V)) + (∫ z, v 5 3 z ∂V)
    rw [integral_add (f := fun z => v 3 1 z + v 4 2 z) ((h 3 1).add (h 4 2)) (h 5 3), integral_add (h 3 1) (h 4 2)]
  · change (∫ z, (-v 3 0 z - v 1 3 z) + v 2 2 z ∂V) =
      (-(∫ z, v 3 0 z ∂V) - (∫ z, v 1 3 z ∂V)) + (∫ z, v 2 2 z ∂V)
    rw [integral_add (f := fun z => -v 3 0 z - v 1 3 z) ((h 3 0).neg.sub (h 1 3)) (h 2 2),
      integral_sub (f := fun z => -v 3 0 z) (h 3 0).neg (h 1 3), integral_neg]
  · change (∫ z, (-v 4 0 z - v 2 1 z) + v 0 3 z ∂V) =
      (-(∫ z, v 4 0 z ∂V) - (∫ z, v 2 1 z ∂V)) + (∫ z, v 0 3 z ∂V)
    rw [integral_add (f := fun z => -v 4 0 z - v 2 1 z) ((h 4 0).neg.sub (h 2 1)) (h 0 3),
      integral_sub (f := fun z => -v 4 0 z) (h 4 0).neg (h 2 1), integral_neg]
  · change (∫ z, (-v 5 0 z - v 0 2 z) + v 1 1 z ∂V) =
      (-(∫ z, v 5 0 z ∂V) - (∫ z, v 0 2 z ∂V)) + (∫ z, v 1 1 z ∂V)
    rw [integral_add (f := fun z => -v 5 0 z - v 0 2 z) ((h 5 0).neg.sub (h 0 2)) (h 1 1),
      integral_sub (f := fun z => -v 5 0 z) (h 5 0).neg (h 0 2), integral_neg]

private theorem signed_cycle_weak_boundary_vanishes {V : Measure (Model 4)}
    (p q : Fin 6 → Fin 4 → Model 4 → ℝ)
    (hP : ∀ i k, Integrable (p i k) V) (hQ : ∀ i k, Integrable (q i k) V)
    (hWeak : ∀ i k, (∫ z, q i k z ∂V) = -(∫ z, p i k z ∂V))
    (r : Fin 4) (hClosed : (∫ z, signedDerivativeCycle (fun i k => q i k z) r ∂V) = 0) :
    Integrable (fun z => signedDerivativeCycle (fun i k => p i k z) r) V ∧
      (∫ z, signedDerivativeCycle (fun i k => p i k z) r ∂V) = 0 := by
  have hEq : (fun i k => ∫ z, q i k z ∂V) = fun i k => -(∫ z, p i k z ∂V) :=
    funext fun i => funext (hWeak i)
  rw [integral_signed_cycle q hQ r, hEq, signed_cycle_neg] at hClosed
  refine ⟨integrable_signed_cycle p hP r, ?_⟩
  rw [integral_signed_cycle p hP r]
  exact neg_eq_zero.mp hClosed

def ExpectedWholeB4435N : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  let _expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let a₃ := (![1,0,0,0] : Fin 4 → Fin 4);
  let b₃ := (![2,3,1,2] : Fin 4 → Fin 4);
  let c₃ := (![3,2,3,1] : Fin 4 → Fin 4);
  let _W := fun (v : V₃) (i : Fin 4) =>
    v (a₃ i,b₃ i,c₃ i) + v (b₃ i,c₃ i,a₃ i) + v (c₃ i,a₃ i,b₃ i);
  let signedCycle := fun (a : Fin 6 → Fin 4 → ℝ) (r : Fin 4) =>
    (![a 3 1 + a 4 2 + a 5 3, -a 3 0 - a 1 3 + a 2 2,
      -a 4 0 - a 2 1 + a 0 3, -a 5 0 - a 0 2 + a 1 1] : Fin 4 → ℝ) r;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
          let C := (S.atlas.charts s).chart;
          let U := ASDGeometry.uniformizingSource G ν C;
          let D := ASDAdjoint.OffAxisSource (G := G) ν C;
          let φ := ASDAdjoint.coverPoint ν C;
          let j := ASDAdjoint.coverTangent ν C;
          let coverMap := ASDGeometry.uniformizingMap G ν C;
          let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s);
          let μc := chartMeasure U ρ;
          let V := (volume : Measure (Model 4));
          let b := EuclideanSpace.basisFun (Fin 4) ℝ;
          ∀ (T : ℝ) (N₀ : Set M), IsOpen N₀ → Completion.surfaceMap disk s ∈ N₀ →
            N₀ ⊆ originalCompletionCompactBody disk T →
              ∃ W₀ : Set M, IsOpen W₀ ∧ Completion.surfaceMap disk s ∈ W₀ ∧
                W₀ ⊆ C.chart.target ∩ N₀ ∧
                ∃ (O Q : Set M) (χ : M → ℝ) (Cut : X →L[ℝ] X),
                  let L := U ∩ coverMap ⁻¹' Q;
                  IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                  IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                  (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                  ∃ (R : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
                    (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
                    (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
                    (∀ (x : X) (i : Fin 6), (fun z => R i x z) =ᵐ[μc] fun z => E0 i x z) ∧
                    (∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      Integrable (fun z => ψ z * E1 i k x z) V ∧
                      Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
                      (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V)) ∧
                    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
                      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
                    let gram := CovariantSobolev.metricGram gc;
                    ∃ σ : Model 4 → ℝ,
                      ContDiffOn ℝ ∞ σ U ∧
                      (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
                      (∀ z : D, σ z.val =
                        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
                          then (1 : ℝ) else -1) ∧
                      (∀ z : Model 4, (gram z).PosDef) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X)
                          (f : ℕ → Fin 6 → Model 4 → ℝ),
                          (∀ n, (y n).val = graph (β n) ∧
                            (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                          (∀ (n : ℕ) (i : Fin 6), ContDiff ℝ ∞ (f n i) ∧
                            tsupport (f n i) ⊆ L ∧
                            ((fun z => R i (y n) z) =ᵐ[μc] f n i) ∧
                            ((fun z => E0 i (y n) z) =ᵐ[V] f n i) ∧
                            (∀ k : Fin 4, (fun z => E1 i k (y n) z) =ᵐ[V]
                              fun z => fderiv ℝ (f n i) z (b k))) ∧
                          (∀ (n : ℕ),
                            ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                              ContDiffOn ℝ ∞ lift U ∧
                              (∀ z : D, ∀ v : Fin 2 → Model 4,
                                lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧

                                (∀ i : Fin 6, EqOn (f n i)
                                  (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) ∧
                                ∀ z ∈ U, ∀ r : Fin 4,
                                  extDeriv lift z ![b (a₃ r), b (b₃ r), b (c₃ r)] =
                                    signedCycle (fun i k => fderiv ℝ (f n i) z (b k)) r) ∧
                          let W := U ∩ coverMap ⁻¹' O;
                          V (W ∩ {z | ASDGeometry.normalProjection z = 0}) = 0 ∧
                          (∀ᵐ z ∂V, z ∈ W → ∀ r : Fin 4,
                            signedCycle (fun i k => E1 i k x z) r = 0) ∧
                          (∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                            (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0) ∧
                          let a := fun (i : Fin 6) z => E0 i x z;
                          let aStar := fun (i : Fin 6) z => actualCoverStar σ gram a i z;
                          (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
                            f n i z = actualCoverStar σ gram (f n) i z) ∧
                          (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
                          (∀ᵐ z ∂V, ∀ i : Fin 6, a i z = aStar i z) ∧
                          (∀ (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                            ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                            Integrable (fun z => fderiv ℝ ψ z (b k) * aStar i z) V ∧
                            (∫ z, ψ z * E1 i k x z ∂V) =
                              -(∫ z, fderiv ℝ ψ z (b k) * aStar i z ∂V)) ∧
                          ∀ (r : Fin 4) (ψ : Model 4 → ℝ),
                            ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
                            Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r) V ∧
                            (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r ∂V) = 0 ∧
                            Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r) V ∧
                            (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r ∂V) = 0

/-- Both the original cut graph value and its actual cover Hodge dual are distributionally closed on the same plateau. -/
theorem the_same_original_scalar_kernel_is_distributionally_closed_with_its_actual_cover_hodge :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  let _expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let a₃ := (![1,0,0,0] : Fin 4 → Fin 4);
  let b₃ := (![2,3,1,2] : Fin 4 → Fin 4);
  let c₃ := (![3,2,3,1] : Fin 4 → Fin 4);
  let _W := fun (v : V₃) (i : Fin 4) =>
    v (a₃ i,b₃ i,c₃ i) + v (b₃ i,c₃ i,a₃ i) + v (c₃ i,a₃ i,b₃ i);
  let signedCycle := fun (a : Fin 6 → Fin 4 → ℝ) (r : Fin 4) =>
    (![a 3 1 + a 4 2 + a 5 3, -a 3 0 - a 1 3 + a 2 2,
      -a 4 0 - a 2 1 + a 0 3, -a 5 0 - a 0 2 + a 1 1] : Fin 4 → ℝ) r;
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
          let C := (S.atlas.charts s).chart;
          let U := ASDGeometry.uniformizingSource G ν C;
          let D := ASDAdjoint.OffAxisSource (G := G) ν C;
          let φ := ASDAdjoint.coverPoint ν C;
          let j := ASDAdjoint.coverTangent ν C;
          let coverMap := ASDGeometry.uniformizingMap G ν C;
          let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s);
          let μc := chartMeasure U ρ;
          let V := (volume : Measure (Model 4));
          let b := EuclideanSpace.basisFun (Fin 4) ℝ;
          ∀ (T : ℝ) (N₀ : Set M), IsOpen N₀ → Completion.surfaceMap disk s ∈ N₀ →
            N₀ ⊆ originalCompletionCompactBody disk T →
              ∃ W₀ : Set M, IsOpen W₀ ∧ Completion.surfaceMap disk s ∈ W₀ ∧
                W₀ ⊆ C.chart.target ∩ N₀ ∧
                ∃ (O Q : Set M) (χ : M → ℝ) (Cut : X →L[ℝ] X),
                  let L := U ∩ coverMap ⁻¹' Q;
                  IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ Q ∧
                  IsCompact Q ∧ Q ⊆ W₀ ∧ IsCompact L ∧ L ⊆ U ∧ EqOn χ (fun _ => 1) O ∧
                  (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χ q.val • Z x q) ∧
                  ∃ (R : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
                    (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
                    (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
                    (∀ (x : X) (i : Fin 6), (fun z => R i x z) =ᵐ[μc] fun z => E0 i x z) ∧
                    (∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      Integrable (fun z => ψ z * E1 i k x z) V ∧
                      Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
                      (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V)) ∧
                    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
                      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
                    let gram := CovariantSobolev.metricGram gc;
                    ∃ σ : Model 4 → ℝ,
                      ContDiffOn ℝ ∞ σ U ∧
                      (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
                      (∀ z : D, σ z.val =
                        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
                          then (1 : ℝ) else -1) ∧
                      (∀ z : Model 4, (gram z).PosDef) ∧
                      ∀ x : X, δ x = 0 →
                        (∀ᵐ q ∂μ, q.val ∈ O → ∀ i : Fin 4, d (Cut x) q i = 0) ∧
                        ∃ (β γ : ℕ → Core) (y : ℕ → X)
                          (f : ℕ → Fin 6 → Model 4 → ℝ),
                          (∀ n, (y n).val = graph (β n) ∧
                            (Cut (y n)).val = graph (γ n) ∧
                            ∀ q : P, (γ n).val q = χ q.val • (β n).val q) ∧
                          Tendsto y atTop (𝓝 x) ∧
                          Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
                          Tendsto (fun n => d (Cut (y n))) atTop (𝓝 (d (Cut x))) ∧
                          (∀ (n : ℕ) (i : Fin 6), ContDiff ℝ ∞ (f n i) ∧
                            tsupport (f n i) ⊆ L ∧
                            ((fun z => R i (y n) z) =ᵐ[μc] f n i) ∧
                            ((fun z => E0 i (y n) z) =ᵐ[V] f n i) ∧
                            (∀ k : Fin 4, (fun z => E1 i k (y n) z) =ᵐ[V]
                              fun z => fderiv ℝ (f n i) z (b k))) ∧
                          (∀ (n : ℕ),
                            ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                              ContDiffOn ℝ ∞ lift U ∧
                              (∀ z : D, ∀ v : Fin 2 → Model 4,
                                lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧

                                (∀ i : Fin 6, EqOn (f n i)
                                  (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) ∧
                                ∀ z ∈ U, ∀ r : Fin 4,
                                  extDeriv lift z ![b (a₃ r), b (b₃ r), b (c₃ r)] =
                                    signedCycle (fun i k => fderiv ℝ (f n i) z (b k)) r) ∧
                          let W := U ∩ coverMap ⁻¹' O;
                          V (W ∩ {z | ASDGeometry.normalProjection z = 0}) = 0 ∧
                          (∀ᵐ z ∂V, z ∈ W → ∀ r : Fin 4,
                            signedCycle (fun i k => E1 i k x z) r = 0) ∧
                          (∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                            (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0) ∧
                          let a := fun (i : Fin 6) z => E0 i x z;
                          let aStar := fun (i : Fin 6) z => actualCoverStar σ gram a i z;
                          (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
                            f n i z = actualCoverStar σ gram (f n) i z) ∧
                          (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
                          (∀ᵐ z ∂V, ∀ i : Fin 6, a i z = aStar i z) ∧
                          (∀ (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
                            ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                            Integrable (fun z => fderiv ℝ ψ z (b k) * aStar i z) V ∧
                            (∫ z, ψ z * E1 i k x z ∂V) =
                              -(∫ z, fderiv ℝ ψ z (b k) * aStar i z ∂V)) ∧
                          ∀ (r : Fin 4) (ψ : Model 4 → ℝ),
                            ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
                            Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r) V ∧
                            (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * a i z) r ∂V) = 0 ∧
                            Integrable (fun z => signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r) V ∧
                            (∫ z, signedCycle (fun i k => fderiv ℝ ψ z (b k) * aStar i z) r ∂V) = 0 := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A Z
    _expand _a₃ _b₃ _c₃ _W signedCycle hFrames
  obtain ⟨star, Jnative, δ, d, hJ, hδ, hKernel, hMake⟩ :=
    OriginalScalarKernelClosesItsActualAxisExteriorCyclicReads.the_same_original_scalar_kernel_closes_its_actual_axis_exterior_cyclic_reads
      S hFrames
  refine ⟨star, Jnative, δ, d, hJ, hδ, hKernel, ?_⟩
  intro hG s C U D φ j coverMap ρ μc V b T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀, hW₀, hsW₀, hWSub, O, Q, χ, Cut, hO, hsO, hOQ, hQ, hQW, hL, hLU,
    hOne, hValue, R, E0, E1, hJoint, hWeak, hxData⟩ :=
      hMake hG s T N₀ hN₀ hsN₀ hNBody
  obtain ⟨σ, hσ, hSign, hOrient, hGram, hExtend⟩ :=
    OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit.the_same_original_scalar_cover_hodge_survives_its_weak_graph_limit
      S hG s
  refine ⟨W₀, hW₀, hsW₀, hWSub, O, Q, χ, Cut, hO, hsO, hOQ, hQ, hQW, hL, hLU, hOne,
    hValue, R, E0, E1, hJoint, hWeak, σ, hσ, hSign, hOrient, hGram, ?_⟩
  intro x hx
  obtain ⟨hPhys, β, γ, y, f, hSeq, hy, hdy, hdc, hf, hLift, hNull, hCyclic, hClosed⟩ :=
    hxData x hx
  let L := U ∩ coverMap ⁻¹' Q
  let W := U ∩ coverMap ⁻¹' O
  have hSmoothLift (n : ℕ) :
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : D, ∀ v : Fin 2 → Model 4,
          lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧
        ∀ i : Fin 6, EqOn (f n i)
          (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U := by
    obtain ⟨lift, hs, hr, he, _⟩ := hLift n
    exact ⟨lift, hs, hr, he⟩
  have hTendsto (i : Fin 6) : Tendsto (fun n => E0 i (y n)) atTop (𝓝 (E0 i x)) :=
    ((E0 i).continuous.tendsto x).comp hy
  obtain ⟨hFn, hSupport, hFixed⟩ :=
    hExtend L hLU (fun n => (γ n).val) (fun n i => E0 i (y n)) (fun i => E0 i x) f
      (fun n => (γ n).property.1) hSmoothLift (fun n i => (hf n i).2.1)
      (fun n i => (hf n i).2.2.2.1) hTendsto
  let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let gram := CovariantSobolev.metricGram gc
  let a : Fin 6 → Model 4 → ℝ := fun i z => E0 i x z
  let aStar : Fin 6 → Model 4 → ℝ := fun i z => actualCoverStar σ gram a i z
  have hae : ∀ᵐ z ∂V, ∀ i : Fin 6, a i z = aStar i z := hFixed
  refine ⟨hPhys, β, γ, y, f, hSeq, hy, hdy, hdc, hf, hLift, hNull, hCyclic, hClosed,
    hFn, hSupport, hFixed, ?_, ?_⟩
  · intro i k ψ hSmooth hCompact
    obtain ⟨_, hp, hpEq⟩ := hWeak x i k ψ hSmooth hCompact
    have hEither : (fun z => fderiv ℝ ψ z (b k) * a i z) =ᵐ[V]
        (fun z => fderiv ℝ ψ z (b k) * aStar i z) :=
      hae.mono fun z hz => congrArg (fun c : ℝ => fderiv ℝ ψ z (b k) * c) (hz i)
    exact ⟨hp.congr hEither, hpEq.trans (congrArg (fun t : ℝ => -t) (integral_congr_ae hEither))⟩
  · intro r ψ hSmooth hCompact hψ
    let p : Fin 6 → Fin 4 → Model 4 → ℝ := fun i k z => fderiv ℝ ψ z (b k) * a i z
    let q : Fin 6 → Fin 4 → Model 4 → ℝ := fun i k z => ψ z * E1 i k x z
    have hClosedQ : (∫ z, signedDerivativeCycle (fun i k => q i k z) r ∂V) = 0 := by
      have h := hClosed r ψ (show tsupport ψ ⊆ W from hψ)
      change (∫ z, signedDerivativeCycle (fun i k => ψ z * E1 i k x z) r ∂V) = 0
      simp_rw [signed_cycle_const_mul]
      exact h
    obtain ⟨hInt, hZero⟩ := signed_cycle_weak_boundary_vanishes p q
      (fun i k => (hWeak x i k ψ hSmooth hCompact).2.1)
      (fun i k => (hWeak x i k ψ hSmooth hCompact).1)
      (fun i k => (hWeak x i k ψ hSmooth hCompact).2.2) r hClosedQ
    have hIntA : Integrable (coordinateExteriorTestDensity a r ψ) V := hInt
    have hZeroA : (∫ z, coordinateExteriorTestDensity a r ψ z ∂V) = 0 := hZero
    have hPairAE :
        coordinateExteriorTestDensity a r ψ =ᵐ[V] coordinateExteriorTestDensity aStar r ψ := by
      filter_upwards [hae] with z hz
      have hAz : (fun i k => fderiv ℝ ψ z (b k) * a i z) =
          (fun i k => fderiv ℝ ψ z (b k) * aStar i z) :=
        funext fun i => funext fun k =>
          congrArg (fun c : ℝ => fderiv ℝ ψ z (b k) * c) (hz i)
      exact congrArg (fun v : Fin 6 → Fin 4 → ℝ => signedDerivativeCycle v r) hAz
    exact ⟨hIntA, hZeroA, hIntA.congr hPairAE, (integral_congr_ae hPairAE).symm.trans hZeroA⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarKernelHasItsActualCoverHodgeDistributionalClosure

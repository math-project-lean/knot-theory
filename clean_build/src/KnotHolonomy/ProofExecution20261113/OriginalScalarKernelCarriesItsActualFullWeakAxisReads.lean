import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphReadsHaveTheirActualFullWeakDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualKernelHasItsActualExteriorCutoff

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarKernelCarriesItsActualFullWeakAxisReads

universe u

def ExpectedWholeB4427N : Prop :=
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
  ∀ (_hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S),
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk),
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
                        ∀ (n : ℕ),
                          ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                            ContDiffOn ℝ ∞ lift U ∧
                            (∀ z : D, ∀ v : Fin 2 → Model 4,
                              lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧
                            ∀ i : Fin 6, EqOn (f n i)
                              (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U

/-- The actual plateau supplies the full weak chart reads from the same kernel-approximation core. -/
theorem the_same_original_scalar_kernel_carries_its_actual_full_weak_axis_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S) :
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
    ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      ∃ (Jnative : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
        (∀ x, (Jnative x).val = Z x) ∧
        (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
        (∀ x, d x = 0 ↔ δ x = 0) ∧
        ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk),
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
                        ∀ (n : ℕ),
                          ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
                            ContDiffOn ℝ ∞ lift U ∧
                            (∀ z : D, ∀ v : Fin 2 → Model 4,
                              lift z.val v = (γ n).val (φ z) (fun i => j z (v i))) ∧
                            ∀ i : Fin 6, EqOn (f n i)
                              (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U := by
  classical
  intro G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A Z
    expand a₃ b₃ c₃ _W
  obtain ⟨star, Jnative, δ, d, hJ, hδ, hKernel, hMakeCut⟩ :=
    OriginalScalarSelfDualKernelHasItsActualExteriorCutoff.the_original_scalar_self_dual_kernel_has_its_actual_exterior_cutoff
      S hFrames
  refine ⟨star, Jnative, δ, d, hJ, hδ, hKernel, ?_⟩
  intro hG s C U D φ j coverMap ρ μc V b T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W, hW, hsW, hTarget, hRead⟩ :=
    OriginalScalarAxisGraphReadsHaveTheirActualFullWeakDerivatives.the_same_original_scalar_axis_graph_reads_have_their_actual_full_weak_derivatives
      S hG s
  let W₀ := W ∩ N₀
  have hW₀ : IsOpen W₀ := hW.inter hN₀
  have hsW₀ : Completion.surfaceMap disk s ∈ W₀ := ⟨hsW, hsN₀⟩
  have hWBody : W₀ ⊆ originalCompletionCompactBody disk T := inter_subset_right.trans hNBody
  refine ⟨W₀, hW₀, hsW₀, fun q hq => ⟨hTarget hq.1, hq.2⟩, ?_⟩
  obtain ⟨O, Q, χ, c, hO, hsO, hOQ, hQ, hQW, hRange, hOne, hSupp, _, hCover, hSmooth,
      hc, hMeas, hBound, hFlat⟩ :=
    OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas.the_same_original_scalar_hodge_local_cutoffs_use_their_actual_atlas
      S hG hFrames T W₀ (Completion.surfaceMap disk s) hW₀ hsW₀ hWBody
  obtain ⟨Cut, hValue, hCore, _, hOnKernel, hApprox⟩ :=
    hMakeCut χ Q c hQ (fun q hq => hSupp q.val hq) (fun q => hRange q.val)
      hSmooth hCover hc.le (fun i => (hMeas i).aemeasurable)
      (Filter.Eventually.of_forall hBound)
  have hCutSupport (x : X) : ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0 := by
    filter_upwards [hValue x] with q hq hqQ
    rw [hq, hSupp q.val hqQ, zero_smul]
  obtain ⟨hL, hLU, hReadCut⟩ := hRead Q hQ (hQW.trans inter_subset_left)
  obtain ⟨R, E0, E1, hOriginal, hJoint, hWeak⟩ :=
    hReadCut χ Cut hSupp (hCover s) hCutSupport hCore
  refine ⟨O, Q, χ, Cut, hO, hsO, hOQ, hQ, hQW, hL, hLU, hOne, hValue, R, E0, E1, hJoint,
    hWeak, ?_⟩
  intro x hx
  refine ⟨?_, ?_⟩
  · filter_upwards [hOnKernel x hx] with q hq hqO
    intro i
    have hz (k : Fin 4) :
        mvfderiv (𝓡 4) (fun q : P => χ q.val) q (e q k) = 0 := by
      change mvfderiv (𝓡 4) (fun q : P => χ q.val) q
        (CovariantSobolev.metricFrame S.metricData.metric q k) = 0
      exact hFlat q (Or.inl hqO) k
    have hrow := (hq i).2.1
    change d (Cut x) q i =
      mvfderiv (𝓡 4) (fun q : P => χ q.val) q (e q (a₃ i)) * expand (Z x q) (b₃ i) (c₃ i) +
      mvfderiv (𝓡 4) (fun q : P => χ q.val) q (e q (b₃ i)) * expand (Z x q) (c₃ i) (a₃ i) +
      mvfderiv (𝓡 4) (fun q : P => χ q.val) q (e q (c₃ i)) * expand (Z x q) (a₃ i) (b₃ i) at hrow
    simpa only [hz (a₃ i), hz (b₃ i), hz (c₃ i), zero_mul, zero_add, add_zero] using hrow
  · obtain ⟨β, γ, y, hCoreSeq, hy, hdu, hdc⟩ := hApprox x hx
    choose lift hLift hLiftRead hDeck using fun n => (β n).property.2.2.2.1 s
    choose f hf hfSupp hfOn hfR hf0 hf1 using
      fun n => hOriginal (β n) (y n) (hCoreSeq n).1 (lift n) (hLift n) (hLiftRead n) (hDeck n)
    refine ⟨β, γ, y, f, hCoreSeq, hy, hdu, hdc,
      fun n i => ⟨hf n i, hfSupp n i, hfR n i, hf0 n i, hf1 n i⟩, ?_⟩
    intro n
    let liftCut (z : Model 4) := χ (coverMap z) • lift n z
    refine ⟨liftCut, (hCover s).smul (hLift n), ?_, ?_⟩
    · intro z v
      change χ (coverMap z.val) * lift n z.val v = _
      rw [hLiftRead n z v, (hCoreSeq n).2.2]
      rfl
    · intro i z hz
      exact hfOn n i z hz

end KnotHolonomy.ProofExecution20261113.OriginalScalarKernelCarriesItsActualFullWeakAxisReads

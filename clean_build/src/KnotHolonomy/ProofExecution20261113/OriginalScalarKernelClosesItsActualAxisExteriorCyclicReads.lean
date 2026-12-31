import KnotHolonomy.ProofExecution20261113.OriginalScalarKernelCarriesItsActualFullWeakAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace
import KnotHolonomy.ProofExecution20261113.OriginalScalarFullAxisLpPullbackUsesItsActualMeasure
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarKernelClosesItsActualAxisExteriorCyclicReads

universe u

open private aTriple bTriple cTriple from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows
open private pair_swap exterior_three_value from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace
open private compact_density_lower_bound norm_volume_le from
  KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows





private def chart_cycle {A : Type*} [AddGroup A] (a : Fin 6 → Fin 4 → A) : Fin 4 → A :=
  ![a 3 1 + a 4 2 + a 5 3, -a 3 0 - a 1 3 + a 2 2,
    -a 4 0 - a 2 1 + a 0 3, -a 5 0 - a 0 2 + a 1 1]

private theorem lp_chart_cycle_read {V : Measure (Model 4)}
    (a : Fin 6 → Fin 4 → Lp ℝ 2 V) (r : Fin 4) :
    (fun z => chart_cycle a r z) =ᵐ[V] fun z => chart_cycle (fun i k => a i k z) r := by
  fin_cases r
  · exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_add _ _).add ae_eq_rfl)
  · exact (Lp.coeFn_add _ _).trans
      (((Lp.coeFn_sub _ _).trans ((Lp.coeFn_neg _).sub ae_eq_rfl)).add ae_eq_rfl)
  · exact (Lp.coeFn_add _ _).trans
      (((Lp.coeFn_sub _ _).trans ((Lp.coeFn_neg _).sub ae_eq_rfl)).add ae_eq_rfl)
  · exact (Lp.coeFn_add _ _).trans
      (((Lp.coeFn_sub _ _).trans ((Lp.coeFn_neg _).sub ae_eq_rfl)).add ae_eq_rfl)

private def plateau_indicator {V : Measure (Model 4)} (W : Set (Model 4))
    (hW : MeasurableSet W) : Lp ℝ 2 V →L[ℝ] Lp ℝ 2 V := by
  let T (a : Lp ℝ 2 V) := ((Lp.memLp a).indicator hW).toLp (W.indicator (fun z => a z))
  have hT (a : Lp ℝ 2 V) : (fun z => T a z) =ᵐ[V] W.indicator (fun z => a z) :=
    ((Lp.memLp a).indicator hW).coeFn_toLp
  let J : Lp ℝ 2 V →ₗ[ℝ] Lp ℝ 2 V :=
    { toFun := T
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [hT (a+b), hT a, hT b, Lp.coeFn_add a b, Lp.coeFn_add (T a) (T b)]
          with z hz hzA hzB hzSum hzTSum
        change T (a+b) z = (T a + T b) z
        rw [hz, hzTSum, Pi.add_apply, hzA, hzB]
        by_cases h : z ∈ W
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact hzSum
        · simp [Set.indicator_of_notMem h]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [hT (c • a), hT a, Lp.coeFn_smul c a, Lp.coeFn_smul c (T a)]
          with z hz hzA hzCA hzTCA
        change T (c • a) z = (c • T a) z
        rw [hz, hzTCA, Pi.smul_apply, hzA]
        by_cases h : z ∈ W
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact hzCA
        · simp [Set.indicator_of_notMem h] }
  refine J.mkContinuous 1 fun a => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hT a] with z hz
  change ‖T a z‖ ≤ ‖a z‖
  rw [hz]
  by_cases h : z ∈ W
  · rw [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, norm_zero, norm_nonneg]

private theorem plateau_indicator_read {V : Measure (Model 4)} (W : Set (Model 4))
    (hW : MeasurableSet W) (a : Lp ℝ 2 V) :
    (fun z => plateau_indicator W hW a z) =ᵐ[V] W.indicator (fun z => a z) :=
  ((Lp.memLp a).indicator hW).coeFn_toLp

private theorem cut_exterior_row {U : Set (Model 4)} (hU : IsOpen U)
    (lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ))
    (hLift : ContDiffOn ℝ ∞ lift U) (f : Fin 6 → Model 4 → ℝ)
    (hf : ∀ i : Fin 6, EqOn (f i)
      (fun z => lift z ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst i),
        EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond i)]) U)
    (z : Model 4) (hz : z ∈ U) (r : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    extDeriv lift z ![b (aTriple r), b (bTriple r), b (cTriple r)] =
      chart_cycle (fun i k => fderiv ℝ (f i) z (b k)) r := by
  intro b
  have hpos (i : Fin 6) (k : Fin 4) :
      fderiv ℝ (fun y => lift y ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)])
        z (b k) = fderiv ℝ (f i) z (b k) := by
    have h : (fun y => lift y ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) =ᶠ[𝓝 z] f i :=
      by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact (hf i hy).symm
    exact congrArg (fun D : Model 4 →L[ℝ] ℝ => D (b k)) h.fderiv_eq
  have hneg (i : Fin 6) (k : Fin 4) :
      fderiv ℝ (fun y => lift y ![b (ASDGeometry.pairSecond i), b (ASDGeometry.pairFirst i)])
        z (b k) = -fderiv ℝ (f i) z (b k) := by
    rw [show (fun y => lift y ![b (ASDGeometry.pairSecond i), b (ASDGeometry.pairFirst i)]) =
        fun y => -(lift y ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) from
      funext fun y => pair_swap (lift y) _ _, fderiv_fun_neg]
    change -(fderiv ℝ (fun y => lift y ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)])
      z (b k)) = _
    rw [hpos]
  rw [exterior_three_value ((hLift.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
  fin_cases r
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hpos 3 1) (hpos 4 2)) (hpos 5 3)
  · have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hneg 3 0) (hneg 1 3)) (hpos 2 2)
    exact h.trans (congrArg (fun x => x + fderiv ℝ (f 2) z (b 2)) (sub_eq_add_neg _ _).symm)
  · have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hneg 4 0) (hneg 2 1)) (hpos 0 3)
    exact h.trans (congrArg (fun x => x + fderiv ℝ (f 0) z (b 3)) (sub_eq_add_neg _ _).symm)
  · have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hneg 5 0) (hneg 0 2)) (hpos 1 1)
    exact h.trans (congrArg (fun x => x + fderiv ℝ (f 1) z (b 1)) (sub_eq_add_neg _ _).symm)

def ExpectedWholeB4431N : Prop :=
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
                        ∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                          (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0

/-- The same plateau kills all four signed exterior rows of the actual full-axis weak derivatives. -/
theorem the_same_original_scalar_kernel_closes_its_actual_axis_exterior_cyclic_reads :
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
                        ∀ (r : Fin 4) (ψ : Model 4 → ℝ), tsupport ψ ⊆ W →
                          (∫ z, ψ z * signedCycle (fun i k => E1 i k x z) r ∂V) = 0 := by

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
    OriginalScalarKernelCarriesItsActualFullWeakAxisReads.the_same_original_scalar_kernel_carries_its_actual_full_weak_axis_reads
      S hFrames
  refine ⟨star, Jnative, δ, d, hJ, hδ, hKernel, ?_⟩
  intro hG s C U D φ j coverMap ρ μc V b T N₀ hN₀ hsN₀ hNBody
  obtain ⟨W₀, hW₀, hsW₀, hWSub, O, Q, χ, Cut, hO, hsO, hOQ, hQ, hQW, hL, hLU,
    hOne, hValue, R, E0, E1, hJoint, hWeak, hxData⟩ := hMake hG s T N₀ hN₀ hsN₀ hNBody
  refine ⟨W₀, hW₀, hsW₀, hWSub, O, Q, χ, Cut, hO, hsO, hOQ, hQ, hQW, hL, hLU, hOne,
    hValue, R, E0, E1, hJoint, hWeak, ?_⟩
  intro x hx
  obtain ⟨hPhys, β, γ, y, f, hSeq, hy, hdy, hdc, hf, hLift⟩ := hxData x hx
  refine ⟨hPhys, β, γ, y, f, hSeq, hy, hdy, hdc, hf, ?_, ?_⟩
  · intro n
    obtain ⟨lift, hs, hr, hfcut⟩ := hLift n
    exact ⟨lift, hs, hr, hfcut, fun z hz r =>
      cut_exterior_row (ASDGeometry.uniformizingSource_isOpen G ν C) lift hs (f n) hfcut z hz r⟩
  let L := U ∩ coverMap ⁻¹' Q
  let W := U ∩ coverMap ⁻¹' O
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  have hCont : ContinuousOn coverMap U :=
    fun z hz => (actual_original_uniformizing_map_continuousAt G ν C z hz).continuousWithinAt
  have hW : IsOpen W := hCont.isOpen_inter_preimage hU hO
  have hWL : W ⊆ L := fun _ hz => ⟨hz.1, hOQ hz.2⟩
  have hDOpen : IsOpen (D : Set (Model 4)) := original_off_axis_source_isOpen G ν C
  let μfull := V.withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap (Subtype.val : D → Model 4) μfull
  have hAC : μc ≪ V := Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  obtain ⟨_, _, _, hρ, hρpos, hPhysicalMap, _⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality S hG s
  obtain ⟨hEqD, Ppull, hPnorm, _, hPread, _⟩ :=
    OriginalScalarFullAxisLpPullbackUsesItsActualMeasure.the_same_original_scalar_full_axis_lp_pullback_uses_its_actual_measure
      S hG s V₁
  let iD : D → Model 4 := Subtype.val
  have hiD : MeasurableEmbedding iD := MeasurableEmbedding.subtype_coe hDOpen.measurableSet
  have hDMap : Measure.map iD μd = μc := (map_comap_subtype_coe hDOpen.measurableSet μfull).trans hEqD
  have hAE {p : Model 4 → Prop} :
      (∀ᵐ z ∂μc, p z) ↔ ∀ᵐ z ∂μd, p z.val := by
    rw [← hDMap]
    exact hiD.ae_map_iff
  obtain ⟨Dρ, hDρ, hρlower⟩ := compact_density_lower_bound hL hLU hρ.continuous.continuousOn
    (fun z _ => hρpos z)
  obtain ⟨c, hc, hSmoothControl⟩ :=
    OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace.the_same_original_scalar_axis_exterior_cyclic_uses_its_actual_physical_trace
      S hG s L hL
  choose βlift hβSmooth hβRead hβDeck using fun n => (β n).property.2.2.2.1 s
  choose γlift hγSmooth hγRead hγEq using hLift
  have hCoreTrace (n : ℕ) : ∀ᵐ q ∂μ, (δ (y n) q) =
      (WithLp.toLp 2 (fun i : Fin 4 => -(∑ k : Fin 4, readOne (β n).val q (k,k,i))) : V₁) := by
    have hGraphA : A (y n) = (β n).property.2.2.2.2.2.toLp (readOne (β n).val) := by
      exact congrArg (fun t : WithLp 2 (H₂ × H₃) => (WithLp.ofLp t).2) (hSeq n).1
    have hr : (fun q => A (y n) q) =ᵐ[μ] readOne (β n).val := by
      rw [hGraphA]
      exact (β n).property.2.2.2.2.2.coeFn_toLp
    filter_upwards [hδ (y n), hr] with q hq hz
    apply PiLp.ext
    intro i
    exact (hq i).trans (congrArg (fun B : V₃ => -(∑ k : Fin 4, B (k,k,i))) hz)
  let row (r : Fin 4) (x : X) := chart_cycle (fun i k => E1 i k x) r
  have hRowCont (r : Fin 4) : Continuous (row r) := by
    fin_cases r
    · exact (((E1 3 1).continuous.add (E1 4 2).continuous).add (E1 5 3).continuous)
    · exact (((E1 3 0).continuous.neg.sub (E1 1 3).continuous).add (E1 2 2).continuous)
    · exact (((E1 4 0).continuous.neg.sub (E1 2 1).continuous).add (E1 0 3).continuous)
    · exact (((E1 5 0).continuous.neg.sub (E1 0 2).continuous).add (E1 1 1).continuous)
  have hRowAE (n : ℕ) (r : Fin 4) : ∀ᵐ z ∂V,
      row r (y n) z = chart_cycle (fun i k => fderiv ℝ (f n i) z (b k)) r := by
    have ha : ∀ᵐ z ∂V, ∀ (i : Fin 6) (k : Fin 4),
        E1 i k (y n) z = fderiv ℝ (f n i) z (b k) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hf n i).2.2.2.2
    filter_upwards [lp_chart_cycle_read (fun i k => E1 i k (y n)) r, ha] with z hz he
    exact hz.trans (congrArg (fun a : Fin 6 → Fin 4 → ℝ => chart_cycle a r) (funext fun i => funext (he i)))
  have hMetricAE (n : ℕ) (r : Fin 4) : ∀ᵐ z ∂μc,
      ‖W.indicator (fun w => row r (y n) w) z‖ ≤ c * ‖Ppull (δ (y n)) z‖ := by
    apply hAE.mpr
    have hρRow₀ : ∀ᵐ z ∂μc,
        row r (y n) z = chart_cycle (fun i k => fderiv ℝ (f n i) z (b k)) r :=
      Measure.AbsolutelyContinuous.ae_eq (show μc ≪ V from hAC) (hRowAE n r)
    have hρRow := hAE.mp hρRow₀
    have hδCore := hPhysicalMap.quasiMeasurePreserving.ae
      (ae_mono Measure.restrict_le_self (hCoreTrace n))
    filter_upwards [hρRow, hPread (δ (y n)), hδCore] with z hz hPull hTrace
    by_cases hzW : z.val ∈ W
    · rw [Set.indicator_of_mem hzW, Real.norm_eq_abs, hz, hPull, hTrace]
      have heq : γlift n =ᶠ[𝓝 z.val] βlift n := by
        filter_upwards [(hW.inter hDOpen).mem_nhds ⟨hzW,z.property⟩] with z' hz'
        let ζ : D := ⟨z',hz'.2⟩
        apply ContinuousAlternatingMap.ext
        intro v
        rw [hγRead n ζ v, (hSeq n).2.2 (φ ζ),
          hOne (show (φ ζ).val ∈ O from hz'.1.2), one_smul, hβRead n ζ v]
      rw [← cut_exterior_row hU (γlift n) (hγSmooth n) (f n) (hγEq n) z.val hzW.1 r,
        heq.extDeriv_eq]
      obtain ⟨_, hBound⟩ := hSmoothControl (β n).val (βlift n)
        (β n).property.2.1 (β n).property.1 (hβSmooth n) (hβRead n)
      exact (hBound z (hWL hzW) (aTriple r) (bTriple r) (cTriple r)).2
    · rw [Set.indicator_of_notMem hzW, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
  let Restrict := plateau_indicator (V := V) W hW.measurableSet
  have hBound (n : ℕ) (r : Fin 4) :
      ‖Restrict (row r (y n))‖ ≤ (((ENNReal.ofReal Dρ)^(1/2:ℝ)).toReal * c) * ‖δ (y n)‖ := by
    let w := W.indicator (fun z => row r (y n) z)
    have hFlat : MemLp w 2 V := (Lp.memLp (row r (y n))).indicator hW.measurableSet
    have hWeight : MemLp w 2 μc := (Lp.memLp (Ppull (δ (y n)))).of_le_mul
      (hFlat.aestronglyMeasurable.mono_ac hAC) (hMetricAE n r)
    have hs : Function.support w ⊆ L := by
      intro z hz
      apply hWL
      by_contra hn
      exact hz (Set.indicator_of_notMem hn _)
    have hFlatLp : Restrict (row r (y n)) = hFlat.toLp w := by
      apply Lp.ext
      exact (plateau_indicator_read W hW.measurableSet (row r (y n))).trans hFlat.coeFn_toLp.symm
    have hWeightedNorm : ‖hWeight.toLp w‖ ≤ c * ‖Ppull (δ (y n))‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hWeight.coeFn_toLp, hMetricAE n r] with z hz hza
      rw [hz]
      exact hza
    calc
      _ = ‖hFlat.toLp w‖ := congrArg norm hFlatLp
      _ ≤ ((ENNReal.ofReal Dρ)^(1/2:ℝ)).toReal * ‖hWeight.toLp w‖ :=
        norm_volume_le hU hρ.continuous.measurable hLU hDρ.le hρlower hFlat hs hWeight
      _ ≤ ((ENNReal.ofReal Dρ)^(1/2:ℝ)).toReal * (c * ‖Ppull (δ (y n))‖) :=
        mul_le_mul_of_nonneg_left hWeightedNorm ENNReal.toReal_nonneg
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le) ENNReal.toReal_nonneg
        have hp := Ppull.le_opNorm (δ (y n))
        exact hp.trans (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hPnorm (norm_nonneg (δ (y n))))
  have hδLimit : Tendsto (fun n => δ (y n)) atTop (𝓝 0) := by
    have hδx : δ x = 0 := hx
    have ht : Tendsto (fun n => δ (y n)) atTop (𝓝 (δ x)) :=
      (δ.continuous.tendsto x).comp hy
    rw [hδx] at ht
    exact ht
  have hZero (r : Fin 4) : Restrict (row r x) = 0 := by
    have hLhs := (Restrict.continuous.tendsto (row r x)).comp ((hRowCont r).tendsto x |>.comp hy)
    have hUpper : Tendsto (fun n => (((ENNReal.ofReal Dρ)^(1/2:ℝ)).toReal * c) * ‖δ (y n)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hδLimit.norm.const_mul (((ENNReal.ofReal Dρ)^(1/2:ℝ)).toReal * c)
    have hNorm : Tendsto (fun n => ‖Restrict (row r (y n))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => hBound n r) hUpper
    have hZ : Tendsto (fun n => Restrict (row r (y n))) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_zero_right] using hNorm)
    exact tendsto_nhds_unique hLhs hZ
  have hLimit (r : Fin 4) : ∀ᵐ z ∂V, z ∈ W → chart_cycle (fun i k => E1 i k x z) r = 0 := by
    have hRead := plateau_indicator_read W hW.measurableSet (row r x)
    change (fun z => Restrict (row r x) z) =ᵐ[V] _ at hRead
    rw [hZero r] at hRead
    have hReadZero : (fun z => (0 : Lp ℝ 2 V) z) =ᵐ[V] (fun _ => (0 : ℝ)) :=
      Lp.coeFn_zero ℝ 2 V
    filter_upwards [hRead, hReadZero,
      lp_chart_cycle_read (fun i k => E1 i k x) r] with z hz h0 hActual hzW
    rw [← hActual, ← Set.indicator_of_mem hzW (fun w => row r x w), ← hz]
    exact h0
  have hAxisNull : V (W ∩ {z | ASDGeometry.normalProjection z = 0}) = 0 :=
    le_antisymm ((measure_mono inter_subset_right).trans_eq original_normal_axis_volume_zero) bot_le
  refine ⟨hAxisNull, (ae_all_iff.mpr hLimit).mono (fun z hz hWz r => hz r hWz), ?_⟩
  intro r ψ hSupp
  apply integral_eq_zero_of_ae
  filter_upwards [hLimit r] with z hz
  change ψ z * chart_cycle (fun i k => E1 i k x z) r = (0 : ℝ)
  by_cases hzW : z ∈ W
  · rw [hz hzW, mul_zero]
  · have hz0 : ψ z = 0 := by
      by_contra h
      exact hzW (hSupp (subset_tsupport _ h))
    rw [hz0, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalScalarKernelClosesItsActualAxisExteriorCyclicReads

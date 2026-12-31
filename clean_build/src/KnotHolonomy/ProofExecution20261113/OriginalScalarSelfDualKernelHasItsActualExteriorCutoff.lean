import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualKernelHasItsActualExteriorCutoff

universe u

def ExpectedWholeB4423N : Prop :=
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
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let a₃ := (![1,0,0,0] : Fin 4 → Fin 4);
  let b₃ := (![2,3,1,2] : Fin 4 → Fin 4);
  let c₃ := (![3,2,3,1] : Fin 4 → Fin 4);
  let W := fun (v : V₃) (i : Fin 4) =>
    v (a₃ i,b₃ i,c₃ i) + v (b₃ i,c₃ i,a₃ i) + v (c₃ i,a₃ i,b₃ i);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    ∃ (J : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
      (∀ x, (J x).val = Z x) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
      (∀ x, d x = 0 ↔ δ x = 0) ∧
      ∀ (χ : M → ℝ) (Q : Set M) (c : ℝ),
        let χP := fun q : P => χ q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        IsCompact Q →
        (∀ q : P, q.val ∉ Q → χP q = 0) →
        (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) →
        0 ≤ c →
        (∀ j : Fin 4, AEMeasurable (fun q => dχ q j) μ) →
        (∀ᵐ q ∂μ, ∀ j : Fin 4, |dχ q j| ≤ c) →
        ∃ Cut : X →L[ℝ] X,
          let wedge := fun (x : X) (q : P) (i : Fin 4) =>
            dχ q (a₃ i) * expand (Z x q) (b₃ i) (c₃ i) +
            dχ q (b₃ i) * expand (Z x q) (c₃ i) (a₃ i) +
            dχ q (c₃ i) * expand (Z x q) (a₃ i) (b₃ i);
          (∀ x : X, (fun q : P => Z (Cut x) q) =ᵐ[μ] fun q => χP q • Z x q) ∧
          (∀ (β : Core) (x : X), x.val = graph β →
            ∃ γ : Core, (∀ q : P, γ.val q = χP q • β.val q) ∧ (Cut x).val = graph γ) ∧
          (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4,
            d (Cut x) q i = χP q * d x q i + wedge x q i) ∧
          (∀ x : X, δ x = 0 →
            ∀ᵐ q ∂μ, ∀ i : Fin 4,
              W (A x q) i = 0 ∧ d (Cut x) q i = wedge x q i ∧
              ε q * δ (Cut x) q i = wedge x q i) ∧
          ∀ x : X, δ x = 0 → ∃ (β γ : ℕ → Core) (xₙ : ℕ → X),
            (∀ n, (xₙ n).val = graph (β n) ∧
              (Cut (xₙ n)).val = graph (γ n) ∧
              ∀ q : P, (γ n).val q = χP q • (β n).val q) ∧
            Tendsto xₙ atTop (𝓝 x) ∧
            Tendsto (fun n => d (xₙ n)) atTop (𝓝 0) ∧
            Tendsto (fun n => d (Cut (xₙ n))) atTop (𝓝 (d (Cut x)))

/-- The same literal cut, including its full-axis smooth tests, satisfies the
exterior product rule for the actual weak graph.  For a kernel element only
the actual wedge with the cutoff derivative survives. -/
theorem the_original_scalar_self_dual_kernel_has_its_actual_exterior_cutoff :
    ExpectedWholeB4423N.{u} := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A Z
    expand a₃ b₃ c₃ W hFrames
  obtain ⟨star, J, δ, d, hJ, hδ, _, hd, _, hKernel, hApprox⟩ :=
    OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows.the_original_scalar_self_dual_graph_has_its_actual_closed_exterior_rows
      S hFrames
  refine ⟨star, J, δ, d, hJ, hδ, hKernel, ?_⟩
  intro χ Q c χP dχ hQ hSupp hRange hSmooth hCover hc hMeas hBound
  obtain ⟨Cut, hValue, hJet, _, hCore, _, _⟩ :=
    OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential.the_same_original_scalar_native_graph_local_cutoffs_have_their_actual_codifferential
      S χ Q c hQ hSupp hRange hSmooth hCover hc hMeas hBound
  refine ⟨Cut, ?_⟩
  dsimp only
  let wedge := fun (x : X) (q : P) (i : Fin 4) =>
    dχ q (a₃ i) * expand (Z x q) (b₃ i) (c₃ i) +
    dχ q (b₃ i) * expand (Z x q) (c₃ i) (a₃ i) +
    dχ q (c₃ i) * expand (Z x q) (a₃ i) (b₃ i)
  have hProduct (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4,
      d (Cut x) q i = χP q * d x q i + wedge x q i := by
    filter_upwards [hJet x, hd x, hd (Cut x)] with q hq hdx hdCut
    intro i
    change ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut x) q a = χP q * A x q a + dχ q a.1 * expand (Z x q) a.2.1 a.2.2 at hq
    rw [(hdCut i).1, (hdx i).1]
    change A (Cut x) q (a₃ i,b₃ i,c₃ i) + A (Cut x) q (b₃ i,c₃ i,a₃ i) +
      A (Cut x) q (c₃ i,a₃ i,b₃ i) =
      χP q * (A x q (a₃ i,b₃ i,c₃ i) + A x q (b₃ i,c₃ i,a₃ i) +
        A x q (c₃ i,a₃ i,b₃ i)) + wedge x q i
    rw [hq (a₃ i,b₃ i,c₃ i), hq (b₃ i,c₃ i,a₃ i), hq (c₃ i,a₃ i,b₃ i)]
    dsimp only [wedge, A, Z]
    ring
  refine ⟨hValue, hCore, hProduct, ?_, ?_⟩
  · intro x hx
    have hd0 : d x = 0 := (hKernel x).mpr hx
    have hz : ∀ᵐ q ∂μ, d x q = 0 := by
      rw [hd0]
      exact Lp.coeFn_zero V₁ 2 μ
    filter_upwards [hz, hd x, hd (Cut x), hProduct x] with q hq hExt hCutExt hProd
    intro i
    have hxi : d x q i = 0 := congrArg (fun v : V₁ => v i) hq
    have hcut : d (Cut x) q i = wedge x q i := by
      simpa only [hxi, mul_zero, zero_add] using hProd i
    exact ⟨(hExt i).1.symm.trans hxi, hcut, (hCutExt i).2.symm.trans hcut⟩
  · intro x hx
    obtain ⟨β, xₙ, hβ, hlim, hdlim⟩ := hApprox x
    choose γ hγ hγGraph using fun n => hCore (β n) (xₙ n) (hβ n)
    refine ⟨β, γ, xₙ, fun n => ⟨hβ n, hγGraph n, hγ n⟩, hlim, ?_, ?_⟩
    · rw [← (hKernel x).mpr hx]
      exact hdlim
    · exact (d.continuous.tendsto (Cut x)).comp ((Cut.continuous.tendsto x).comp hlim)

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualKernelHasItsActualExteriorCutoff

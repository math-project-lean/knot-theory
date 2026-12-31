import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualHodgeHasItsActualClosedL2Carrier
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConnection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential

universe u

def ExpectedWholeB2287 : Prop :=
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
      (∀ x, star (star x) = x) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
      (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
        star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
      let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
      IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
      CompleteSpace X ∧ CompleteSpace Self ∧
      ∃ (C : V₃ →L[ℝ] V₁) (J : X →L[ℝ] Self) (δ : X →L[ℝ] H₁),
        (∀ v i, C v i = -(∑ j : Fin 4, v (j,j,i))) ∧ ‖C‖ ≤ 2 ∧
        (∀ x, (J x).val = (WithLp.ofLp x.val).1) ∧
        (∀ x, (fun q : P => δ x q) =ᵐ[μ] fun q => C ((WithLp.ofLp x.val).2 q)) ∧
        (∀ x : X, ‖(J x).val‖ ≤ ‖x‖) ∧ ‖δ‖ ≤ 2 ∧
        (∀ x, ‖x‖ ^ 2 = ‖(J x).val‖ ^ 2 + ‖(WithLp.ofLp x.val).2‖ ^ 2) ∧
        ∀ β : Core, ∃ x : X, x.val = graph β ∧
          (J x).val = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] fun q => C (readOne β.val q)


private abbrev ScalarOne := EuclideanSpace ℝ (Fin 4)

private abbrev ScalarFirst := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)

private def finiteTraceLinear : ScalarFirst →ₗ[ℝ] ScalarOne where
  toFun v := WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, v (j, j, i)))
  map_add' v w := by
    apply PiLp.ext
    intro i
    change -(∑ j : Fin 4, (v (j, j, i) + w (j, j, i))) =
      -(∑ j : Fin 4, v (j, j, i)) + -(∑ j : Fin 4, w (j, j, i))
    simp [Finset.sum_add_distrib, add_comm]
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change -(∑ j : Fin 4, c * v (j, j, i)) = c * -(∑ j : Fin 4, v (j, j, i))
    rw [mul_neg, Finset.mul_sum]

private theorem four_sum_sq (f : Fin 4 → ℝ) :
    (∑ j, f j) ^ 2 ≤ 4 * ∑ j, (f j) ^ 2 := by
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 0 - f 2), sq_nonneg (f 0 - f 3),
    sq_nonneg (f 1 - f 2), sq_nonneg (f 1 - f 3), sq_nonneg (f 2 - f 3)]

private theorem trace_diagonal_sq_le (v : ScalarFirst) :
    (∑ i : Fin 4, ∑ j : Fin 4, (v (j, j, i)) ^ 2) ≤
      ∑ a : Fin 4 × Fin 4 × Fin 4, (v a) ^ 2 := by
  calc
    (∑ i : Fin 4, ∑ j : Fin 4, (v (j, j, i)) ^ 2) ≤
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (v (j, k, i)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact Finset.single_le_sum (fun k _ => sq_nonneg (v (j, k, i))) (Finset.mem_univ j)
    _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4, (v (j, k, i)) ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, (v (j, k, i)) ^ 2 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a : Fin 4 × Fin 4 × Fin 4, (v a) ^ 2 := by simp only [Fintype.sum_prod_type]

private theorem finiteTraceLinear_bound (v : ScalarFirst) :
    ‖finiteTraceLinear v‖ ≤ 2 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change (∑ i : Fin 4, (-(∑ j : Fin 4, v (j, j, i))) ^ 2) ≤
    2 ^ 2 * ∑ a : Fin 4 × Fin 4 × Fin 4, (v a) ^ 2
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  calc
    (∑ i : Fin 4, (-(∑ j : Fin 4, v (j, j, i))) ^ 2) ≤
        ∑ i : Fin 4, 4 * ∑ j : Fin 4, (v (j, j, i)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [neg_sq] using four_sum_sq (fun j => v (j, j, i))
    _ = 4 * ∑ i : Fin 4, ∑ j : Fin 4, (v (j, j, i)) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (trace_diagonal_sq_le v) (by norm_num)

private def finiteCodifferential : ScalarFirst →L[ℝ] ScalarOne :=
  finiteTraceLinear.mkContinuous 2 finiteTraceLinear_bound

private theorem finiteCodifferential_norm : ‖finiteCodifferential‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le finiteTraceLinear (by norm_num) finiteTraceLinear_bound

theorem the_original_scalar_self_dual_native_graph_has_its_actual_codifferential :
    ExpectedWholeB2287.{u} := by
  intro K disk ν omega S G M P g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge
    readZero readOne Core graph X hFrames
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  obtain ⟨star, hTwice, hCoe, hPhysical, hClosedSelf, _⟩ :=
    OriginalScalarSelfDualHodgeHasItsActualClosedL2Carrier.the_original_scalar_self_dual_hodge_has_its_actual_closed_l2_carrier
      S hFrames
  refine ⟨star, hTwice, hCoe, hPhysical, ?_⟩
  intro Self
  let W := WithLp 2 (H₂ × H₃)
  let Fst : W →L[ℝ] H₂ :=
    (ContinuousLinearMap.fst ℝ H₂ H₃).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap
  let Snd : W →L[ℝ] H₃ :=
    (ContinuousLinearMap.snd ℝ H₂ H₃).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap
  let carrier : Submodule ℝ W := Self.comap Fst.toLinearMap
  have carrierClosed : IsClosed (carrier : Set W) := hClosedSelf.preimage Fst.continuous
  have graphMaps (β : Core) : graph β ∈ carrier := by
    let hb := β.property.2.2.2.2.1
    obtain ⟨hh, hStar⟩ := hPhysical β.val hb
    have hβ : hodge β.val = β.val := funext β.property.1
    have hSame : hh.toLp (readZero (hodge β.val)) = hb.toLp (readZero β.val) :=
      hh.toLp_congr hb (ae_of_all μ fun q => congrFun (congrArg readZero hβ) q)
    change star (hb.toLp (readZero β.val)) - hb.toLp (readZero β.val) = 0
    exact sub_eq_zero.mpr (hStar.trans hSame)
  have spanMaps : Submodule.span ℝ (range graph) ≤ carrier := by
    apply Submodule.span_le.mpr
    rintro v ⟨β, rfl⟩
    exact graphMaps β
  have closureMaps : X ≤ carrier :=
    (Submodule.span ℝ (range graph)).topologicalClosure_minimal spanMaps carrierClosed
  have hClosedX : IsClosed (X : Set W) := Submodule.isClosed_topologicalClosure _
  have hCompleteX : CompleteSpace X := hClosedX.completeSpace_coe
  have hCompleteSelf : CompleteSpace Self := hClosedSelf.completeSpace_coe
  let C : V₃ →L[ℝ] V₁ := finiteCodifferential
  let J : X →L[ℝ] Self := (Fst.comp X.subtypeL).codRestrict Self
    (fun x => closureMaps x.property)
  let δ : X →L[ℝ] H₁ := (C.compLpL 2 μ).comp (Snd.comp X.subtypeL)
  have hJ (x : X) : (J x).val = (WithLp.ofLp x.val).1 := rfl
  have hDelta (x : X) :
      (fun q : P => δ x q) =ᵐ[μ] fun q => C ((WithLp.ofLp x.val).2 q) :=
    C.coeFn_compLpL ((WithLp.ofLp x.val).2)
  have hNormJ (x : X) : ‖(J x).val‖ ≤ ‖x‖ := by
    change ‖(WithLp.ofLp x.val).1‖ ≤ ‖x.val‖
    exact WithLp.norm_fst_le H₂ x.val
  have hNormDelta : ‖δ‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖C.compLpL 2 μ ((WithLp.ofLp x.val).2)‖ ≤ 2 * ‖x.val‖
    calc
      ‖C.compLpL 2 μ ((WithLp.ofLp x.val).2)‖ ≤
          ‖C.compLpL 2 μ‖ * ‖(WithLp.ofLp x.val).2‖ :=
        (C.compLpL 2 μ).le_opNorm _
      _ ≤ 2 * ‖x.val‖ :=
        mul_le_mul (C.norm_compLpL_le.trans finiteCodifferential_norm)
          (WithLp.norm_snd_le H₂ x.val) (norm_nonneg _) (by norm_num)
  refine ⟨hClosedSelf, hClosedX, hCompleteX, hCompleteSelf, C, J, δ,
    fun _ _ => rfl, finiteCodifferential_norm, hJ, hDelta, hNormJ, hNormDelta, ?_, ?_⟩
  · intro x
    change ‖x.val‖ ^ 2 = ‖(WithLp.ofLp x.val).1‖ ^ 2 + ‖(WithLp.ofLp x.val).2‖ ^ 2
    exact WithLp.prod_norm_sq_eq_of_L2 x.val
  · intro β
    let x : X := ⟨graph β, (Submodule.span ℝ (range graph)).le_topologicalClosure
      (Submodule.subset_span ⟨β, rfl⟩)⟩
    refine ⟨x, rfl, rfl, ?_⟩
    have hJet := β.property.2.2.2.2.2.coeFn_toLp
    filter_upwards [hDelta x, hJet] with q hq hJetq
    change δ x q = C (readOne β.val q)
    exact hq.trans (congrArg C hJetq)


end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential

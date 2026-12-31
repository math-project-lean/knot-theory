import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows

universe u

open FirstCovariantTensor

open private scalar_alternating_swap scalar_first_jet_tail_fixed scalar_fixed_projection_form from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
open private native_hodge_on_metricFrame wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private pair_unit_wedge from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open private integral_norm_sq_eq_lp_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

private abbrev Jet := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
private abbrev Row := EuclideanSpace ℝ (Fin 4)

-- The ordered frame triples are (123), (032), (013), (021).
-- Appending each ordered triple to its missing index has positive sign.
private def aTriple : Fin 4 → Fin 4 := ![1,0,0,0]
private def bTriple : Fin 4 → Fin 4 := ![2,3,1,2]
private def cTriple : Fin 4 → Fin 4 := ![3,2,3,1]

private def cycle (v : Jet) (a b c : Fin 4) : ℝ :=
  v (a,b,c) + v (b,c,a) + v (c,a,b)

private def exteriorLinear : Jet →ₗ[ℝ] Row where
  toFun v := WithLp.toLp 2 (fun i => cycle v (aTriple i) (bTriple i) (cTriple i))
  map_add' v w := by
    apply PiLp.ext
    intro i
    change cycle (v + w) _ _ _ = cycle v _ _ _ + cycle w _ _ _
    simp only [cycle, PiLp.add_apply]
    ring
  map_smul' t v := by
    apply PiLp.ext
    intro i
    change cycle (t • v) _ _ _ = t * cycle v _ _ _
    simp only [cycle, PiLp.smul_apply, smul_eq_mul]
    ring

private def exterior : Jet →L[ℝ] Row := exteriorLinear.toContinuousLinearMap

private theorem native_cyclic_trace (v : Jet) (s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (hsk : ∀ i j k : Fin 4, v (i,k,j) = -v (i,j,k))
    (hplus : ∀ (k : Fin 4) (i : Fin 6),
      v (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
        s * v (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
          ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) :
    ∀ i : Fin 4, exterior v i = s * (-(∑ j : Fin 4, v (j,j,i))) := by
  have hdiag (k i : Fin 4) : v (k,i,i) = 0 := by linarith only [hsk k i i]
  have h23 (k : Fin 4) : v (k,2,3) = s * v (k,0,1) := hplus k 3
  have h31 (k : Fin 4) : v (k,3,1) = s * v (k,0,2) := hplus k 4
  have h12 (k : Fin 4) : v (k,1,2) = s * v (k,0,3) := hplus k 5
  intro i
  change cycle v (aTriple i) (bTriple i) (cTriple i) = _
  rw [Fin.sum_univ_four]
  fin_cases i
  · change v (1,2,3) + v (2,3,1) + v (3,1,2) =
      s * (-(v (0,0,0) + v (1,1,0) + v (2,2,0) + v (3,3,0)))
    rw [h23 1, h31 2, h12 3, hdiag 0 0, hsk 1 0 1, hsk 2 0 2, hsk 3 0 3]
    ring
  · change v (0,3,2) + v (3,2,0) + v (2,0,3) =
      s * (-(v (0,0,1) + v (1,1,1) + v (2,2,1) + v (3,3,1)))
    rw [hsk 0 2 3, hsk 3 0 2, hsk 2 1 2, hdiag 1 1, h23 0, h12 2, h31 3]
    rcases hs with hs | hs <;> rw [hs] <;> ring
  · change v (0,1,3) + v (1,3,0) + v (3,0,1) =
      s * (-(v (0,0,2) + v (1,1,2) + v (2,2,2) + v (3,3,2)))
    rw [hsk 0 3 1, hsk 1 0 3, hsk 3 2 3, hdiag 2 2, h31 0, h12 1, h23 3]
    rcases hs with hs | hs <;> rw [hs] <;> ring
  · change v (0,2,1) + v (2,1,0) + v (1,0,2) =
      s * (-(v (0,0,3) + v (1,1,3) + v (2,2,3) + v (3,3,3)))
    rw [hsk 0 1 2, hsk 2 0 1, hsk 1 3 1, hdiag 3 3, h12 0, h31 1, h23 2]
    rcases hs with hs | hs <;> rw [hs] <;> ring

section PhysicalJetSlice

open private actualTangentNorm actualTangentNormed from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

attribute [local instance] actualTangentNorm actualTangentNormed

private theorem physical_jet_tail_rows {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
    ∀ q : P,
      let e := CovariantSobolev.metricFrame g q;
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
      let σ := if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
        then (1 : ℝ) else -1;
      let V := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j];
      (∀ k i j, V k j i = -V k i j) ∧
      (∀ (k : Fin 4) (i : Fin 6), V k (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i) =
        σ * V k (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) := by
  classical
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro β T hT hβ q e D σ V
  let F : TangentSpace (𝓡 4) q [×3]→L[ℝ] ℝ := firstTensor ℝ g D T hT q
  let R (k : Fin 4) : TangentSpace (𝓡 4) q [×2]→L[ℝ] ℝ :=
    (ContinuousMultilinearMap.curryLeft (n := 2)
      (Ei := fun _ : Fin 3 => TangentSpace (𝓡 4) q) F) (e k)
  obtain ⟨b, hb⟩ : ∃ b : ∀ _ : Fin 4, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ k, (b k).toContinuousMultilinearMap = R k ∧ ASDGeometry.hodgeAt G g q (b k) = b k := by
    choose b hb hSelf using fun k : Fin 4 =>
      scalar_fixed_projection_form g q (R k) (scalar_first_jet_tail_fixed g β hT hβ q (e k))
    exact ⟨b, fun k => ⟨hb k, hSelf k⟩⟩
  have hValue := firstTensor_full_value ℝ g D T hT q
  have hRead (k i j : Fin 4) : b k ![e i,e j] = V k i j := by
    change (b k).toContinuousMultilinearMap ![e i,e j] = _
    rw [(hb k).1]
    change (ContinuousMultilinearMap.curryLeft (n := 2)
      (Ei := fun _ : Fin 3 => TangentSpace (𝓡 4) q) F) (e k) ![e i,e j] = _
    rw [ContinuousMultilinearMap.curryLeft_apply]
    have hArgs : Fin.cons (e k) ![e i,e j] = ![e k,e i,e j] := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs]
    exact congrFun hValue ![e k,e i,e j]
  refine ⟨?_, ?_⟩
  · intro k i j
    rw [← hRead k j i, ← hRead k i j]
    exact scalar_alternating_swap (b k) (e i) (e j)
  · intro k i
    let l := ASDGeometry.complementaryPair i
    have h := native_hodge_on_metricFrame G g q (b k)
      (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i)
    change ASDGeometry.hodgeAt G g q (b k) ![e (ASDGeometry.pairFirst i), e (ASDGeometry.pairSecond i)] =
      σ • (∑ t : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst i))
        (unitVec (ASDGeometry.pairSecond i)) t • b k
          ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair t)),
            e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair t))]) at h
    rw [(hb k).2] at h
    rw [← hRead k (ASDGeometry.pairFirst i) (ASDGeometry.pairSecond i),
      ← hRead k (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)]
    have hSum :
        (∑ t : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst i))
          (unitVec (ASDGeometry.pairSecond i)) t • b k
            ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair t)),
              e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair t))]) =
          b k ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)] := by
      rw [Finset.sum_eq_single i]
      · rw [pair_unit_wedge, ite_eq_left rfl, one_smul]
      · intro t _ ht
        rw [pair_unit_wedge, ite_eq_right ht, zero_smul]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hSum, smul_eq_mul] at h
    exact h

end PhysicalJetSlice

private theorem coordinate_limit {f : ℕ → Jet} {v : Jet} (h : Tendsto f atTop (𝓝 v))
    (i : Fin 4 × Fin 4 × Fin 4) : Tendsto (fun n => f n i) atTop (𝓝 (v i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 4 × Fin 4 × Fin 4 => ℝ) i).continuousAt.tendsto).comp h

private theorem physical_rows_survive_limit {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (s : P → ℝ) (f : ℕ → Lp Jet 2 μ) (v : Lp Jet 2 μ)
    (hv : Tendsto f atTop (𝓝 v))
    (hsk : ∀ n, ∀ᵐ q ∂μ, ∀ i j k : Fin 4, f n q (i,k,j) = -f n q (i,j,k))
    (hplus : ∀ n, ∀ᵐ q ∂μ, ∀ (k : Fin 4) (i : Fin 6),
      f n q (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
        s q * f n q (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
          ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) :
    ∀ᵐ q ∂μ, (∀ i j k : Fin 4, v q (i,k,j) = -v q (i,j,k)) ∧
      (∀ (k : Fin 4) (i : Fin 6), v q (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
        s q * v q (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
          ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) := by
  obtain ⟨seq, _, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr hsk, ae_all_iff.mpr hplus] with q hq hs hp
  refine ⟨?_, ?_⟩
  · intro i j k
    exact tendsto_nhds_unique (coordinate_limit hq (i,k,j))
      ((coordinate_limit hq (i,j,k)).neg.congr (fun n => (hs (seq n) i j k).symm))
  · intro k i
    exact tendsto_nhds_unique
      (coordinate_limit hq (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i))
      (((coordinate_limit hq (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
        ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))).const_mul (s q)).congr
          (fun n => (hp (seq n) k i).symm))

def ExpectedWholeB4423M : Prop :=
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
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∃ (star : H₂ ≃ₗᵢ[ℝ] H₂),
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    ∃ (J : X →L[ℝ] Self) (δ d : X →L[ℝ] H₁),
      (∀ x, (J x).val = Z x) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
      (∀ x, ∀ᵐ q ∂μ, (∀ i j k : Fin 4, A x q (i,k,j) = -A x q (i,j,k)) ∧
        ∀ (k : Fin 4) (i : Fin 6),
          A x q (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
            ε q * A x q (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
              ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))) ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, d x q i = W (A x q) i ∧ d x q i = ε q * δ x q i) ∧
      (∀ x, ‖d x‖ ^ 2 = ‖δ x‖ ^ 2) ∧
      (∀ x, d x = 0 ↔ δ x = 0) ∧
      ∀ x : X, ∃ (β : ℕ → Core) (xₙ : ℕ → X),
        (∀ n, (xₙ n).val = graph (β n)) ∧ Tendsto xₙ atTop (𝓝 x) ∧
        Tendsto (fun n => d (xₙ n)) atTop (𝓝 (d x))

/-- On the literal completed self-dual graph, the cyclic first jet is the
oriented Hodge read of the same codifferential, including at graph limits. -/
theorem the_original_scalar_self_dual_graph_has_its_actual_closed_exterior_rows :
    ExpectedWholeB4423M.{u} := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A Z W hFrames
  obtain ⟨star, _, _, _, _, _, _, _, C, J, δ, hC, _, hJ, hδ, _, _, _, _⟩ :=
    OriginalScalarSelfDualNativeGraphHasItsActualCodifferential.the_original_scalar_self_dual_native_graph_has_its_actual_codifferential
      S hFrames
  obtain ⟨_, _, _, happrox⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences S
  have hJet (x : X) : ∀ᵐ q ∂μ, (∀ i j k : Fin 4, A x q (i,k,j) = -A x q (i,j,k)) ∧
      ∀ (k : Fin 4) (i : Fin 6),
        A x q (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
          ε q * A x q (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
            ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) := by
    obtain ⟨β, _, _, _, _, hOne⟩ := happrox x
    let f (n : ℕ) : H₃ := (WithLp.ofLp (graph (β n))).2
    have hCore (n : ℕ) : ∀ᵐ q ∂μ,
        (∀ i j k : Fin 4, f n q (i,k,j) = -f n q (i,j,k)) ∧
        ∀ (k : Fin 4) (i : Fin 6),
          f n q (k,ASDGeometry.pairFirst i,ASDGeometry.pairSecond i) =
            ε q * f n q (k,ASDGeometry.pairFirst (ASDGeometry.complementaryPair i),
              ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) := by
      filter_upwards [(β n).property.2.2.2.2.2.coeFn_toLp] with q hq
      change f n q = readOne (β n).val q at hq
      obtain ⟨hs, hp⟩ := physical_jet_tail_rows G g (β n).val (β n).property.2.1 (β n).property.1 q
      constructor
      · intro i j k
        rw [hq]
        exact hs i j k
      · intro k i
        rw [hq]
        exact hp k i
    exact physical_rows_survive_limit ε f (A x) hOne
      (fun n => (hCore n).mono fun _ h => h.1)
      (fun n => (hCore n).mono fun _ h => h.2)
  let Snd : WithLp 2 (H₂ × H₃) →L[ℝ] H₃ :=
    (ContinuousLinearMap.snd ℝ H₂ H₃).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap
  let d : X →L[ℝ] H₁ := (exterior.compLpL 2 μ).comp (Snd.comp X.subtypeL)
  have hδread (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i)) := by
    filter_upwards [hδ x] with q hq
    intro i
    change δ x q = C (A x q) at hq
    rw [hq, hC]
  have hsign (q : P) : ε q = 1 ∨ ε q = -1 := by
    change (if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
      then (1 : ℝ) else -1) = 1 ∨
      (if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
      then (1 : ℝ) else -1) = -1
    split_ifs <;> simp
  have hdread (x : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4, d x q i = W (A x q) i ∧ d x q i = ε q * δ x q i := by
    have hMap : (fun q : P => d x q) =ᵐ[μ] fun q => exterior (A x q) :=
      exterior.coeFn_compLpL (A x)
    filter_upwards [hMap, hJet x, hδread x] with q hq hjet hδq
    intro i
    change d x q = exterior (A x q) at hq
    refine ⟨congrArg (fun v : Row => v i) hq, ?_⟩
    rw [hq, hδq]
    exact native_cyclic_trace (A x q) (ε q) (hsign q) hjet.1 hjet.2 i
  have hNorm (x : X) : ‖d x‖ ^ 2 = ‖δ x‖ ^ 2 := by
    rw [← integral_norm_sq_eq_lp_norm_sq (d x), ← integral_norm_sq_eq_lp_norm_sq (δ x)]
    apply integral_congr_ae
    filter_upwards [hdread x] with q hq
    have hRows : d x q = ε q • δ x q := by
      apply PiLp.ext
      intro i
      exact (hq i).2
    rw [hRows, norm_smul]
    rcases hsign q with hs | hs <;> simp [hs]
  refine ⟨star, J, δ, d, hJ, hδread, hJet, hdread, hNorm, ?_, ?_⟩
  · intro x
    have hEqualNorm : ‖d x‖ = ‖δ x‖ := by
      apply le_antisymm
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hNorm x).le
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hNorm x).symm.le
    constructor
    · intro hx
      exact norm_eq_zero.mp (hEqualNorm.symm.trans (norm_eq_zero.mpr hx))
    · intro hx
      exact norm_eq_zero.mp (hEqualNorm.trans (norm_eq_zero.mpr hx))
  · intro x
    obtain ⟨β, xₙ, hβ, hx, _, _⟩ := happrox x
    exact ⟨β, xₙ, hβ, hx, (d.continuous.tendsto x).comp hx⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows

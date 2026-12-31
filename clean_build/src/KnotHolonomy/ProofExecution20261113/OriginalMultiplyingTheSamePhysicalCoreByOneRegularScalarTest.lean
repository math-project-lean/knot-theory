import KnotHolonomy.ProofExecution20261113.OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows
import KnotHolonomy.ProofExecution20261113.OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest

universe u

open private pullScalar smooth_pullScalar chart_derivative zero_germ from
  KnotHolonomy.ProofExecution20261113.OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit
open private chartForm chartForward read_chartForm from
  KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint
open private cutoff_hodgeAt cutoff_tensor_first_jet from
  KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

section Scalar

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P] [T2Space P]

-- A point outside the chart source can be a limit of points in it.
-- Use compactness of the inverse image of the support to get a zero germ.
private theorem scalar_derivative (p : P) (ψ : Model 4 → ℝ)
    (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (extChartAt (𝓡 4) p).target) :
    let c := extChartAt (𝓡 4) p
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pullScalar p ψ) ∧
      ∀ (q : P) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (pullScalar p ψ) q v =
          if q ∈ c.source then fderiv ℝ ψ (c q) (mfderiv (𝓡 4) (𝓡 4) c q v) else 0 := by
  intro c
  have hcompact : IsCompact (c.symm '' tsupport ψ) :=
    hc.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono hs)
  have hsource : c.symm '' tsupport ψ ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hs hz)
  refine ⟨smooth_pullScalar p ψ hd (Subset.rfl) hcompact hsource, ?_⟩
  intro q v
  by_cases hq : q ∈ c.source
  · rw [ite_eq_left hq]
    exact chart_derivative p ψ hd q hq v
  rw [ite_eq_right hq]
  have hout : q ∉ c.symm '' tsupport ψ := fun h => hq (hsource h)
  have hz := zero_germ p ψ (Subset.rfl) hcompact q hout
  have he : mvfderiv (𝓡 4) (pullScalar p ψ) q v =
      mvfderiv (𝓡 4) (fun _ : P => (0 : ℝ)) q v :=
    congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (pullScalar p ψ q) =>
      L v) (hz.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)))
  rw [he, mvfderiv_const]
  rfl

end Scalar

-- Achart is defined everywhere but only known to be smooth on the target.
-- The product has a global smooth representative without any extension
-- theorem for the two-form at the chart boundary.
private theorem smooth_product
    (U : Set (Model 4)) (hU : IsOpen U)
    (ψ : Model 4 → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (Achart : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ Achart U) :
    let a := fun z => ψ z • Achart z
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U := by
  intro a
  have ha : tsupport a ⊆ tsupport ψ := tsupport_smul_subset_left ψ Achart
  have hK : IsCompact (tsupport ψ) := hc
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport a) ha, ha.trans hs⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ U
  · exact hd.contDiffAt.smul (hA.contDiffAt (hU.mem_nhds hz))
  have hzero : z ∉ tsupport a := fun h => hz (hs (ha h))
  have hloc : a =ᶠ[𝓝 z] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hzero
  exact contDiffAt_const.congr_of_eventuallyEq hloc

section Physical

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

-- At source points both arguments of the alternating form are pushed
-- forward by the same j. The inverse derivative in chartForm cancels
-- this map in each slot, also when neither vector is a basis vector.
private theorem pull_product
    (p : P) (ψ : Model 4 → ℝ)
    (β γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) :
    let c := extChartAt (𝓡 4) p
    let a := fun z => ψ z • chartForm β p z
    tsupport a ⊆ c.target →
    (∀ q : P, q ∉ c.symm '' tsupport a → γ q = 0) →
    (∀ q : P, q ∈ c.source → γ q =
      (a (c q)).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) c q)) →
    ∀ q : P, γ q = pullScalar p ψ q • β q := by
  intro c a ha hzero hpull q
  by_cases hq : q ∈ c.source
  · have hχ : pullScalar p ψ q = ψ (c q) := by
      change (if q ∈ c.source then ψ (c q) else 0) = ψ (c q)
      exact ite_eq_left hq
    rw [hpull q hq, hχ]
    apply ContinuousAlternatingMap.ext
    intro v
    change ψ (c q) * chartForm β p (c q) (chartForward p q ∘ v) =
      ψ (c q) * β q v
    exact congrArg (fun t : ℝ => ψ (c q) * t) (read_chartForm β p q hq v)
  · have hout : q ∉ c.symm '' tsupport a := by
      rintro ⟨z, hz, rfl⟩
      exact hq (c.map_target (ha hz))
    have hχ : pullScalar p ψ q = 0 := by
      change (if q ∈ c.source then ψ (c q) else 0) = 0
      exact ite_eq_right hq
    rw [hzero q hout, hχ, zero_smul]

-- The scalar multiplies the entire tensor section before the covariant
-- derivative is taken. Its derivative is evaluated in the leading slot.
private theorem product_jet
    (g : SmoothMetric (n := 4) P)
    (β β' : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : CovariantSobolev.SmoothTensor (n := 4) (V := Bundle.Trivial P ℝ) ℝ
      (fun q : P => (β q).toContinuousMultilinearMap))
    (χ : P → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (heq : ∀ q : P, β' q = χ q • β q) :
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (b : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (q : P) => (b q).toContinuousMultilinearMap
    ∀ (q : P) (v w t : TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ℝ g Dref (tensor β') 1 q ![v,w,t] =
        χ q * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![v,w,t] +
          mvfderiv (𝓡 4) χ q v * β q ![w,t] := by
  intro Dref tensor q v w t
  have hsection : tensor β' = fun x : P => χ x • tensor β x := by
    funext x
    change (β' x).toContinuousMultilinearMap = _
    rw [heq x]
    rfl
  rw [hsection]
  have hj := cutoff_tensor_first_jet g (tensor β) hβ χ hχ q ![v,w,t]
  have htail :
      (fun i : Fin 2 => (![v,w,t] : Fin 3 → TangentSpace (𝓡 4) q) i.succ) = ![w,t] := by
    funext i
    fin_cases i <;> rfl
  change _ = χ q * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![v,w,t] +
    mvfderiv (𝓡 4) χ q v * tensor β q
      (fun i => (![v,w,t] : Fin 3 → TangentSpace (𝓡 4) q) i.succ) at hj
  rw [htail] at hj
  exact hj

end Physical

-- Average only after identifying the physical form. Hodge is used
-- pointwise, so neither it nor the chosen frame is differentiated.
private theorem fixed_projection {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    ∀ (t : ℝ) (b a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      ASDGeometry.hodgeAt G g q b = b → a = t • b →
      (1 / 2 : ℝ) • (a + ASDGeometry.hodgeAt G g q a) = t • b := by
  let _ := G.ambientCharts
  intro t b a hself ha
  rw [ha, cutoff_hodgeAt G g q, hself, ← two_smul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

-- The codifferential uses the negative contraction. Keep the minus
-- sign on the differentiated scalar term when factoring out χ.
private theorem negative_contraction (t : ℝ) (B D J J' : Fin 4 → ℝ)
    (h : ∀ k, J' k = t * J k + D k * B k) :
    -(∑ k : Fin 4, J' k) =
      t * (-(∑ k : Fin 4, J k)) - ∑ k : Fin 4, D k * B k := by
  have he : (∑ k : Fin 4, J' k) =
      ∑ k : Fin 4, (t * J k + D k * B k) :=
    Finset.sum_congr rfl fun k _ => h k
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Multiplication by one compact scalar in a regular chart preserves the
actual self-dual core. Its trace uses the first jet of that same product. -/
theorem multiplying_the_same_physical_core_by_one_regular_scalar_test :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
      let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
      let Dψ := fun (q : P) (i : Fin 4) => if q ∈ c.source then
        fderiv ℝ ψ (c q) (j q (e q i)) else 0;
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ (q : P) (i : Fin 4), mvfderiv (𝓡 4) χ q (e q i) = Dψ q i) ∧
      ∀ β : Core, ∃ β' : Core,
        (∀ q : P, β'.val q = χ q • β.val q) ∧
        (∀ q : P, readZero β'.val q = χ q • readZero β.val q) ∧
        ∀ (q : P) (i : Fin 4), traceRead β' q i = χ q * traceRead β q i -
          ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i] := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead p c j ψ hd hc hs χ Dψ
  obtain ⟨hχ, hχv⟩ := scalar_derivative p ψ hd hc hs
  have hD (q : P) (i : Fin 4) :
      mvfderiv (𝓡 4) χ q (e q i) = Dψ q i := hχv q (e q i)
  refine ⟨hχ, hD, ?_⟩
  intro β

  -- Read the original core in the chosen chart, before multiplying.
  obtain ⟨_, _, _, _, hcore⟩ :=
    OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows.every_scalar_core_trace_has_the_same_physical_chart_exterior_rows
      S hFrames
  obtain ⟨_, _, _, _, hcharts⟩ := hcore β
  -- Match the original within derivative on c.target, including the
  -- base point c.symm z of the second tangent space.
  let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
    fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z
  have hA : ContDiffOn ℝ ∞ (chartForm β.val p) c.target := by
    change ContDiffOn ℝ ∞
      (fun z : Model 4 => (β.val (c.symm z)).compContinuousLinearMap (E z)) c.target
    exact (hcharts p).1
  let a := fun z : Model 4 => ψ z • chartForm β.val p z
  obtain ⟨ha, hac, hat⟩ :=
    smooth_product c.target (isOpen_extChartAt_target p) ψ hd hc hs (chartForm β.val p) hA

  -- The regular chart theorem supplies the core with all its lift and
  -- L² obligations. Its input is the actual product in this chart.
  obtain ⟨_, _, _, _, _, hprobe⟩ :=
    OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection.every_actual_regular_chart_probe_tests_the_self_dual_correction
      S hS hFrames
  obtain ⟨γ, β', _, hzero, _, hpull, _, hproject, _⟩ := hprobe p a ha hac hat
  -- The regular-chart theorem writes its map into the model with
  -- the normed-space model with corners. Identify that derivative
  -- with j before cancelling the inverse derivatives in each slot.
  have hpull' (q : P) (hq : q ∈ c.source) :
      γ q = (a (c q)).compContinuousLinearMap (j q) := hpull q hq
  have hγ : ∀ q : P, γ q = χ q • β.val q :=
    pull_product p ψ β.val γ hat hzero hpull'

  -- The original self-duality is a pointwise identity, before
  -- passing to any representative in the graph closure.
  have heq (q : P) : β'.val q = χ q • β.val q := by
    have hself : ASDGeometry.hodgeAt G g q (β.val q) = β.val q :=
      β.property.1 q
    calc
      β'.val q = (1 / 2 : ℝ) • (γ q + hodge γ q) := hproject q
      _ = χ q • β.val q :=
        fixed_projection G g q (χ q) (β.val q) (γ q) hself (hγ q)

  have hzero_read (q : P) : readZero β'.val q = χ q • readZero β.val q := by
    apply PiLp.ext
    intro i
    change β'.val q ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)] = _
    rw [heq q]
    rfl

  -- Record all three indices before setting the first two equal.
  -- This identifies which of the covariant slots differentiates χ.
  have hfirst (q : P) (a b i : Fin 4) :
      readOne β'.val q (a,b,i) =
        χ q * readOne β.val q (a,b,i) + Dψ q a * β.val q ![e q b, e q i] := by
    have hj := product_jet g β.val β'.val β.property.2.1 χ hχ heq q
      (e q a) (e q b) (e q i)
    calc
      readOne β'.val q (a,b,i) =
          χ q * readOne β.val q (a,b,i) +
            mvfderiv (𝓡 4) χ q (e q a) * β.val q ![e q b, e q i] := hj
      _ = _ := by rw [hD q a]
  refine ⟨β', heq, hzero_read, ?_⟩
  intro q i
  change -(∑ k : Fin 4, readOne β'.val q (k,k,i)) =
    χ q * (-(∑ k : Fin 4, readOne β.val q (k,k,i))) -
      ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i]
  exact negative_contraction (χ q) (fun k => β.val q ![e q k, e q i])
    (Dψ q) (fun k => readOne β.val q (k,k,i)) (fun k => readOne β'.val q (k,k,i))
    (fun k => hfirst q k k i)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.target →
      let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
      let Dψ := fun (q : P) (i : Fin 4) => if q ∈ c.source then
        fderiv ℝ ψ (c q) (j q (e q i)) else 0;
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ (q : P) (i : Fin 4), mvfderiv (𝓡 4) χ q (e q i) = Dψ q i) ∧
      ∀ β : Core, ∃ β' : Core,
        (∀ q : P, β'.val q = χ q • β.val q) ∧
        (∀ q : P, readZero β'.val q = χ q • readZero β.val q) ∧
        ∀ (q : P) (i : Fin 4), traceRead β' q i = χ q * traceRead β q i -
          ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i] := multiplying_the_same_physical_core_by_one_regular_scalar_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest

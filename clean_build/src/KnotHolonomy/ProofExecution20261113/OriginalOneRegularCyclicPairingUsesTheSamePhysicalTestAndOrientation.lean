import KnotHolonomy.ProofExecution20261113.OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows
import KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation

universe u

section PhysicalChart

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- Evaluation commutes with multiplying the entire form by a scalar.
   In particular the map in the two slots does not depend on the scalar.
   Keep its codomain in the tangent space at the actual base point. -/
private theorem pull_two_slots
    (q : P) (E : Model 4 →L[ℝ] TangentSpace (𝓡 4) q)
    (α γ : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (he : γ = t • α) :
    γ.compContinuousLinearMap E = t • α.compContinuousLinearMap E := by
  apply ContinuousAlternatingMap.ext
  intro v
  subst γ
  exact (rfl : t • α (E ∘ v) = t • α (E ∘ v))

/- The product formula for the section is physical. Only on the chart
   target can the scalar cutoff be evaluated as ψ at the coordinate. -/
private theorem identify_chart_product
    (p : P) (ψ : Model 4 → ℝ)
    (β γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) :
    let c := extChartAt (𝓡 4) p
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w
    let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0
    (∀ q, γ q = χ q • β q) →
    EqOn (fun w => (γ (c.symm w)).compContinuousLinearMap (E w))
      (fun w => ψ w • (β (c.symm w)).compContinuousLinearMap (E w)) c.target := by
  intro c E χ hγ w hw
  have hscalar : χ (c.symm w) = ψ w := by
    change (if c.symm w ∈ c.source then ψ (c (c.symm w)) else 0) = ψ w
    rw [ite_eq_left (c.map_target hw), c.right_inv hw]
  have hval : γ (c.symm w) = ψ w • β (c.symm w) := by
    rw [hγ, hscalar]
  exact pull_two_slots (c.symm w) (E w) _ _ _ hval

/- Apply locality in an open neighbourhood, including at the boundary
   of the chosen closed ball. No derivative within a ball is needed. -/
private theorem product_exterior_on_target
    (U : Set (Model 4)) (hU : IsOpen U)
    (ψ : Model 4 → ℝ) (B B' : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (he : EqOn B' (fun w => ψ w • B w) U) :
    EqOn (extDeriv (fun w => ψ w • B w)) (extDeriv B') U := by
  intro w hw
  have hloc : B' =ᶠ[𝓝 w] (fun t => ψ t • B t) := by
    filter_upwards [hU.mem_nhds hw] with t ht
    exact he ht
  exact hloc.extDeriv_eq.symm

/- Recover the scalar and its four directional derivatives in coordinates
   without any regularity condition on the four vector fields. -/
private theorem recover_scalar_jet
    {Q : Type u} (c : PartialEquiv Q (Model 4)) (ψ : Model 4 → ℝ)
    (J : Q → Fin 4 → Model 4) :
    let χ := fun q : Q => if q ∈ c.source then ψ (c q) else 0
    let Dψ := fun (q : Q) (k : Fin 4) => if q ∈ c.source then
      fderiv ℝ ψ (c q) (J q k) else 0
    let dψ := fun w : Model 4 =>
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (J (c.symm w) i)) : Model 4)
    ∀ w ∈ c.target,
      χ (c.symm w) = ψ w ∧ ∀ k : Fin 4, Dψ (c.symm w) k = dψ w k := by
  intro χ Dψ dψ w hw
  have hs := c.map_target hw
  constructor
  · unfold χ
    rw [ite_eq_left hs, c.right_inv hw]
  · intro k
    change (if c.symm w ∈ c.source then
      fderiv ℝ ψ (c (c.symm w)) (J (c.symm w) k) else 0) =
        fderiv ℝ ψ w (J (c.symm w) k)
    rw [ite_eq_left hs, c.right_inv hw]

/- The trace identity already includes the leading minus contraction.
   Express it at the inverse point of w.  The derivative is applied to
   j(e_k) and the two-form is evaluated at (e_k,e_i), in that order. -/
private theorem inverse_trace
    (p : P) (ψ : Model 4 → ℝ)
    (e : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (t t' : P → Model 4) :
    let c := extChartAt (𝓡 4) p
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q
    let F := fun (w : Model 4) (i : Fin 4) => j (c.symm w) (e (c.symm w) i)
    let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0
    let Dψ := fun (q : P) (k : Fin 4) => if q ∈ c.source then
      fderiv ℝ ψ (c q) (j q (e q k)) else 0
    let dψ := fun w : Model 4 =>
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : Model 4)
    let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
      ψ w * t (c.symm w) i - ∑ k : Fin 4,
        dψ w k * β (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : Model 4)
    (∀ (q : P) (i : Fin 4), t' q i = χ q * t q i -
      ∑ k : Fin 4, Dψ q k * β q ![e q k, e q i]) →
    ∀ w ∈ c.target, t' (c.symm w) = Lψ w := by
  intro c j F χ Dψ dψ Lψ ht w hw
  have hjet : χ (c.symm w) = ψ w ∧ ∀ k : Fin 4, Dψ (c.symm w) k = dψ w k :=
    recover_scalar_jet c ψ (fun q k => j q (e q k)) w hw
  obtain ⟨hχ, hd⟩ := hjet
  apply PiLp.ext
  intro i
  change t' (c.symm w) i = ψ w * t (c.symm w) i -
    ∑ k : Fin 4, dψ w k * β (c.symm w) ![e (c.symm w) k, e (c.symm w) i]
  rw [ht, hχ]
  apply congrArg (fun x : ℝ => ψ w * t (c.symm w) i - x)
  apply Finset.sum_congr rfl
  intro k _
  rw [hd k]

end PhysicalChart

/- The exceptional set can depend on the test, but at each good q the
   identity is simultaneous in all four components.  Keep the composite
   frame and the orientation as functions on the physical space so that
   reindexing at c.symm (c q) transports *all* dependent slots together. -/
private theorem transport_cyclic_row {P : Type u}
    (c : PartialEquiv P (Model 4)) (ε : P → ℝ)
    (J : P → Fin 4 → Model 4) (t : P → Model 4) (L : Model 4 → Model 4)
    (R R' : Model 4 → Model 4 [⋀^Fin 3]→L[ℝ] ℝ)
    (W : (Model 4 [⋀^Fin 3]→L[ℝ] ℝ) → (Fin 4 → Model 4) → Fin 4 → ℝ)
    (hR : EqOn R R' c.target)
    (ht : ∀ w ∈ c.target, t (c.symm w) = L w)
    (q : P) (hq : q ∈ c.source)
    (hrow : ∀ i, W (R' (c q)) (J q) i = ε q * t q i) :
    ∀ i, W (R (c q)) (J (c.symm (c q))) i =
      ε (c.symm (c q)) * L (c q) i := by
  have hw := c.map_source hq
  have hJ : J (c.symm (c q)) = J q := congrArg J (c.left_inv hq)
  have hε : ε (c.symm (c q)) = ε q := congrArg ε (c.left_inv hq)
  have hL : L (c q) = t q :=
    (ht (c q) hw).symm.trans (congrArg t (c.left_inv hq))
  intro i
  calc
    W (R (c q)) (J (c.symm (c q))) i =
        W (R' (c q)) (J q) i := by rw [hR hw, hJ]
    _ = ε q * t q i := hrow i
    _ = ε (c.symm (c q)) * L (c q) i := by rw [hε, hL]

theorem one_regular_cyclic_pairing_uses_the_same_physical_test_and_orientation :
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
      fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          let dψ := fun w : Model 4 =>
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
          ∀ β : Core,
            let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
              ψ w * traceRead β (c.symm w) i - ∑ k : Fin 4,
                dψ w k * β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : V₁);
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
            let R := fun w => extDeriv (fun t => ψ t • B t) w;
            ContDiffOn ℝ ∞ B c.target ∧
            ∀ᵐ q ∂μ, q ∈ c.source → c q ∈ K →
              let w := c q;
              let D := mat (F w);
              ∀ y : Model 4,
                let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
                ρ w * ⟪y, Lψ w⟫_ℝ = s * (∑ i : Fin 4, Y i * W (R w) b i) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead p c j F mat ρ b a d u W E z hz

  -- Fix the sign and the chart before choosing any test or coefficient.
  obtain ⟨r, hr, hsub, s, hs, hsign⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro K
  refine ⟨hsub, s, hs, ?_⟩
  intro ψ hψ hc hsupp dψ β Lψ B R

  -- These are the two actual physical sections. In particular γ has
  -- the same lift conditions and the same graph-domain requirements as β.
  have hsupp' : tsupport ψ ⊆ c.target := hsupp.trans hsub
  obtain ⟨_, _, hmul⟩ :=
    OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest.multiplying_the_same_physical_core_by_one_regular_scalar_test
      S hS hFrames p ψ hψ hc hsupp'
  obtain ⟨γ, hγ, _, htrace⟩ := hmul β
  obtain ⟨_, _, _, _, hcore⟩ :=
    OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows.every_scalar_core_trace_has_the_same_physical_chart_exterior_rows
      S hFrames
  obtain ⟨_, _, _, _, hβchart⟩ := hcore β
  obtain ⟨_, _, _, _, hγchart⟩ := hcore γ
  have hB : ContDiffOn ℝ ∞ B c.target := (hβchart p).1
  refine ⟨hB, ?_⟩

  -- Both inverse derivatives use precisely c.target.  Store equality of
  -- the resulting exterior forms before reading any components.
  let B' : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun w => (γ.val (c.symm w)).compContinuousLinearMap (E w)
  have hprod : EqOn B' (fun w => ψ w • B w) c.target :=
    identify_chart_product p ψ β.val γ.val hγ
  have hR : EqOn R (extDeriv B') c.target :=
    product_exterior_on_target c.target (isOpen_extChartAt_target p) ψ B B' hprod
  have ht : ∀ w ∈ c.target, traceRead γ (c.symm w) = Lψ w :=
    inverse_trace p ψ e β.val (traceRead β) (traceRead γ) htrace
  let J := fun (q : P) (i : Fin 4) => j q (e q i)
  have hphysical : ∀ᵐ q ∂μ, q ∈ c.source →
      ∀ i, W (extDeriv B' (c q)) (J q) i = ε q * traceRead γ q i := by
    filter_upwards [(hγchart p).2] with q hq
    intro hsource
    exact (hq hsource).1

  -- No choice of a representative or of a covector enters the exceptional
  -- set. The signed pairing can thus be applied later to y(c.symm w).
  filter_upwards [hphysical] with q hrow
  intro hq hw w D y Y
  have hcyclic : ∀ i, W (R w) (F w) i = ε (c.symm w) * Lψ w i :=
    transport_cyclic_row c ε J (traceRead γ) Lψ R (extDeriv B') W hR ht q hq (hrow hq)
  obtain ⟨_, _, _, hpairs⟩ := hsign w hw
  obtain ⟨_, _, _, _, _, hpair⟩ := hpairs y
  exact hpair (R w) (Lψ w) hcyclic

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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let a : Fin 4 → Fin 4 := ![1,0,0,0];
    let d : Fin 4 → Fin 4 := ![2,3,1,2];
    let u : Fin 4 → Fin 4 := ![3,2,3,1];
    let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
      B ![f (a i),f (d i),f (u i)];
    let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
      fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
    ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
      let K := Metric.closedBall z r;
      K ⊆ c.target ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          let dψ := fun w : Model 4 =>
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
          ∀ β : Core,
            let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
              ψ w * traceRead β (c.symm w) i - ∑ k : Fin 4,
                dψ w k * β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : V₁);
            let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun w => (β.val (c.symm w)).compContinuousLinearMap (E w);
            let R := fun w => extDeriv (fun t => ψ t • B t) w;
            ContDiffOn ℝ ∞ B c.target ∧
            ∀ᵐ q ∂μ, q ∈ c.source → c q ∈ K →
              let w := c q;
              let D := mat (F w);
              ∀ y : Model 4,
                let Y := fun i : Fin 4 => ∑ k : Fin 4, D⁻¹ k i * y k;
                ρ w * ⟪y, Lψ w⟫_ℝ = s * (∑ i : Fin 4, Y i * W (R w) b i) := one_regular_cyclic_pairing_uses_the_same_physical_test_and_orientation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation

import KnotHolonomy.ProofExecution20261113.OriginalClosedGraphLimitsReadTheirPositiveFrameApproximants
import KnotHolonomy.ProofExecution20261113.OriginalClosedGraphSequencesCarryANullPhysicalDefect

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphApproximantsCarryTheirSignedReads

universe u

-- A difference in L² and the difference of the selected representatives
-- agree almost everywhere, which suffices for the energy integral.
private theorem representative_square_distance
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (a b : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ) :
    (∫ q, ‖a q - b q‖ ^ 2 ∂μ) = dist a b ^ 2 := by
  calc
    _ = ∫ q, ‖(a - b) q‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub a b] with q hq
      change (a - b) q = a q - b q at hq
      rw [hq]
    _ = ‖a - b‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (a - b), L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    _ = dist a b ^ 2 := by rw [dist_eq_norm]

private theorem positive_read_square_limit
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (v : ℕ → Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (z : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun n => ∫ q, ‖v n q - z q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => dist (v n) z ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_iff_dist_tendsto_zero.mp hv).pow 2
  exact h.congr fun n => (representative_square_distance (v n) z).symm

-- Do not identify representatives pointwise. The two reads need only
-- agree with their frame formulas on the intersection of the full sets.
private theorem signed_coordinates_of_two_reads
    {P : Type u} [MeasurableSpace P] {μ : Measure P}
    (τ : P → ℝ)
    (a b : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (f g : P → EuclideanSpace ℝ (Fin 6))
    (ha : ∀ᵐ q ∂μ, a q = f q)
    (hb : ∀ᵐ q ∂μ, b q = g q)
    (hfg : ∀ q (i : Fin 6), f q i = (if i.val < 3 then τ q else 1) * g q i) :
    ∀ᵐ q ∂μ, ∀ i : Fin 6, a q i = (if i.val < 3 then τ q else 1) * b q i := by
  filter_upwards [ha, hb] with q hq hq'
  rw [hq, hq']
  exact hfg q

/-- Read a single graph sequence in both frames. Its exterior defect
    comes from the first jets of those same core forms. -/
theorem trace_free_graph_approximants_carry_their_signed_reads :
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
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  ∀ (β : ℕ → Core) (y : ℕ → X),
    (∀ n, (y n).val = graph (β n)) →
    Tendsto y atTop (𝓝 x₀) →
    (∀ n q, ASDGeometry.hodgeAt G g q ((β n).val q) = (β n).val q) ∧
    (∀ n, ∀ᵐ q ∂μ, Z (y n) q = readZero (β n).val q) ∧
    Tendsto (fun n => Z (y n)) atTop (𝓝 (Z x₀)) ∧
    (∀ᵐ q ∂μ, J (Z x₀ q) = τ q • Z x₀ q) ∧
    ∃ Zpos : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        Zpos q i = (if i.val < 3 then τ q else 1) * Z x₀ q i) ∧
      (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) ∧
      ‖Zpos‖ = ‖Z x₀‖ ∧ (Z x₀ = 0 ↔ Zpos = 0) ∧
      ∃ v : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 6,
          v n q i = (if i.val < 3 then τ q else 1) * Z (y n) q i) ∧
        (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
        (∀ n, dist (v n) Zpos = dist (Z (y n)) (Z x₀)) ∧
        Tendsto v atTop (𝓝 Zpos) ∧
        Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
        ∃ δ : ℕ → Lp V₁ 2 μ,
          Tendsto δ atTop (𝓝 0) ∧
          (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ _H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z τ perm J W hFrames hG c hc ε e' readPositive
    x₀ htrace β y hy ht

  have hSelf (n : ℕ) (q : P) :
      ASDGeometry.hodgeAt G g q ((β n).val q) = (β n).val q :=
    (β n).property.1 q
  have hZn (n : ℕ) : ∀ᵐ q ∂μ, Z (y n) q = readZero (β n).val q := by
    unfold Z
    rw [hy n]
    exact (β n).property.2.2.2.2.1.coeFn_toLp
  have hZ : Tendsto (fun n => Z (y n)) atTop (𝓝 (Z x₀)) := by
    have hcont : Continuous Z :=
      (WithLp.continuous_fst 2 H₂ H₃).comp continuous_subtype_val
    exact (hcont.tendsto x₀).comp ht

  obtain ⟨_, _, hFrameRead, hpos⟩ :=
    OriginalClosedGraphLimitsReadTheirPositiveFrameApproximants.closed_graph_limits_read_their_positive_frame_approximants
      S hFrames
  obtain ⟨hsigned, Zpos, hcoords, hfixed, hnorm, hzero, v, hvread,
      hvfixed, hdist, hv⟩ := hpos x₀ β y hy ht
  have hvsign (n : ℕ) : ∀ᵐ q ∂μ, ∀ i : Fin 6,
      v n q i = (if i.val < 3 then τ q else 1) * Z (y n) q i := by
    refine signed_coordinates_of_two_reads τ (v n) (Z (y n))
      (readPositive (β n).val) (readZero (β n).val) (hvread n) (hZn n) ?_
    intro q i
    exact (hFrameRead q).2.2 ((β n).val q) i

  obtain ⟨d, _, hdefect⟩ :=
    OriginalClosedGraphSequencesCarryANullPhysicalDefect.closed_graph_sequences_carry_a_null_physical_defect
      S hFrames hG c hc
  obtain ⟨_, hδ, hδread, _⟩ := hdefect x₀ htrace β y hy ht
  exact ⟨hSelf, hZn, hZ, hsigned, Zpos, hcoords, hfixed, hnorm, hzero,
    v, hvread, hvsign, hvfixed, hdist, hv, positive_read_square_limit v Zpos hv,
    (fun n => d (y n)), hδ, hδread⟩

private theorem checkedExpected :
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
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  ∀ (β : ℕ → Core) (y : ℕ → X),
    (∀ n, (y n).val = graph (β n)) →
    Tendsto y atTop (𝓝 x₀) →
    (∀ n q, ASDGeometry.hodgeAt G g q ((β n).val q) = (β n).val q) ∧
    (∀ n, ∀ᵐ q ∂μ, Z (y n) q = readZero (β n).val q) ∧
    Tendsto (fun n => Z (y n)) atTop (𝓝 (Z x₀)) ∧
    (∀ᵐ q ∂μ, J (Z x₀ q) = τ q • Z x₀ q) ∧
    ∃ Zpos : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        Zpos q i = (if i.val < 3 then τ q else 1) * Z x₀ q i) ∧
      (∀ᵐ q ∂μ, J (Zpos q) = Zpos q) ∧
      ‖Zpos‖ = ‖Z x₀‖ ∧ (Z x₀ = 0 ↔ Zpos = 0) ∧
      ∃ v : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, v n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 6,
          v n q i = (if i.val < 3 then τ q else 1) * Z (y n) q i) ∧
        (∀ n, ∀ᵐ q ∂μ, J (v n q) = v n q) ∧
        (∀ n, dist (v n) Zpos = dist (Z (y n)) (Z x₀)) ∧
        Tendsto v atTop (𝓝 Zpos) ∧
        Tendsto (fun n => ∫ q, ‖v n q - Zpos q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
        ∃ δ : ℕ → Lp V₁ 2 μ,
          Tendsto δ atTop (𝓝 0) ∧
          (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ n q i = W (readOne (β n).val q) i) := trace_free_graph_approximants_carry_their_signed_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphApproximantsCarryTheirSignedReads

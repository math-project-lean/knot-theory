import KnotHolonomy.ProofExecution20261113.OriginalClosedGraphLimitsReadTheSignedSelfDualEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasurableOrientationCorrectionReadsTheActualForms

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Topology ContDiff Manifold Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedGraphLimitsReadTheirPositiveFrameApproximants

universe u

private theorem signed_dist {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (τ : P → ℝ) (ht : ∀ q, ‖τ q‖ = 1)
    (a b c d : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (ha : ∀ᵐ q ∂μ, ∀ i : Fin 6, a q i = (if i.val < 3 then τ q else 1) * c q i)
    (hb : ∀ᵐ q ∂μ, ∀ i : Fin 6, b q i = (if i.val < 3 then τ q else 1) * d q i) :
    dist a b = dist c d := by
  rw [dist_eq_norm, dist_eq_norm]
  have hn : ∀ᵐ q ∂μ, ‖(a - b) q‖ = ‖(c - d) q‖ := by
    filter_upwards [ha, hb, Lp.coeFn_sub a b, Lp.coeFn_sub c d] with q h k hab hcd
    rw [hab, hcd]
    change ‖a q - b q‖ = ‖c q - d q‖
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖a q i - b q i‖ ^ 2 = ‖c q i - d q i‖ ^ 2
    rw [h, k, ← mul_sub, norm_mul]
    split <;> simp [ht q]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))

theorem closed_graph_limits_read_their_positive_frame_approximants :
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  Measurable τ ∧ AEStronglyMeasurable τ μ ∧
  (∀ q : P, 0 < ASDGeometry.orientationForm G q (e' q) ∧
    (∀ (α : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (i : Fin 4),
      α (e' q i) = ε q i * α (e q i)) ∧
    ∀ (b : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
      b ![e' q (ASDGeometry.pairFirst k), e' q (ASDGeometry.pairSecond k)] =
        (if k.val < 3 then τ q else 1) *
        b ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)]) ∧
  ∀ (x : X) (β : ℕ → Core) (y : ℕ → X),
    (∀ n, (y n).val = graph (β n)) →
    Tendsto y atTop (𝓝 x) →
    (∀ᵐ q ∂μ, J (Z x q) = τ q • Z x q) ∧
    ∃ z : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, z q i = (if i.val < 3 then τ q else 1) * Z x q i) ∧
      (∀ᵐ q ∂μ, J (z q) = z q) ∧ ‖z‖ = ‖Z x‖ ∧ (Z x = 0 ↔ z = 0) ∧
      ∃ Z' : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, Z' n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, J (Z' n q) = Z' n q) ∧
        (∀ n, dist (Z' n) z = dist (Z (y n)) (Z x)) ∧
        Tendsto Z' atTop (𝓝 z) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne Core graph X A Z τ perm J hFrames ε e' readPositive
  obtain ⟨hm, ha, hf⟩ :=
    OriginalASDMeasurableOrientationCorrectionReadsTheActualForms.measurable_orientation_correction_reads_the_actual_forms
      S hFrames
  refine ⟨hm, ha, hf, ?_⟩
  intro x β y hy ht
  have hlim :=
    OriginalClosedGraphLimitsReadTheSignedSelfDualEquation.closed_graph_limits_read_the_signed_self_dual_equation S
  obtain ⟨hx, z, hz, hj, hn, hzero⟩ := hlim x β y hy ht
  have hpoint (n : ℕ) : ∃ w : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, w q i = (if i.val < 3 then τ q else 1) * Z (y n) q i) ∧
      (∀ᵐ q ∂μ, J (w q) = w q) := by
    obtain ⟨_, w, hw, hwJ, _⟩ :=
      hlim (y n) (fun _ => β n) (fun _ => y n) (fun _ => hy n) tendsto_const_nhds
    exact ⟨w, hw, hwJ⟩
  choose Z' hZ' hJ using hpoint
  have hτ (q : P) : ‖τ q‖ = 1 := by
    unfold τ
    split <;> simp
  have hd (n : ℕ) : dist (Z' n) z = dist (Z (y n)) (Z x) :=
    signed_dist μ τ hτ _ _ _ _ (hZ' n) hz
  refine ⟨hx, z, hz, hj, hn, hzero, Z', ?_, hJ, hd, ?_⟩
  · intro n
    have hread : ∀ᵐ q ∂μ, Z (y n) q = readZero (β n).val q := by
      unfold Z
      rw [hy n]
      exact (β n).property.2.2.2.2.1.coeFn_toLp
    filter_upwards [hZ' n, hread] with q hq he
    ext i
    rw [hq, he]
    exact ((hf q).2.2 ((β n).val q) i).symm
  · have hc : Continuous Z := (WithLp.continuous_fst 2 H₂ H₃).comp continuous_subtype_val
    have hZ : Tendsto (fun n => Z (y n)) atTop (𝓝 (Z x)) := (hc.tendsto x).comp ht
    exact tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp hZ).congr fun n => (hd n).symm)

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
  let H₁ := Lp V₁ 2 μ;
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  Measurable τ ∧ AEStronglyMeasurable τ μ ∧
  (∀ q : P, 0 < ASDGeometry.orientationForm G q (e' q) ∧
    (∀ (α : TangentSpace (𝓡 4) q →L[ℝ] ℝ) (i : Fin 4),
      α (e' q i) = ε q i * α (e q i)) ∧
    ∀ (b : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (k : Fin 6),
      b ![e' q (ASDGeometry.pairFirst k), e' q (ASDGeometry.pairSecond k)] =
        (if k.val < 3 then τ q else 1) *
        b ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)]) ∧
  ∀ (x : X) (β : ℕ → Core) (y : ℕ → X),
    (∀ n, (y n).val = graph (β n)) →
    Tendsto y atTop (𝓝 x) →
    (∀ᵐ q ∂μ, J (Z x q) = τ q • Z x q) ∧
    ∃ z : Lp V₂ 2 μ,
      (∀ᵐ q ∂μ, ∀ i : Fin 6, z q i = (if i.val < 3 then τ q else 1) * Z x q i) ∧
      (∀ᵐ q ∂μ, J (z q) = z q) ∧ ‖z‖ = ‖Z x‖ ∧ (Z x = 0 ↔ z = 0) ∧
      ∃ Z' : ℕ → Lp V₂ 2 μ,
        (∀ n, ∀ᵐ q ∂μ, Z' n q = readPositive (β n).val q) ∧
        (∀ n, ∀ᵐ q ∂μ, J (Z' n q) = Z' n q) ∧
        (∀ n, dist (Z' n) z = dist (Z (y n)) (Z x)) ∧
        Tendsto Z' atTop (𝓝 z) := closed_graph_limits_read_their_positive_frame_approximants.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClosedGraphLimitsReadTheirPositiveFrameApproximants

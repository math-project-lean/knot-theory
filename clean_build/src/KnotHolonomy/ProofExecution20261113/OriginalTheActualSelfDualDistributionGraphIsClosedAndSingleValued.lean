import KnotHolonomy.ProofExecution20261113.OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualDistributionGraphIsClosedAndSingleValued

universe u

-- Restrict the average itself to the fixed space so that its value and pairing
-- both use the same isometric involution supplied by the physical graph.
private theorem projection_of_isometric_involution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (star : H ≃ₗᵢ[ℝ] H) (hinv : ∀ x, star (star x) = x) :
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
    ∃ Pplus : H →L[ℝ] Self,
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧
      (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) := by
  intro Self
  have hfix (w : Self) : star w.val = w.val := by
    have h := w.property
    change star w.val - w.val = 0 at h
    exact sub_eq_zero.mp h
  let avg : H →ₗ[ℝ] H :=
    (1 / 2 : ℝ) • (LinearMap.id + star.toLinearEquiv.toLinearMap)
  have havg (f : H) : avg f = (1 / 2 : ℝ) • (f + star f) := rfl
  have hself (f : H) : avg f ∈ Self := by
    change star (avg f) - avg f = 0
    rw [havg, map_smul, map_add, hinv, add_comm (star f), sub_self]
  let L : H →ₗ[ℝ] Self := avg.codRestrict Self hself
  have hnorm (f : H) : ‖L f‖ ≤ ‖f‖ := by
    change ‖avg f‖ ≤ ‖f‖
    rw [havg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * (‖f‖ + ‖star f‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖f‖ := by rw [star.norm_map]; ring
  have hb (f : H) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact hnorm f
  let Pplus := L.mkContinuous 1 hb
  have hval (f : H) : (Pplus f).val = (1 / 2 : ℝ) • (f + star f) := rfl
  have hcontract (f g : H) : ‖Pplus f - Pplus g‖ ≤ ‖f - g‖ := by
    rw [← map_sub Pplus f g]
    exact hnorm (f - g)
  refine ⟨Pplus, hval, hcontract, hnorm, ?_, ?_⟩
  · intro w
    apply Subtype.ext
    rw [hval, hfix, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul]
  · intro f w
    have he : ⟪star f, w.val⟫_ℝ = ⟪f, w.val⟫_ℝ := by
      exact (congrArg (fun v : H => ⟪star f, v⟫_ℝ) (hfix w).symm).trans
        (star.inner_map_map f w.val)
    change ⟪(Pplus f).val, w.val⟫_ℝ = _
    rw [hval, real_inner_smul_left, inner_add_left, he]
    ring

private theorem unique_second_coordinate
    {X V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : X → W) (δ : X → V) (hdense : DenseRange J)
    (y : V) (w w' : W)
    (hw : ∀ a, ⟪y, δ a⟫_ℝ = ⟪w, J a⟫_ℝ)
    (hw' : ∀ a, ⟪y, δ a⟫_ℝ = ⟪w', J a⟫_ℝ) :
    w = w' := by
  apply ext_inner_right ℝ
  intro b
  refine hdense.induction_on (p := fun t => ⟪w, t⟫_ℝ = ⟪w', t⟫_ℝ) b ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
  · intro a
    exact (hw a).symm.trans (hw' a)

-- The graph only uses the tested pairing. No operator on all of V is assumed.
private theorem closed_distribution_graph
    {X V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (J : X → W) (δ : X → V) (hdense : DenseRange J) :
    ∃ D : Submodule ℝ (WithLp 2 (V × W)),
      (∀ (y : V) (w : W), WithLp.toLp 2 (y, w) ∈ D ↔
        ∀ a, ⟪y, δ a⟫_ℝ = ⟪w, J a⟫_ℝ) ∧
      IsClosed (D : Set (WithLp 2 (V × W))) ∧
      Function.Injective (fun z : D => z.val.fst) ∧
      CompleteSpace D := by
  let D : Submodule ℝ (WithLp 2 (V × W)) :=
    { carrier := {z | ∀ a, ⟪z.fst, δ a⟫_ℝ = ⟪z.snd, J a⟫_ℝ}
      zero_mem' := by
        intro a
        change ⟪(0 : V), δ a⟫_ℝ = ⟪(0 : W), J a⟫_ℝ
        rw [inner_zero_left, inner_zero_left]
      add_mem' := by
        intro z t hz ht a
        change ⟪z.fst + t.fst, δ a⟫_ℝ = ⟪z.snd + t.snd, J a⟫_ℝ
        rw [inner_add_left, inner_add_left, hz a, ht a]
      smul_mem' := by
        intro c z hz a
        change ⟪c • z.fst, δ a⟫_ℝ = ⟪c • z.snd, J a⟫_ℝ
        rw [real_inner_smul_left, real_inner_smul_left, hz a] }
  have hclosed : IsClosed (D : Set (WithLp 2 (V × W))) := by
    let F (a : X) := {z : WithLp 2 (V × W) | ⟪z.fst, δ a⟫_ℝ = ⟪z.snd, J a⟫_ℝ}
    have hF (a : X) : IsClosed (F a) :=
      isClosed_eq ((WithLp.continuous_fst 2 V W).inner continuous_const)
        ((WithLp.continuous_snd 2 V W).inner continuous_const)
    have he : (D : Set (WithLp 2 (V × W))) = ⋂ a, F a := by
      apply Set.ext
      intro z
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [he]
    exact isClosed_iInter hF
  refine ⟨D, fun _ _ => Iff.rfl, hclosed, ?_, hclosed.completeSpace_coe⟩
  intro z t he
  change z.val.fst = t.val.fst at he
  have hz : ∀ a, ⟪z.val.fst, δ a⟫_ℝ = ⟪z.val.snd, J a⟫_ℝ := z.property
  have ht : ∀ a, ⟪t.val.fst, δ a⟫_ℝ = ⟪t.val.snd, J a⟫_ℝ := t.property
  rw [he] at hz
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext he (unique_second_coordinate J δ hdense t.val.fst z.val.snd t.val.snd hz ht)

theorem the_actual_self_dual_distribution_graph_is_closed_and_single_valued :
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
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self))),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧
      (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames
  obtain ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete,
    hSelfComplete, CTrace, Jplus, δ, hC, _, hJ, hδ, _, _, _, _, hdense, _⟩ :=
    OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot.the_original_scalar_actual_full_self_dual_graph_has_dense_zero_slot
      S hS hFrames
  let Self : Submodule ℝ H₂ :=
    LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id)
  let _ : CompleteSpace Self := hSelfComplete
  have htrace (a : X) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i)) := by
    have hread : (fun q : P => δ a q) =ᵐ[μ] fun q => CTrace (A a q) := hδ a
    filter_upwards [hread] with q hq
    intro i
    change δ a q = CTrace (A a q) at hq
    rw [hq, hC]
  obtain ⟨Pplus, hval, hcontract, hbound, hfix, hpair⟩ :=
    projection_of_isometric_involution star hinv
  have hself (f : H₂) : f ∈ Self ↔ star f = f := by
    change star f - f = 0 ↔ star f = f
    exact sub_eq_zero
  have hmemAvg (f : H₂) : (1 / 2 : ℝ) • (f + star f) ∈ Self := by
    have hread : (Pplus f).val = (1 / 2 : ℝ) • (f + star f) := hval f
    rw [← hread]
    exact (Pplus f).property
  obtain ⟨Gplus, hmem, hclosed, hinj, hcomplete⟩ :=
    closed_distribution_graph (X := X) (W := Self) (V := H₁) Jplus δ hdense
  exact ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, hJ, hdense, htrace, hval, hself, hmemAvg,
    hcontract, hbound, hfix, hpair,
    hmem, hclosed, hinj, hcomplete⟩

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
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self))),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧
      (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus := the_actual_self_dual_distribution_graph_is_closed_and_single_valued.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSelfDualDistributionGraphIsClosedAndSingleValued

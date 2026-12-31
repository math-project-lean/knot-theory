import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGraphHasExactlyItsKernelCompatibleScalarCorrections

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalCorrectionControlsTheZeroSlotWithoutASecondSolve

universe u

section Bounds

variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

-- Remove the square only after multiplying by the positive constant.
omit [InnerProductSpace ℝ Y] [InnerProductSpace ℝ W] in
private theorem correction_scale
    {c : ℝ} (hc : 0 < c) (y : Y) (w : W)
    (h : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 / c) :
    Real.sqrt c * ‖y‖ ≤ ‖w‖ := by
  have hs : (Real.sqrt c * ‖y‖) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm]
    exact (le_div_iff₀ hc).mp h
  exact le_of_sq_le_sq hs (norm_nonneg w)

-- The negative zero slot is an admissible input even when the slot vanishes.
private theorem slot_control
    {c : ℝ} (hc : 0 < c) (C : W → Y)
    (hC : ∀ f, ‖C f‖ ^ 2 ≤ ‖f‖ ^ 2 / c)
    (z : W) (d : Y)
    (htest : ∀ f, ⟪C f, d⟫_ℝ = -⟪f, z⟫_ℝ) :
    Real.sqrt c * ‖z‖ ≤ ‖d‖ := by
  by_cases hz : z = 0
  · rw [hz, norm_zero, mul_zero]
    exact norm_nonneg d
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdiag : ⟪C (-z), d⟫_ℝ = ‖z‖ ^ 2 := by
    rw [htest, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
  have hscale : Real.sqrt c * ‖C (-z)‖ ≤ ‖z‖ := by
    simpa only [norm_neg] using correction_scale hc (C (-z)) (-z) (hC (-z))
  apply le_of_mul_le_mul_right _ hzpos
  calc
    Real.sqrt c * ‖z‖ * ‖z‖ = Real.sqrt c * ⟪C (-z), d⟫_ℝ := by
      rw [hdiag, sq, mul_assoc]
    _ ≤ Real.sqrt c * (‖C (-z)‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt c * ‖C (-z)‖ * ‖d‖ := (mul_assoc _ _ _).symm
    _ ≤ ‖z‖ * ‖d‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = ‖d‖ * ‖z‖ := mul_comm _ _

-- The second cutoff produces d + E and the first gives h = d - E.
private theorem cutoff_pairing
    (d E h : Y) (hd : d = h + E) :
    ‖d‖ ^ 2 - ‖E‖ ^ 2 = ⟪h, d + E⟫_ℝ := by
  have hh : h = d - E := by rw [hd, add_sub_cancel_right]
  rw [hh, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm E d]
  ring

omit [InnerProductSpace ℝ Y] in
private theorem cutoff_losses
    (d E h : Y) (hE : ‖E‖ ≤ ‖d‖ / 2) (hd : d = h + E) :
    3 / 4 * ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 - ‖E‖ ^ 2 ∧
    ‖h‖ ≤ 3 / 2 * ‖d‖ := by
  have hsq : ‖E‖ ^ 2 ≤ (‖d‖ / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg E) hE 2
  constructor
  · linarith only [hsq]
  · have hh : h = d - E := by rw [hd, add_sub_cancel_right]
    have htri : ‖h‖ ≤ ‖d‖ + ‖E‖ := by
      rw [hh]
      exact norm_sub_le _ _
    linarith only [htri, hE]

-- Keep the norm factor until the zero case has been separated.
private theorem cancel_cutoff_norm
    {b N D H G : ℝ}
    (hb : 0 ≤ b) (hN : 0 < N) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hh : H ≤ 3 / 2 * D)
    (henergy : b * (N * (3 / 4 * D ^ 2)) ≤ G * D) :
    b * (N * H) ≤ 2 * G := by
  rcases hD.eq_or_lt with hzero | hpos
  · have hH : H ≤ 0 := by simpa only [← hzero, mul_zero] using hh
    have hNH := mul_nonpos_of_nonneg_of_nonpos hN.le hH
    exact (mul_nonpos_of_nonneg_of_nonpos hb hNH).trans
      (mul_nonneg (by norm_num) hG)
  have hsmall : b * (N * (3 / 4 * D)) ≤ G := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      b * (N * (3 / 4 * D)) * D = b * (N * (3 / 4 * D ^ 2)) := by ring
      _ ≤ G * D := henergy
  calc
    b * (N * H) ≤ b * (N * (3 / 2 * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hN.le) hb
    _ = 2 * (b * (N * (3 / 4 * D))) := by ring
    _ ≤ 2 * G := mul_le_mul_of_nonneg_left hsmall (by norm_num)

omit [InnerProductSpace ℝ Y] in
private theorem weighted_cutoff_estimate
    {b N : ℝ} (hb : 0 ≤ b) (hN : 0 < N)
    (d E h : Y) (z g : W)
    (hslot : b * ‖z‖ ≤ ‖d‖)
    (hE : ‖E‖ ≤ ‖d‖ / 2) (hd : d = h + E)
    (hpair : N * (‖d‖ ^ 2 - ‖E‖ ^ 2) = -⟪g, z⟫_ℝ) :
    b * (N * ‖h‖) ≤ 2 * ‖g‖ := by
  obtain ⟨hlower, hupper⟩ := cutoff_losses d E h hE hd
  apply cancel_cutoff_norm hb hN (norm_nonneg d) (norm_nonneg g) hupper
  have hneg : -⟪g, z⟫_ℝ ≤ ‖g‖ * ‖z‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  calc
    b * (N * (3 / 4 * ‖d‖ ^ 2)) ≤ b * (N * (‖d‖ ^ 2 - ‖E‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlower hN.le) hb
    _ = b * (-⟪g, z⟫_ℝ) := by rw [hpair]
    _ ≤ b * (‖g‖ * ‖z‖) := mul_le_mul_of_nonneg_left hneg hb
    _ = ‖g‖ * (b * ‖z‖) := mul_left_comm _ _ _
    _ ≤ ‖g‖ * ‖d‖ := mul_le_mul_of_nonneg_left hslot (norm_nonneg _)

end Bounds

theorem the_chosen_physical_correction_controls_the_zero_slot_without_a_second_solve :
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
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ (f : H₂) (a : X), ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
    (∀ a : X, Real.sqrt c₀ * ‖Z a‖ ≤ ‖δ a‖) ∧
    ∀ (f : H₂) (u v : X) (E h : H₁) (g : H₂) (N : ℝ),
      0 < N → ‖E‖ ≤ ‖δ u‖ / 2 → δ u = h + E →
      ⟪correct f, δ v⟫_ℝ = ⟪h, δ u + E⟫_ℝ →
      N * ⟪f, Z v⟫_ℝ = ⟪g, Z u⟫_ℝ →
      (‖δ u‖ ^ 2 - ‖E‖ ^ 2 = -⟪f, Z v⟫_ℝ) ∧
      Real.sqrt c₀ * (N * ‖h‖) ≤ 2 * ‖g‖ := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests δ c₀ correct hδ hc hbound hTests
  have hdual (f : H₂) (a : X) :
      ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ := by
    obtain ⟨J, δ', _proj, _c, _solve, _other, hJ, _, htrace,
      _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, hequiv, _⟩ :=
      OriginalThePhysicalGraphHasExactlyItsKernelCompatibleScalarCorrections.the_physical_graph_has_exactly_its_kernel_compatible_scalar_corrections
        S hS hFrames
    have hsame : δ' a = δ a := by
      apply Lp.ext
      filter_upwards [htrace a, hδ a] with q hq hq'
      apply PiLp.ext
      intro i
      exact (hq i).trans (hq' i).symm
    have hall : ∀ x : X, ⟪correct f, δ' x⟫_ℝ = -⟪f, J x⟫_ℝ :=
      (hequiv f (correct f)).mp (hTests f)
    have hj : J a = Z a := hJ a
    exact (congrArg (fun y : H₁ => ⟪correct f, y⟫_ℝ) hsame.symm).trans
      ((hall a).trans (congrArg (fun z : H₂ => -⟪f, z⟫_ℝ) hj))
  have hslot (a : X) : Real.sqrt c₀ * ‖Z a‖ ≤ ‖δ a‖ :=
    slot_control hc (fun f : H₂ => correct f) hbound (Z a) (δ a)
      (fun f => hdual f a)
  refine ⟨hdual, hslot, ?_⟩
  intro f u v E h g N hN hE hd htest hweight
  have henergy : ‖δ u‖ ^ 2 - ‖E‖ ^ 2 = -⟪f, Z v⟫_ℝ := by
    calc
      ‖δ u‖ ^ 2 - ‖E‖ ^ 2 = ⟪h, δ u + E⟫_ℝ := cutoff_pairing _ _ _ hd
      _ = ⟪correct f, δ v⟫_ℝ := htest.symm
      _ = -⟪f, Z v⟫_ℝ := hdual f v
  refine ⟨henergy, ?_⟩
  apply weighted_cutoff_estimate (Real.sqrt_nonneg c₀) hN (δ u) E h (Z u) g
    (hslot u) hE hd
  rw [henergy, mul_neg, hweight]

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
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
    0 < c₀ →
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) →
    (∀ f, Tests f (correct f)) →
    (∀ (f : H₂) (a : X), ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
    (∀ a : X, Real.sqrt c₀ * ‖Z a‖ ≤ ‖δ a‖) ∧
    ∀ (f : H₂) (u v : X) (E h : H₁) (g : H₂) (N : ℝ),
      0 < N → ‖E‖ ≤ ‖δ u‖ / 2 → δ u = h + E →
      ⟪correct f, δ v⟫_ℝ = ⟪h, δ u + E⟫_ℝ →
      N * ⟪f, Z v⟫_ℝ = ⟪g, Z u⟫_ℝ →
      (‖δ u‖ ^ 2 - ‖E‖ ^ 2 = -⟪f, Z v⟫_ℝ) ∧
      Real.sqrt c₀ * (N * ‖h‖) ≤ 2 * ‖g‖ := the_chosen_physical_correction_controls_the_zero_slot_without_a_second_solve.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalCorrectionControlsTheZeroSlotWithoutASecondSolve

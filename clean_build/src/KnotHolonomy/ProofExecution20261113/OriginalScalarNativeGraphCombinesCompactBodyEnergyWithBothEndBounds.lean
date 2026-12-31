import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphPairsTheTwoEndCutoffsWithItsCompactBodyRead
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds

universe u

open private integral_norm_sq_eq_lp_norm_sq lp_norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

open private trace_identifies_read from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphPairsTheTwoEndCutoffsWithItsCompactBodyRead

private theorem restricted_mass_le {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure P}
    (a : Lp V 2 μ) (B : Set P) :
    (∫ q in B, ‖a q‖ ^ 2 ∂μ) ≤ ‖a‖ ^ 2 := by
  calc
    _ ≤ ∫ q, ‖a q‖ ^ 2 ∂μ :=
      setIntegral_le_integral (lp_norm_sq_integrable a)
        (ae_of_all _ fun q => sq_nonneg ‖a q‖)
    _ = _ := integral_norm_sq_eq_lp_norm_sq a

private theorem two_end_energy_cover {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure P}
    (a l r : Lp V 2 μ) (B : Set P) (hB : MeasurableSet B)
    (h : ∀ᵐ q ∂μ, q ∉ B → (l q = a q ∨ r q = a q)) :
    ‖a‖ ^ 2 ≤ (∫ q in B, ‖a q‖ ^ 2 ∂μ) + (‖l‖ ^ 2 + ‖r‖ ^ 2) := by
  have ha := lp_norm_sq_integrable a
  have hl := lp_norm_sq_integrable l
  have hr := lp_norm_sq_integrable r
  have hpoint : ∀ᵐ q ∂μ.restrict Bᶜ, ‖a q‖ ^ 2 ≤ ‖l q‖ ^ 2 + ‖r q‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hB.compl] with q he hq
    rcases he hq with hleft | hright
    · rw [hleft]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hright]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have htail : (∫ q in Bᶜ, ‖a q‖ ^ 2 ∂μ) ≤ ‖l‖ ^ 2 + ‖r‖ ^ 2 := by
    calc
      _ ≤ ∫ q in Bᶜ, (‖l q‖ ^ 2 + ‖r q‖ ^ 2) ∂μ :=
        integral_mono_ae ha.restrict (hl.restrict.add hr.restrict) hpoint
      _ = (∫ q in Bᶜ, ‖l q‖ ^ 2 ∂μ) + (∫ q in Bᶜ, ‖r q‖ ^ 2 ∂μ) :=
        integral_add hl.restrict hr.restrict
      _ ≤ _ := add_le_add (restricted_mass_le l _) (restricted_mass_le r _)
  calc
    _ = ∫ q, ‖a q‖ ^ 2 ∂μ := (integral_norm_sq_eq_lp_norm_sq a).symm
    _ = (∫ q in B, ‖a q‖ ^ 2 ∂μ) + ∫ q in Bᶜ, ‖a q‖ ^ 2 ∂μ :=
      (integral_add_compl hB ha).symm
    _ ≤ _ := add_le_add le_rfl htail

private theorem normalize_gap {gap c d j r : ℝ}
    (hg : 0 < gap) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : gap * j ≤ d + (gap + 24576 * c ^ 2) * r) :
    j ≤ ((1 + (gap + 24576 * c ^ 2)) / gap) * (d + r) := by
  let k := gap + 24576 * c ^ 2
  have hk : 0 ≤ k := by unfold k; positivity
  have h₁ : d ≤ (1 + k) * d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hk : (1 : ℝ) ≤ 1 + k) hd
  have h₂ : k * r ≤ (1 + k) * r :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm j, mul_add]
  exact h.trans (add_le_add h₁ h₂)

private theorem combine_read_bounds {d j r x E C : ℝ}
    (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hx : x ≤ E * (d + j)) (hj : j ≤ C * (d + r)) :
    x ≤ E * (1 + C) * (d + r) := by
  calc
    _ ≤ E * (d + j) := hx
    _ ≤ E * ((d + r) + C * (d + r)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right hr) hj) hE
    _ = _ := by ring

private theorem graph_distance_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (δ : X →L[ℝ] Y) (R : X →L[ℝ] Z)
    (k : ℝ) (hk : 0 ≤ k)
    (h : ∀ x : X, ‖x‖ ^ 2 ≤ k * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2)) (x y : X) :
    ‖x - y‖ ≤ Real.sqrt k * (‖δ x - δ y‖ + ‖R x - R y‖) := by
  have hsum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  have hd := h (x - y)
  rw [map_sub, map_sub] at hd
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg k)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mp
  rw [mul_pow, Real.sq_sqrt hk]
  exact hd.trans (mul_le_mul_of_nonneg_left
    (hsum _ _ (norm_nonneg _) (norm_nonneg _)) hk)

theorem the_native_graph_combines_compact_body_energy_with_both_end_bounds :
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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    (∀ gap : ℝ, 0 < gap →
      (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
      ∀ x : X, gap * ‖J x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
        (gap + 24576 * c ^ 2) * ‖R x‖ ^ 2) ∧
    ∃ (Blarge : Set M) (C₀ : ℝ),
      IsCompact Blarge ∧ Q ⊆ Blarge ∧ Blarge ⊆ originalCompletionCompactBody disk 4 ∧
      0 < C₀ ∧
      (∀ x : X, (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤
        C₀ * (‖δ x‖ ^ 2 + ∫ q in {q : P | q.val ∈ Blarge}, ‖Z x q‖ ^ 2 ∂μ)) ∧
      (∀ x : X, (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤ C₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2)) ∧
      (∀ x : X, ‖A x‖ ^ 2 ≤ (∫ q in B, ‖A x q‖ ^ 2 ∂μ) +
        (‖A (Cut 1 x)‖ ^ 2 + ‖A (Cut 2 x)‖ ^ 2)) ∧
      ∀ gap C₁ : ℝ, 0 < gap →
        (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
        (∀ (i : Fin 3) (x : X), i ≠ 0 →
          ‖A (Cut i x)‖ ^ 2 ≤ C₁ * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) →
        ∃ E₀ C : ℝ, 0 < E₀ ∧ 0 < C ∧
          (∀ x : X, ‖x‖ ^ 2 ≤ E₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2)) ∧
          (∀ x : X, ‖J x‖ ^ 2 ≤ C * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2)) ∧
          (∀ x : X, ‖x‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2)) ∧
          (∀ x y : X, ‖x - y‖ ≤ Real.sqrt (E₀ * (1 + C)) *
            (‖δ x - δ y‖ + ‖R x - R y‖)) ∧
          (∀ x y : X, δ x = 0 → δ y = 0 →
            ‖x - y‖ ≤ Real.sqrt (E₀ * (1 + C)) * ‖R x - R y‖) ∧
          (∀ x y : X, δ x = δ y → R x = R y → x = y) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    height Q E angle hGeom hFrames B μB
  obtain ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hR, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail, hIMS⟩ :=
    OriginalScalarNativeGraphPairsTheTwoEndCutoffsWithItsCompactBodyRead.the_native_graph_pairs_the_two_end_cutoffs_with_its_compact_body_read
      S hGeom hFrames
  obtain ⟨Blarge, C₀, δ₀, hLarge, hSub, hBody, hC₀, hTrace₀, hEnergy⟩ :=
    OriginalScalarNativeGraphHasItsActualCompactBodyEnergy.the_same_original_scalar_native_graph_has_its_actual_compact_body_energy
      S hGeom hFrames 4 Q hCompact hInside
  have hδ : δ₀ = δ := by
    apply ContinuousLinearMap.ext
    intro x
    exact trace_identifies_read (A x) _ _ (hTrace₀ x) (hTrace x)
  rw [hδ] at hEnergy
  have hBodyEnergy (x : X) :
      (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤ C₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2) := by
    rw [hJ x]
    exact (hEnergy x).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (restricted_mass_le (Z x) _)) hC₀.le)
  have hMeasB : MeasurableSet B := by
    apply IsClosed.measurableSet
    change IsClosed ((Subtype.val : P → M) ⁻¹' Q)
    exact hCompact.isClosed.preimage continuous_subtype_val
  have hCover (x : X) :
      ‖A x‖ ^ 2 ≤ (∫ q in B, ‖A x q‖ ^ 2 ∂μ) +
        (‖A (Cut 1 x)‖ ^ 2 + ‖A (Cut 2 x)‖ ^ 2) :=
    two_end_energy_cover (A x) (A (Cut 1 x)) (A (Cut 2 x)) B hMeasB (hTail x)
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, hJ, hJbound, hNorm,
    hR, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail, hIMS,
    Blarge, C₀, hLarge, hSub, hBody, hC₀, hEnergy, hBodyEnergy, hCover, ?_⟩
  intro gap C₁ hgap hEnds hFirst
  let E₀ := 1 + C₀ + 2 * |C₁|
  let C := (1 + (gap + 24576 * c ^ 2)) / gap
  have hE₀ : 0 < E₀ := by
    unfold E₀
    positivity
  have hC : 0 < C := by
    unfold C
    positivity
  have hBound (i : Fin 3) (x : X) (hi : i ≠ 0) :
      ‖A (Cut i x)‖ ^ 2 ≤ |C₁| * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2) := by
    rw [hJ x]
    exact (hFirst i x hi).trans (mul_le_mul_of_nonneg_right
      (le_abs_self C₁) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hGlobal (x : X) : ‖x‖ ^ 2 ≤ E₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2) := by
    let D := ‖δ x‖ ^ 2 + ‖J x‖ ^ 2
    have hZ : ‖J x‖ ^ 2 ≤ D := le_add_of_nonneg_left (sq_nonneg _)
    have hA : ‖A x‖ ^ 2 ≤ C₀ * D + (|C₁| * D + |C₁| * D) :=
      (hCover x).trans (add_le_add (hBodyEnergy x)
        (add_le_add (hBound 1 x (by decide)) (hBound 2 x (by decide))))
    calc
      _ = ‖J x‖ ^ 2 + ‖A x‖ ^ 2 := hNorm x
      _ ≤ D + (C₀ * D + (|C₁| * D + |C₁| * D)) := add_le_add hZ hA
      _ = E₀ * D := by unfold E₀; ring
  have hCompactBound (x : X) : ‖J x‖ ^ 2 ≤ C * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2) :=
    normalize_gap hgap (sq_nonneg _) (sq_nonneg _) (hIMS gap hgap hEnds x)
  have hJoint (x : X) :
      ‖x‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2) :=
    combine_read_bounds (sq_nonneg _) hE₀.le (hGlobal x) (hCompactBound x)
  have hDiff := graph_distance_bound δ R (E₀ * (1 + C))
    (mul_nonneg hE₀.le (add_nonneg zero_le_one hC.le)) hJoint
  have hKernel (x y : X) (hx : δ x = 0) (hy : δ y = 0) :
      ‖x - y‖ ≤ Real.sqrt (E₀ * (1 + C)) * ‖R x - R y‖ := by
    have hd := hDiff x y
    rw [hx, hy, sub_self, norm_zero, zero_add] at hd
    exact hd
  refine ⟨E₀, C, hE₀, hC, hGlobal, hCompactBound, hJoint, hDiff, hKernel, ?_⟩
  intro x y hxy hr
  have hd := hDiff x y
  rw [hxy, hr, sub_self, sub_self, norm_zero, norm_zero, add_zero, mul_zero] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hd (norm_nonneg _)))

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
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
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
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    (∀ gap : ℝ, 0 < gap →
      (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
      ∀ x : X, gap * ‖J x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
        (gap + 24576 * c ^ 2) * ‖R x‖ ^ 2) ∧
    ∃ (Blarge : Set M) (C₀ : ℝ),
      IsCompact Blarge ∧ Q ⊆ Blarge ∧ Blarge ⊆ originalCompletionCompactBody disk 4 ∧
      0 < C₀ ∧
      (∀ x : X, (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤
        C₀ * (‖δ x‖ ^ 2 + ∫ q in {q : P | q.val ∈ Blarge}, ‖Z x q‖ ^ 2 ∂μ)) ∧
      (∀ x : X, (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤ C₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2)) ∧
      (∀ x : X, ‖A x‖ ^ 2 ≤ (∫ q in B, ‖A x q‖ ^ 2 ∂μ) +
        (‖A (Cut 1 x)‖ ^ 2 + ‖A (Cut 2 x)‖ ^ 2)) ∧
      ∀ gap C₁ : ℝ, 0 < gap →
        (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
        (∀ (i : Fin 3) (x : X), i ≠ 0 →
          ‖A (Cut i x)‖ ^ 2 ≤ C₁ * (‖δ x‖ ^ 2 + ‖Z x‖ ^ 2)) →
        ∃ E₀ C : ℝ, 0 < E₀ ∧ 0 < C ∧
          (∀ x : X, ‖x‖ ^ 2 ≤ E₀ * (‖δ x‖ ^ 2 + ‖J x‖ ^ 2)) ∧
          (∀ x : X, ‖J x‖ ^ 2 ≤ C * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2)) ∧
          (∀ x : X, ‖x‖ ^ 2 ≤ E₀ * (1 + C) * (‖δ x‖ ^ 2 + ‖R x‖ ^ 2)) ∧
          (∀ x y : X, ‖x - y‖ ≤ Real.sqrt (E₀ * (1 + C)) *
            (‖δ x - δ y‖ + ‖R x - R y‖)) ∧
          (∀ x y : X, δ x = 0 → δ y = 0 →
            ‖x - y‖ ≤ Real.sqrt (E₀ * (1 + C)) * ‖R x - R y‖) ∧
          (∀ x y : X, δ x = δ y → R x = R y → x = y) := the_native_graph_combines_compact_body_energy_with_both_end_bounds.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCombinesCompactBodyEnergyWithBothEndBounds

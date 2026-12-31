import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice
import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength)
open OriginalASDLinearizationToNativeFredholm (actualFarAmbient actualFarAmbient_iff_end_coordinates)
open ASDSectors
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarGraphEnergiesOnOneActualUncutEnd

universe u

open private original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private lp_norm_sq_integrable integral_norm_sq_eq_lp_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

/-- For an energy carried by a measurable region, the omitted part is null
as an integrand. This uses no assumption about the measure of the complement. -/
private theorem energy_on_region
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {R : Set P} (hR : MeasurableSet R)
    {f : P → ℝ} (hf : Integrable f μ)
    (hsupp : ∀ᵐ p ∂μ, p ∉ R → f p = 0) :
    Integrable f (μ.restrict R) ∧
    (∫ p, f p ∂μ.restrict R) = ∫ p, f p ∂μ := by
  have heq : R.indicator f =ᵐ[μ] f := by
    filter_upwards [hsupp] with p hp
    by_cases h : p ∈ R
    · exact Set.indicator_of_mem h f
    · exact (Set.indicator_of_notMem h f).trans (hp h).symm
  refine ⟨hf.integrableOn, ?_⟩
  calc
    (∫ p, f p ∂μ.restrict R) =
        ∫ p, R.indicator f p ∂μ := (integral_indicator hR).symm
    _ = ∫ p, f p ∂μ := integral_congr_ae heq

/-- Pull a genuine representative back from the restricted measure. The
time parametrization need not be injective where the time measure vanishes. -/
private theorem pull_energy
    {P W : Type*} [MeasurableSpace P] [MeasurableSpace W]
    {η : Measure P} {ρ : Measure W}
    {q : W → P} (hq : MeasurePreserving q ρ η)
    {f : P → ℝ} (hf : Integrable f η) :
    Integrable (fun w => f (q w)) ρ ∧
    (∫ w, f (q w) ∂ρ) = ∫ p, f p ∂η := by
  have hmap : Measure.map q ρ = η := hq.map_eq
  have hmeas : AEStronglyMeasurable f (Measure.map q ρ) := by
    rw [hmap]
    exact hf.aestronglyMeasurable
  refine ⟨hq.integrable_comp_of_integrable hf, ?_⟩
  calc
    (∫ w, f (q w) ∂ρ) =
        ∫ p, f p ∂Measure.map q ρ :=
      (integral_map hq.measurable.aemeasurable hmeas).symm
    _ = ∫ p, f p ∂η := by rw [hmap]

/-- Identify an explicitly computed scalar energy with the square of the
ambient Hilbert norm. All representative comparisons take place before
restriction, so they remain valid for the zero extension as well. -/
private theorem lp_energy_on_product
    {P W E : Type*} [MeasurableSpace P] [MeasurableSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure P} {ρ : Measure W}
    {R : Set P} (hR : MeasurableSet R)
    {q : W → P} (hq : MeasurePreserving q ρ (μ.restrict R))
    (v : Lp E 2 μ) (f : P → ℝ)
    (hrep : ∀ᵐ p ∂μ, f p = ‖v p‖ ^ 2)
    (hoff : ∀ᵐ p ∂μ, p ∉ R → v p = 0) :
    Integrable (fun w => f (q w)) ρ ∧
    (∫ w, f (q w) ∂ρ) = ‖v‖ ^ 2 := by
  have heq : f =ᵐ[μ] fun p => ‖v p‖ ^ 2 := hrep
  have hf : Integrable f μ :=
    (lp_norm_sq_integrable v).congr heq.symm
  have hsupp : ∀ᵐ p ∂μ, p ∉ R → f p = 0 := by
    filter_upwards [hrep, hoff] with p hp hzero
    intro hpR
    rw [hp, hzero hpR, norm_zero]
    norm_num
  obtain ⟨hfr, hres⟩ := energy_on_region hR hf hsupp
  obtain ⟨hprod, hpull⟩ := pull_energy hq hfr
  refine ⟨hprod, ?_⟩
  calc
    (∫ w, f (q w) ∂ρ) = ∫ p, f p ∂μ.restrict R := hpull
    _ = ∫ p, f p ∂μ := hres
    _ = ∫ p, ‖v p‖ ^ 2 ∂μ := integral_congr_ae heq
    _ = ‖v‖ ^ 2 := integral_norm_sq_eq_lp_norm_sq v

/-- The trace is a contraction of the actual first jet, so no separate
support hypothesis is needed for the codifferential. -/
private theorem trace_representative
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (v : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (T : P → EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    (R : Set P)
    (hT : ∀ᵐ p ∂μ, v p = T p)
    (hd : ∀ᵐ p ∂μ, ∀ i : Fin 4, d p i = -(∑ j : Fin 4, v p (j,j,i)))
    (hv : ∀ᵐ p ∂μ, p ∉ R → v p = 0) :
    (∀ᵐ p ∂μ, (∑ i : Fin 4, (-(∑ j : Fin 4, T p (j,j,i))) ^ 2) =
      ‖d p‖ ^ 2) ∧
    (∀ᵐ p ∂μ, p ∉ R → d p = 0) := by
  constructor
  · filter_upwards [hT, hd] with p hp ht
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : d p i = -(∑ j : Fin 4, T p (j,j,i)) := by
      rw [ht i, hp]
    exact congrArg (fun t : ℝ => t ^ 2) hi.symm
  · filter_upwards [hv, hd] with p hp ht
    intro hR
    ext i
    rw [ht i, hp hR]
    simp

theorem scalar_graph_energies_on_one_actual_uncut_end :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
  let q := fun w : ℝ × EndBase K side => (c (endTimeCylinder K side w)).val;
  let ρ := AxialLength.prod (endBaseVolume K ν side);
  ∀ (frame : ∀ p : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) p.val),
    SameSignedEndFrame S side c frame →
    MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side)) →
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (β : Core) (b : X), b.val = graph β →
      (∀ᵐ p ∂μ, p ∉ nativeEndRegion G side → Z b p = 0 ∧ A b p = 0) →
      (∀ w, (q w).val = canonicalEndPoint (disk := disk) side (endTimeCylinder K side w)) ∧
      let δstock := fun (p : P) (i : Fin 4) => -(∑ j : Fin 4, readOne β.val p (j,j,i));
      let z := fun w => ‖readZero β.val (q w)‖ ^ 2;
      let a := fun w => ‖readOne β.val (q w)‖ ^ 2;
      let b₀ := fun w => ∑ i : Fin 4, (δstock (q w) i) ^ 2;
      Integrable z ρ ∧ Integrable a ρ ∧ Integrable b₀ ρ ∧
      (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 ∧
      (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 ∧
      (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 ∧
      Integrable (fun w => z w + a w) ρ ∧
      (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 ∧
      ∀ gap L : ℝ,
        Integrable (fun w => b₀ w - gap * z w) ρ ∧
        Integrable (fun w => L * b₀ w - a w) ρ ∧
        ((0 ≤ ∫ w, b₀ w - gap * z w ∂ρ) ↔ gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2) ∧
        ((0 ≤ ∫ w, L * b₀ w - a w ∂ρ) ↔ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2) := by
  intro K disk ν omega S hG side c G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z q ρ frame hFrame hq δ hδ β b hb hoff
  let _ : BorelSpace P := ⟨rfl⟩
  have hcanonical (w : ℝ × EndBase K side) :
      (q w).val = canonicalEndPoint (disk := disk) side (endTimeCylinder K side w) := by
    obtain ⟨_, heq, _⟩ := hFrame (endTimeCylinder K side w)
    exact congrArg (fun p : P => p.val) heq.symm
  refine ⟨hcanonical, ?_⟩
  intro δstock z a b₀
  let R := nativeEndRegion G side
  have hOpen : IsOpen R :=
    (original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG).1 side
  have hR : MeasurableSet R := hOpen.measurableSet
  have hzVal :
      Z b = β.property.2.2.2.2.1.toLp (readZero β.val) := by
    exact congrArg (fun v : WithLp 2 (H₂ × H₃) => (WithLp.ofLp v).1) hb
  have haVal :
      A b = β.property.2.2.2.2.2.toLp (readOne β.val) := by
    exact congrArg (fun v : WithLp 2 (H₂ × H₃) => (WithLp.ofLp v).2) hb
  have hzRead : ∀ᵐ p ∂μ, Z b p = readZero β.val p := by
    rw [hzVal]
    exact β.property.2.2.2.2.1.coeFn_toLp
  have haRead : ∀ᵐ p ∂μ, A b p = readOne β.val p := by
    rw [haVal]
    exact β.property.2.2.2.2.2.coeFn_toLp
  have hzOff : ∀ᵐ p ∂μ, p ∉ R → Z b p = 0 := by
    filter_upwards [hoff] with p hp
    exact fun h => (hp h).1
  have haOff : ∀ᵐ p ∂μ, p ∉ R → A b p = 0 := by
    filter_upwards [hoff] with p hp
    exact fun h => (hp h).2

  -- The two graph representatives need not coincide pointwise with
  -- the smooth fields. Their ambient almost-everywhere equalities suffice.
  let Z₂ := fun p : P => ‖readZero β.val p‖ ^ 2
  let A₂ := fun p : P => ‖readOne β.val p‖ ^ 2
  let D₂ := fun p : P => ∑ i : Fin 4, (δstock p i) ^ 2
  have hzRep : ∀ᵐ p ∂μ, Z₂ p = ‖Z b p‖ ^ 2 := by
    filter_upwards [hzRead] with p hp
    exact congrArg (fun v : V₂ => ‖v‖ ^ 2) hp.symm
  have haRep : ∀ᵐ p ∂μ, A₂ p = ‖A b p‖ ^ 2 := by
    filter_upwards [haRead] with p hp
    exact congrArg (fun v : V₃ => ‖v‖ ^ 2) hp.symm
  have hdRows :
      (∀ᵐ p ∂μ, D₂ p = ‖δ b p‖ ^ 2) ∧
      (∀ᵐ p ∂μ, p ∉ R → δ b p = 0) :=
    trace_representative (A b) (δ b) (readOne β.val) R haRead (hδ b) haOff

  have hzProduct :
      Integrable z ρ ∧ (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 :=
    lp_energy_on_product hR hq (Z b) Z₂ hzRep hzOff
  have haProduct :
      Integrable a ρ ∧ (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 :=
    lp_energy_on_product hR hq (A b) A₂ haRep haOff
  have hdProduct :
      Integrable b₀ ρ ∧ (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 :=
    lp_energy_on_product hR hq (δ b) D₂ hdRows.1 hdRows.2
  -- Recover the full graph norm, then transfer both scalar inequalities
  -- needed for the core-to-closure step without changing their constants.
  have hgraph : ‖b‖ ^ 2 = ‖Z b‖ ^ 2 + ‖A b‖ ^ 2 := by
    change ‖b.val‖ ^ 2 =
      ‖(WithLp.ofLp b.val).1‖ ^ 2 + ‖(WithLp.ofLp b.val).2‖ ^ 2
    exact WithLp.prod_norm_sq_eq_of_L2 b.val
  have hsum : (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 := by
    calc
      (∫ w, z w + a w ∂ρ) =
          (∫ w, z w ∂ρ) + ∫ w, a w ∂ρ :=
        integral_add hzProduct.1 haProduct.1
      _ = ‖Z b‖ ^ 2 + ‖A b‖ ^ 2 := congrArg₂ (· + ·) hzProduct.2 haProduct.2
      _ = ‖b‖ ^ 2 := hgraph.symm
  refine ⟨hzProduct.1, haProduct.1, hdProduct.1,
    hzProduct.2, haProduct.2, hdProduct.2,
    hzProduct.1.add haProduct.1, hsum, ?_⟩
  intro gap L
  have hgap : Integrable (fun w => gap * z w) ρ :=
    hzProduct.1.const_mul gap
  have hL : Integrable (fun w => L * b₀ w) ρ :=
    hdProduct.1.const_mul L
  have hlow : (∫ w, b₀ w - gap * z w ∂ρ) =
      ‖δ b‖ ^ 2 - gap * ‖Z b‖ ^ 2 := by
    calc
      (∫ w, b₀ w - gap * z w ∂ρ) =
          (∫ w, b₀ w ∂ρ) - ∫ w, gap * z w ∂ρ :=
        integral_sub hdProduct.1 hgap
      _ = ‖δ b‖ ^ 2 - gap * ‖Z b‖ ^ 2 := by
        rw [integral_const_mul, hdProduct.2, hzProduct.2]
  have hhigh : (∫ w, L * b₀ w - a w ∂ρ) =
      L * ‖δ b‖ ^ 2 - ‖A b‖ ^ 2 := by
    calc
      (∫ w, L * b₀ w - a w ∂ρ) =
          (∫ w, L * b₀ w ∂ρ) - ∫ w, a w ∂ρ :=
        integral_sub hL haProduct.1
      _ = L * ‖δ b‖ ^ 2 - ‖A b‖ ^ 2 := by
        rw [integral_const_mul, hdProduct.2, haProduct.2]
  refine ⟨hdProduct.1.sub hgap, hL.sub haProduct.1, ?_, ?_⟩
  · rw [hlow, sub_nonneg]
  · rw [hhigh, sub_nonneg]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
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
  let q := fun w : ℝ × EndBase K side => (c (endTimeCylinder K side w)).val;
  let ρ := AxialLength.prod (endBaseVolume K ν side);
  ∀ (frame : ∀ p : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) p.val),
    SameSignedEndFrame S side c frame →
    MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side)) →
    ∀ δ : X →L[ℝ] H₁,
      (∀ x : X, ∀ᵐ p ∂μ, ∀ i : Fin 4, δ x p i = -(∑ j : Fin 4, A x p (j,j,i))) →
    ∀ (β : Core) (b : X), b.val = graph β →
      (∀ᵐ p ∂μ, p ∉ nativeEndRegion G side → Z b p = 0 ∧ A b p = 0) →
      (∀ w, (q w).val = canonicalEndPoint (disk := disk) side (endTimeCylinder K side w)) ∧
      let δstock := fun (p : P) (i : Fin 4) => -(∑ j : Fin 4, readOne β.val p (j,j,i));
      let z := fun w => ‖readZero β.val (q w)‖ ^ 2;
      let a := fun w => ‖readOne β.val (q w)‖ ^ 2;
      let b₀ := fun w => ∑ i : Fin 4, (δstock (q w) i) ^ 2;
      Integrable z ρ ∧ Integrable a ρ ∧ Integrable b₀ ρ ∧
      (∫ w, z w ∂ρ) = ‖Z b‖ ^ 2 ∧
      (∫ w, a w ∂ρ) = ‖A b‖ ^ 2 ∧
      (∫ w, b₀ w ∂ρ) = ‖δ b‖ ^ 2 ∧
      Integrable (fun w => z w + a w) ρ ∧
      (∫ w, z w + a w ∂ρ) = ‖b‖ ^ 2 ∧
      ∀ gap L : ℝ,
        Integrable (fun w => b₀ w - gap * z w) ρ ∧
        Integrable (fun w => L * b₀ w - a w) ρ ∧
        ((0 ≤ ∫ w, b₀ w - gap * z w ∂ρ) ↔ gap * ‖Z b‖ ^ 2 ≤ ‖δ b‖ ^ 2) ∧
        ((0 ≤ ∫ w, L * b₀ w - a w ∂ρ) ↔ ‖A b‖ ^ 2 ≤ L * ‖δ b‖ ^ 2) := scalar_graph_energies_on_one_actual_uncut_end.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarGraphEnergiesOnOneActualUncutEnd

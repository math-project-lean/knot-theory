import KnotHolonomy.ProofExecution20261113.OriginalTwoCutEndsCarryANullPhysicalDefect
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows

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

set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTwoCutEndsCarryANullPhysicalDefect
open OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedGraphSequencesCarryANullPhysicalDefect

universe u

section GraphRows

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

private theorem trace_zero_forces_closed
    (A : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
    (δ d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (hδ : ∀ᵐ q ∂μ, ∀ i : Fin 4, δ q i = -(∑ j : Fin 4, A q (j,j,i)))
    (hker : d = 0 ↔ δ = 0)
    (htrace : ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A q (j,j,i)) = 0) :
    d = 0 := by
  apply hker.mpr
  apply Lp.ext
  have hz : (fun q => (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) q) =ᵐ[μ]
      fun _ => (0 : EuclideanSpace ℝ (Fin 4)) :=
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 μ
  filter_upwards [hδ, htrace, hz] with q hq ht hzero
  refine Eq.trans ?_ hzero.symm
  apply PiLp.ext
  intro i
  exact (hq i).trans ((congrArg Neg.neg (ht i)).trans neg_zero)

/- The second graph component is an L² class. Passing to the jet of the
   given core element uses its own MemLp witness on the original measure. -/
private theorem rows_on_the_given_graph
    {J : Type*} [NormedAddCommGroup J]
    (W : J → Fin 4 → ℝ)
    (A : Lp J 2 μ) (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (F : P → J) (hF : MemLp F 2 μ)
    (hA : A = hF.toLp F)
    (hd : ∀ᵐ q ∂μ, ∀ i : Fin 4, d q i = W (A q) i) :
    ∀ᵐ q ∂μ, ∀ i : Fin 4, d q i = W (F q) i := by
  have heq : (fun q => A q) =ᵐ[μ] F := by
    rw [hA]
    exact hF.coeFn_toLp
  filter_upwards [hd, heq] with q hq he
  intro i
  exact (hq i).trans (congrArg (fun z => W z i) he)

private theorem pack_four_rows
    (d : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (F : P → Fin 4 → ℝ)
    (hd : ∀ᵐ q ∂μ, ∀ i, d q i = F q i) :
    ∀ᵐ q ∂μ, d q = (WithLp.toLp 2 (F q) : EuclideanSpace ℝ (Fin 4)) := by
  filter_upwards [hd] with q hq
  apply PiLp.ext
  exact hq

end GraphRows

section CutReads

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)

/- Outside the genuine time interval the inverse in the definition of the
   read has a fallback value. On the pushed-forward measure it is an inverse. -/
private theorem time_product_right_inverse_ae
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c) :
    ∀ᵐ z ∂uncutRealTimeProduct K ν e,
      endTimeProduct K e (endTimeCylinder K e z) = z := by
  obtain ⟨_, hT, _, hMapT, _⟩ := hc
  rw [← hMapT, hT.ae_map_iff]
  apply Eventually.of_forall
  intro w
  rw [endTimeCylinder_endTimeProduct]

private theorem physical_read_on_product
    (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (D : NativeP S → ℝ) (T : NativeP S → EuclideanSpace ℝ (Fin 4))
    (χ : ℝ → ℝ) (E : ℝ × EndBase K e → EuclideanSpace ℝ (Fin 3)) :
    letI : MeasurableSpace (NativeP S) := borel _
    let μ := S.measure
    let ρ := uncutRealTimeProduct K ν e
    let R := nativeEndRegion S.completion e
    let j := fun w => (c w).val
    let r := fun z => j (endTimeCylinder K e z)
    MeasurePreserving r ρ (μ.restrict R) →
    (∀ᵐ q ∂μ, ∀ w, q = j w →
      D q = 2 * ((1 - χ w.2.val) ^ 2 * ‖T q‖ ^ 2 + ‖E (endTimeProduct K e w)‖ ^ 2)) →
    ∀ᵐ z ∂ρ, D (r z) = 2 * ((1 - χ z.1) ^ 2 * ‖T (r z)‖ ^ 2 + ‖E z‖ ^ 2) := by
  let _ : MeasurableSpace (NativeP S) := borel _
  intro μ ρ R j r hr hD
  have hR : ∀ᵐ q ∂μ.restrict R, ∀ w, q = j w →
      D q = 2 * ((1 - χ w.2.val) ^ 2 * ‖T q‖ ^ 2 + ‖E (endTimeProduct K e w)‖ ^ 2) :=
    ae_restrict_of_ae hD
  have hread := hr.quasiMeasurePreserving.ae hR
  filter_upwards [hread, time_product_right_inverse_ae S e c hc] with z hz hinv
  have hv := hz (endTimeCylinder K e z) rfl
  have ht : (endTimeCylinder K e z).2.val = z.1 := congrArg Prod.fst hinv
  rw [ht, hinv] at hv
  exact hv

end CutReads

/-- For the caller's approximating graph sequence, identify the exterior rows
with the cyclic sums of its own smooth first jets. The physical and product
formulas refer to the same nonnegative error and the same pasted field. -/
theorem closed_graph_sequences_carry_a_null_physical_defect :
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
  S.GeometryConditions →
  ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let U := EuclideanSpace ℝ (Fin 3)
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    ∃ d : X →L[ℝ] H₁,
      (∀ z : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, d z q i = W (A z q) i) ∧
      ∀ x : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) →
      ∀ (β : ℕ → Core) (y : ℕ → X),
      (∀ n, (y n).val = graph (β n)) → Tendsto y atTop (𝓝 x) →
      d x = 0 ∧ Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, d (y n) q i = W (readOne (β n).val q) i) ∧
      let T := fun n q => (WithLp.toLp 2 (W (readOne (β n).val q)) : V₁)
      ∀ v : ℕ → Lp V₂ 2 μ,
      ∀ f : ∀ e, ℕ → ℝ × EndBase K e → V₂,
      (∀ e n, MemLp (f e n) 2 (ρ e)) →
      (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) →
      ∀ E : ∀ e, ℕ → ℝ × EndBase K e → U,
      (∀ e n, MemLp (E e n) 2 (ρ e)) →
      (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
      (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) →
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1) →
      ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
        (∀ n, MemLp (u n) 2 μ) ∧
        (∀ n, ∀ q ∈ C, u n q = v n q) ∧
        (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
        (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
        (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
        (∀ n, Integrable (D n) μ) ∧
        (∀ n q, 0 ≤ D n q) ∧
        Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
        (∀ n, ∀ q ∈ C, D n q = 2 * ‖d (y n) q‖ ^ 2) ∧
        (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖d (y n) (j e w)‖ ^ 2 +
          ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
        (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
          u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
        (∀ n, ∀ᵐ q ∂μ,
          (q ∈ C → D n q = 2 * ‖T n q‖ ^ 2) ∧
          (∀ e w, q = j e w → D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖T n q‖ ^ 2 +
            ‖E e n (endTimeProduct K e w)‖ ^ 2))) ∧
        (∀ n e, ∀ᵐ z ∂ρ e,
          D n (endRead e z) = 2 * ((1 - χ z.1) ^ 2 * ‖T n (endRead e z)‖ ^ 2 +
            ‖E e n z‖ ^ 2)) := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A Z W
    hFrames hS c hc U ρ C R j endRead
  obtain ⟨_, _, δ, d, _, hδ, _, hd, _, hker, _⟩ :=
    the_original_scalar_self_dual_graph_has_its_actual_closed_exterior_rows S hFrames
  have hdW (z : X) : ∀ᵐ q ∂μ, ∀ i : Fin 4, d z q i = W (A z q) i := by
    filter_upwards [hd z] with q hq
    exact fun i => (hq i).1
  refine ⟨d, hdW, ?_⟩
  intro x htrace β y hgraph hy
  have hx : d x = 0 :=
    trace_zero_forces_closed (A x) (δ x) (d x) (hδ x) (hker x) htrace
  have hlim : Tendsto (fun n => d (y n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => d (y n)) atTop (𝓝 (d x)) :=
      (d.continuous.tendsto x).comp hy
    rw [hx] at ht
    exact ht
  have hrow (n : ℕ) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, d (y n) q i = W (readOne (β n).val q) i := by
    have ha : A (y n) =
        (β n).property.2.2.2.2.2.toLp (readOne (β n).val) :=
      congrArg (fun z : WithLp 2 (H₂ × H₃) => (WithLp.ofLp z).2) (hgraph n)
    exact rows_on_the_given_graph W (A (y n)) (d (y n)) (readOne (β n).val)
      (β n).property.2.2.2.2.2 ha (hdW (y n))
  refine ⟨hx, hlim, hrow, ?_⟩
  intro T v f hf hf0 E hE hElim hE0 χ hχ hunit hχ1
  have hT (n : ℕ) : ∀ᵐ q ∂μ, d (y n) q = T n q :=
    pack_four_rows (d (y n)) (fun q => W (readOne (β n).val q)) (hrow n)
  obtain ⟨u, D, hu, huC, huR, hpres, hread, hD, hpos, hDlim, hDC, hDR, hfar⟩ :=
    two_cut_ends_carry_a_null_physical_defect S hS c hc v f hf hf0
      (fun n => d (y n)) hlim E hE hElim hE0 χ hχ hunit hχ1
  have hphysical (n : ℕ) : ∀ᵐ q ∂μ,
      (q ∈ C → D n q = 2 * ‖T n q‖ ^ 2) ∧
      (∀ a w, q = j a w → D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖T n q‖ ^ 2 +
        ‖E a n (endTimeProduct K a w)‖ ^ 2)) := by
    filter_upwards [hT n] with q hq
    constructor
    · intro hcore
      rw [hDC n q hcore, hq]
    · intro a w heq
      rw [← hq, heq]
      exact hDR n a w
  refine ⟨u, D, hu, huC, huR, hpres, hread, hD, hpos, hDlim,
    hDC, hDR, hfar, hphysical, ?_⟩
  intro n a
  exact physical_read_on_product S a (c a) (hc a) (D n) (T n) χ (E a n) (hpres a)
    ((hphysical n).mono fun _ h => h.2 a)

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
  S.GeometryConditions →
  ∀ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    (∀ e, ActualUncutEndRead S e (c e)) →
    let U := EuclideanSpace ℝ (Fin 3)
    let ρ := uncutRealTimeProduct K ν
    let C := nativeCore S.completion
    let R := nativeEndRegion S.completion
    let j := fun e (w : NativeEndCylinder K e) => (c e w).val
    let endRead := fun e (x : ℝ × EndBase K e) => j e (endTimeCylinder K e x)
    ∃ d : X →L[ℝ] H₁,
      (∀ z : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, d z q i = W (A z q) i) ∧
      ∀ x : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x q (k,k,i)) = 0) →
      ∀ (β : ℕ → Core) (y : ℕ → X),
      (∀ n, (y n).val = graph (β n)) → Tendsto y atTop (𝓝 x) →
      d x = 0 ∧ Tendsto (fun n => d (y n)) atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ q ∂μ, ∀ i : Fin 4, d (y n) q i = W (readOne (β n).val q) i) ∧
      let T := fun n q => (WithLp.toLp 2 (W (readOne (β n).val q)) : V₁)
      ∀ v : ℕ → Lp V₂ 2 μ,
      ∀ f : ∀ e, ℕ → ℝ × EndBase K e → V₂,
      (∀ e n, MemLp (f e n) 2 (ρ e)) →
      (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → f e n x = 0) →
      ∀ E : ∀ e, ℕ → ℝ × EndBase K e → U,
      (∀ e n, MemLp (E e n) 2 (ρ e)) →
      (∀ e, Tendsto (fun n => ∫ x, ‖E e n x‖ ^ 2 ∂ρ e) atTop (𝓝 0)) →
      (∀ e n (x : ℝ × EndBase K e), (7 : ℝ) / 4 ≤ x.1 → E e n x = 0) →
      ∀ χ : ℝ → ℝ, Continuous χ → (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
      (∀ t ≥ (7 : ℝ) / 4, χ t = 1) →
      ∃ (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
        (∀ n, MemLp (u n) 2 μ) ∧
        (∀ n, ∀ q ∈ C, u n q = v n q) ∧
        (∀ n e w, u n (j e w) = f e n (endTimeProduct K e w)) ∧
        (∀ e, MeasurePreserving (endRead e) (ρ e) (μ.restrict (R e))) ∧
        (∀ n e, ∀ᵐ x ∂ρ e, u n (endRead e x) = f e n x) ∧
        (∀ n, Integrable (D n) μ) ∧
        (∀ n q, 0 ≤ D n q) ∧
        Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) ∧
        (∀ n, ∀ q ∈ C, D n q = 2 * ‖d (y n) q‖ ^ 2) ∧
        (∀ n e w, D n (j e w) = 2 * ((1 - χ w.2.val) ^ 2 * ‖d (y n) (j e w)‖ ^ 2 +
          ‖E e n (endTimeProduct K e w)‖ ^ 2)) ∧
        (∀ n e (w : NativeEndCylinder K e), (7 : ℝ) / 4 ≤ w.2.val →
          u n (j e w) = 0 ∧ D n (j e w) = 0) ∧
        (∀ n, ∀ᵐ q ∂μ,
          (q ∈ C → D n q = 2 * ‖T n q‖ ^ 2) ∧
          (∀ e w, q = j e w → D n q = 2 * ((1 - χ w.2.val) ^ 2 * ‖T n q‖ ^ 2 +
            ‖E e n (endTimeProduct K e w)‖ ^ 2))) ∧
        (∀ n e, ∀ᵐ z ∂ρ e,
          D n (endRead e z) = 2 * ((1 - χ z.1) ^ 2 * ‖T n (endRead e z)‖ ^ 2 +
            ‖E e n z‖ ^ 2)) := closed_graph_sequences_carry_a_null_physical_defect.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClosedGraphSequencesCarryANullPhysicalDefect

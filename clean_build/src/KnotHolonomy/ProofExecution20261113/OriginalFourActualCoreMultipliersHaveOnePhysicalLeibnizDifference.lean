import KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest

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

namespace KnotHolonomy.ProofExecution20261113.OriginalFourActualCoreMultipliersHaveOnePhysicalLeibnizDifference

universe u

-- Only the restriction of Y to the target is smooth. Multiplication by
-- the cutoff gives a function on the entire model, including the boundary.
private theorem extend_multiplier
    {U K : Set (Model 4)} (hU : IsOpen U) (hK : K ⊆ U)
    (χ Y : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ K)
    (hY : ContDiffOn ℝ ∞ Y U) :
    ContDiff ℝ ∞ (fun w => χ w * Y w) ∧
    HasCompactSupport (fun w => χ w * Y w) ∧
    tsupport (fun w => χ w * Y w) ⊆ K := by
  have hsub : tsupport (fun w => χ w * Y w) ⊆ K :=
    (tsupport_mul_subset_left (f := χ) (g := Y)).trans hs
  refine ⟨?_, hc.mul_right (f' := Y), hsub⟩
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : w ∈ U
  · exact hχ.contDiffAt.mul (hY.contDiffAt (hU.mem_nhds hw))
  have hout : w ∉ tsupport (fun v => χ v * Y v) :=
    fun h => hw (hK (hsub h))
  have hzero : (fun v => χ v * Y v) =ᶠ[𝓝 w] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hout
  exact contDiffAt_const.congr_of_eventuallyEq hzero

-- The two branches refer to the chart source and the model support,
-- respectively. No claim is needed about the extension of a chart map.
private theorem outside_scalar
    {K : Set (Model 4)} (ψ : Model 4 → ℝ) (hs : tsupport ψ ⊆ K)
    (A : Prop) [Decidable A] (w : Model 4) (v : Fin 4 → Model 4)
    (hout : ¬A ∨ w ∉ K) :
    (if A then ψ w else 0) = 0 ∧
    ∀ k, (if A then fderiv ℝ ψ w (v k) else 0) = 0 := by
  by_cases ha : A
  · have hw : w ∉ tsupport ψ := fun h => (hout.resolve_left (not_not.mpr ha)) (hs h)
    have hzero : ψ =ᶠ[𝓝 w] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hw
    have hd : fderiv ℝ ψ w = 0 := fderiv_of_notMem_tsupport ℝ hw
    rw [ite_eq_left ha]
    refine ⟨hzero.eq_of_nhds, ?_⟩
    intro k
    rw [ite_eq_left ha, hd]
    rfl
  exact ⟨ite_eq_right ha, fun _ => ite_eq_right ha⟩

private theorem zero_contraction
    (T : EuclideanSpace ℝ (Fin 4)) (b : Fin 4 → ℝ)
    (rows : Fin 4 → Fin 4 → ℝ) (t : ℝ) (d : Fin 4 → ℝ)
    (hT : ∀ l, T l = t * b l - ∑ k, d k * rows l k)
    (ht : t = 0) (hd : ∀ k, d k = 0) :
    T = 0 := by
  apply PiLp.ext
  intro l
  change T l = (0 : ℝ)
  rw [hT l, ht]
  simp only [hd, zero_mul, Finset.sum_const_zero, sub_zero]

-- Split the two terms before contracting. In particular, the term
-- containing dχ still evaluates the original form, not the localized one.
private theorem split_contraction
    (a b : ℝ) (da db rows : Fin 4 → ℝ) :
    (∑ k, (a * db k + b * da k) * rows k) =
      (∑ k, db k * (a * rows k)) + b * ∑ k, da k * rows k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

private theorem product_in_frame
    (χ Y : Model 4 → ℝ) (w : Model 4)
    (hχ : DifferentiableAt ℝ χ w) (hY : DifferentiableAt ℝ Y w)
    (v : Fin 4 → Model 4) (rows : Fin 4 → ℝ) :
    (∑ k, fderiv ℝ (fun x => χ x * Y x) w (v k) * rows k) =
      (∑ k, fderiv ℝ Y w (v k) * (χ w * rows k)) +
      Y w * ∑ k, fderiv ℝ χ w (v k) * rows k := by
  rw [fderiv_fun_mul hχ hY]
  exact split_contraction (χ w) (Y w)
    (fun k => fderiv ℝ χ w (v k)) (fun k => fderiv ℝ Y w (v k)) rows

private theorem subtract_common_derivative
    (χ Y : Model 4 → ℝ) (w : Model 4)
    (hχ : DifferentiableAt ℝ χ w) (hY : DifferentiableAt ℝ Y w)
    (v : Fin 4 → Model 4) (rows localized : Fin 4 → ℝ)
    (hrows : ∀ k, localized k = χ w * rows k)
    (original first second : ℝ)
    (hfirst : first = χ w * original -
      ∑ k, fderiv ℝ χ w (v k) * rows k)
    (hsecond : second = χ w * Y w * original -
      ∑ k, fderiv ℝ (fun x => χ x * Y x) w (v k) * rows k) :
    second = Y w * first - ∑ k, fderiv ℝ Y w (v k) * localized k := by
  rw [hsecond, hfirst, product_in_frame χ Y w hχ hY v rows]
  simp only [hrows]
  ring



theorem four_actual_core_multipliers_have_one_physical_leibniz_difference :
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ (z : Model 4) (R : ℝ), 0 < R →
      let K := Metric.closedBall z (R / 2);
      K ⊆ c.target →
      ∀ χ : Model 4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ K →
      ∀ (Y : Fin 4 → Model 4 → ℝ), (∀ i, ContDiffOn ℝ ∞ (Y i) c.target) →
      ∀ β : Core, ∃ (Γ : Core) (H : Fin 4 → Core),
        (∀ q : P, Γ.val q = (if q ∈ c.source then χ (c q) else 0) • β.val q) ∧
        (∀ i q, (H i).val q = Y i (c q) • Γ.val q) ∧
        (∀ q : P, q ∈ c.source → c q ∈ K → ∀ i l : Fin 4,
          traceRead (H i) q l = Y i (c q) * traceRead Γ q l -
            ∑ k : Fin 4, fderiv ℝ (Y i) (c q) (j q (e q k)) * Γ.val q ![e q k,e q l]) ∧
        (∀ q : P, (q ∉ c.source ∨ c q ∉ K) →
          Γ.val q = 0 ∧ traceRead Γ q = 0 ∧ ∀ i, traceRead (H i) q = 0) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ F e Dref tensor hodge readZero readOne Core hFrames traceRead p c j z R _hR K hK χ hχ hc hs Y hY β
  have hopen : IsOpen c.target := isOpen_extChartAt_target p
  let ψ := fun (i : Fin 4) (w : Model 4) => χ w * Y i w
  have hψ (i : Fin 4) :
      ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ K :=
    extend_multiplier hopen hK χ (Y i) hχ hc hs (hY i)

  -- Keep the two pullbacks in the same chart. All five applications
  -- use the same starting β, so their original traces coincide.
  let t := fun (f : Model 4 → ℝ) (q : P) =>
    if q ∈ c.source then f (c q) else 0
  let v := fun (q : P) (k : Fin 4) => j q (e q k)
  let d := fun (f : Model 4 → ℝ) (q : P) (k : Fin 4) =>
    if q ∈ c.source then fderiv ℝ f (c q) (v q k) else 0
  let rows := fun (q : P) (l k : Fin 4) => β.val q ![e q k,e q l]
  obtain ⟨Γ, hΓ, _, hΓtrace⟩ :=
    (OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest.multiplying_the_same_physical_core_by_one_regular_scalar_test
      S hS hFrames p χ hχ hc (hs.trans hK)).2.2 β
  have hfirst (q : P) (l : Fin 4) :
      traceRead Γ q l = t χ q * traceRead β q l -
        ∑ k, d χ q k * rows q l k :=
    hΓtrace q l
  have hex (i : Fin 4) :
      ∃ η : Core,
        (∀ q, η.val q = t (ψ i) q • β.val q) ∧
        ∀ q l, traceRead η q l = t (ψ i) q * traceRead β q l -
          ∑ k, d (ψ i) q k * rows q l k := by
    obtain ⟨hd, hcompact, hsup⟩ := hψ i
    obtain ⟨η, hη, _, htrace⟩ :=
      (OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest.multiplying_the_same_physical_core_by_one_regular_scalar_test
        S hS hFrames p (ψ i) hd hcompact (hsup.trans hK)).2.2 β
    exact ⟨η, hη, htrace⟩
  choose H hH hsecond using hex

  have ht (f : Model 4 → ℝ) (q : P) (hq : q ∈ c.source) :
      t f q = f (c q) := ite_eq_left hq
  have hd (f : Model 4 → ℝ) (q : P) (hq : q ∈ c.source) (k : Fin 4) :
      d f q k = fderiv ℝ f (c q) (v q k) := ite_eq_left hq

  -- This is a global equality of forms even where the model coefficient
  -- Y i (c q) has no assumed regularity.
  have hmul (i : Fin 4) (q : P) :
      (H i).val q = Y i (c q) • Γ.val q := by
    have heq : t (ψ i) q = Y i (c q) * t χ q := by
      by_cases hq : q ∈ c.source
      · rw [ht _ q hq, ht _ q hq]
        exact mul_comm _ _
      · simp only [t, ite_eq_right hq, mul_zero]
    rw [hH i q, heq, mul_smul, hΓ q]

  refine ⟨Γ, H, hΓ, hmul, ?_, ?_⟩
  · intro q hq hw i l
    have hYw : DifferentiableAt ℝ (Y i) (c q) :=
      ((hY i).contDiffAt (hopen.mem_nhds (hK hw))).differentiableAt (by simp)
    have hχw : DifferentiableAt ℝ χ (c q) :=
      hχ.differentiable (by simp) (c q)
    let localized := fun k : Fin 4 => Γ.val q ![e q k,e q l]
    have hloc (k : Fin 4) : localized k = χ (c q) * rows q l k := by
      change Γ.val q ![e q k,e q l] = _
      have hval : Γ.val q = χ (c q) • β.val q := by
        calc
          Γ.val q = t χ q • β.val q := hΓ q
          _ = χ (c q) • β.val q := by rw [ht χ q hq]
      rw [hval]
      rfl
    have h₁ : traceRead Γ q l = χ (c q) * traceRead β q l -
        ∑ k, fderiv ℝ χ (c q) (v q k) * rows q l k := by
      rw [hfirst q l, ht χ q hq]
      simp only [hd χ q hq]
    have h₂ : traceRead (H i) q l = ψ i (c q) * traceRead β q l -
        ∑ k, fderiv ℝ (ψ i) (c q) (v q k) * rows q l k := by
      rw [hsecond i q l, ht (ψ i) q hq]
      simp only [hd (ψ i) q hq]
    exact subtract_common_derivative χ (Y i) (c q) hχw hYw (v q)
      (rows q l) localized hloc (traceRead β q l)
      (traceRead Γ q l) (traceRead (H i) q l) h₁ h₂
  · intro q hout
    have hvanish (f : Model 4 → ℝ) (hf : tsupport f ⊆ K) :
        t f q = 0 ∧ ∀ k, d f q k = 0 :=
      outside_scalar f hf (q ∈ c.source) (c q) (v q) hout
    obtain ⟨htχ, hdχ⟩ := hvanish χ hs
    have hval : Γ.val q = 0 := by
      calc
        Γ.val q = t χ q • β.val q := hΓ q
        _ = 0 := by rw [htχ, zero_smul]
    refine ⟨hval, ?_, ?_⟩
    · exact zero_contraction (traceRead Γ q) (fun l => traceRead β q l)
        (rows q) (t χ q) (d χ q) (hfirst q) htχ hdχ
    · intro i
      obtain ⟨hti, hdi⟩ := hvanish (ψ i) (hψ i).2.2
      exact zero_contraction (traceRead (H i) q) (fun l => traceRead β q l)
        (rows q) (t (ψ i) q) (d (ψ i) q) (hsecond i q) hti hdi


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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ (z : Model 4) (R : ℝ), 0 < R →
      let K := Metric.closedBall z (R / 2);
      K ⊆ c.target →
      ∀ χ : Model 4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ K →
      ∀ (Y : Fin 4 → Model 4 → ℝ), (∀ i, ContDiffOn ℝ ∞ (Y i) c.target) →
      ∀ β : Core, ∃ (Γ : Core) (H : Fin 4 → Core),
        (∀ q : P, Γ.val q = (if q ∈ c.source then χ (c q) else 0) • β.val q) ∧
        (∀ i q, (H i).val q = Y i (c q) • Γ.val q) ∧
        (∀ q : P, q ∈ c.source → c q ∈ K → ∀ i l : Fin 4,
          traceRead (H i) q l = Y i (c q) * traceRead Γ q l -
            ∑ k : Fin 4, fderiv ℝ (Y i) (c q) (j q (e q k)) * Γ.val q ![e q k,e q l]) ∧
        (∀ q : P, (q ∉ c.source ∨ c q ∉ K) →
          Γ.val q = 0 ∧ traceRead Γ q = 0 ∧ ∀ i, traceRead (H i) q = 0) := four_actual_core_multipliers_have_one_physical_leibniz_difference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourActualCoreMultipliersHaveOnePhysicalLeibnizDifference

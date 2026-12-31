import KnotHolonomy.ProofExecution20261113.OriginalComplexChartExteriorReadsItsActualMetricRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalComplexChartExteriorReadsItsActualMetricRows

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedPositiveRowsGiveTheActualUncutChartGerm

/- The permutation acts on the actual six real values.  We keep the
   first three exactly as supplied, including their signs. -/
private theorem fixed_six_rows :
    let V := EuclideanSpace ℝ (Fin 3)
    let H := EuclideanSpace ℝ (Fin 6)
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let six : V → V → H := fun a b =>
      WithLp.toLp 2 ![a 0,a 1,a 2,b 0,b 1,b 2]
    ∀ x : H, J x = x →
      let A : V := WithLp.toLp 2 ![x 0,x 1,x 2]
      x = six A A ∧ ‖x‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧
      inner ℝ x (J x) = 2 * ‖A‖ ^ 2 := by
  intro V H perm J six x hx A
  have hp (i : Fin 6) : x (ASDGeometry.complementaryPair i) = x i := by
    change J x i = x i
    rw [hx]
  have h3 : x 3 = x 0 := hp 0
  have h4 : x 4 = x 1 := hp 1
  have h5 : x 5 = x 2 := hp 2
  /- Equality is in the Euclidean space itself, so it can later
     replace a representative in either argument of the pairing. -/
  have hs : x = six A A := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h3
    · exact h4
    · exact h5
  have hn : ‖x‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have ha : A 0 = x 0 := rfl
    have hb : A 1 = x 1 := rfl
    have hc : A 2 = x 2 := rfl
    rw [Fin.sum_univ_six, Fin.sum_univ_three, ha, hb, hc, h3, h4, h5]
    ring
  refine ⟨hs, hn, ?_⟩
  rw [hx, real_inner_self_eq_norm_sq, hn]

/- The chart acts by composition on a tuple.  Rewrite it before
   looking up the slot in the real two-form.  Slot four (index 4)
   must be read with the pair (3,1). -/
private theorem chart_pairs_of_six
    {T : Type} (B : (Fin 2 → T) → ℝ)
    (F : T → Model 4) (E : Fin 4 → T)
    (Z : Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (hv : ∀ v : Fin 2 → T, Z (F ∘ v) = (B v : ℂ))
    (A : EuclideanSpace ℝ (Fin 3))
    (hs : (WithLp.toLp 2 (fun i : Fin 6 =>
      B ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)]) :
      EuclideanSpace ℝ (Fin 6)) =
        WithLp.toLp 2 ![A 0,A 1,A 2,A 0,A 1,A 2]) :
    let f := fun j => F (E j)
    (∀ i : Fin 3, Z ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3, ![Z ![f 2,f 3],Z ![f 3,f 1],Z ![f 1,f 2]] i = (A i : ℂ)) := by
  intro f
  have pair (a b : Fin 4) :
      Z ![f a,f b] = (B ![E a,E b] : ℂ) := by
    have ht : F ∘ ![E a,E b] = ![f a,f b] := by
      funext i
      fin_cases i <;> rfl
    rw [← ht, hv]
  have hr (i : Fin 6) :
      Z ![f (ASDGeometry.pairFirst i),f (ASDGeometry.pairSecond i)] =
        ((![A 0,A 1,A 2,A 0,A 1,A 2] i : ℝ) : ℂ) := by
    rw [pair]
    exact congrArg Complex.ofReal
      (congrArg (fun x : EuclideanSpace ℝ (Fin 6) => x i) hs)
  constructor
  · intro i
    fin_cases i
    · exact hr 0
    · exact hr 1
    · exact hr 2
  · intro i
    fin_cases i
    · exact hr 3
    · exact hr 4
    · exact hr 5

/- The signed complex components and the unsigned omission sum
   give the same real budget. Keep the equality as well as the
   inequality consumed by the chart estimate. -/
private theorem cyclic_budget
    (d : Model 4 [⋀^Fin 3]→L[ℝ] ℂ)
    (v : Fin 4 → Model 4) (w : Fin 4 → ℝ)
    (hsum : (∑ j : Fin 4, ‖d (j.removeNth v)‖ ^ 2) =
      ∑ j : Fin 4, (w j) ^ 2)
    (δ : EuclideanSpace ℝ (Fin 4)) (D : ℝ)
    (hδ : ∀ j : Fin 4, δ j = w j)
    (hD : D = 2 * ‖δ‖ ^ 2) :
    (∑ j : Fin 4, (w j) ^ 2) = ‖δ‖ ^ 2 ∧
    2 * (∑ j : Fin 4, ‖d (j.removeNth v)‖ ^ 2) = D ∧
    2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D := by
  have he : (∑ j : Fin 4, (w j) ^ 2) = ‖δ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [hδ j, Real.norm_eq_abs, sq_abs]
  refine ⟨he, ?_, ?_⟩
  · rw [hsum, he, hD]
  · exact le_of_eq ((congrArg (fun r : ℝ => 2 * r) he).trans hD.symm)

/- An equality near the physical point suffices. In particular, the
   inverse chart is used only near the centre of its open target. -/
private theorem same_native_germ
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    ∀ (q : P) (Γ γ : F), (∀ᶠ p in 𝓝 q, Γ p = γ p) →
      let t := extChartAt (𝓡 4) q
      let z := chartAt (Model 4) q q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let coord := fun (β : F) (y : Model 4) =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (β (t.symm y))).compContinuousLinearMap
          (L y)
      coord Γ =ᶠ[𝓝 z] coord γ ∧
      coord Γ z = coord γ z ∧
      fderiv ℝ (coord Γ) z = fderiv ℝ (coord γ) z ∧
      extDeriv (coord Γ) z = extDeriv (coord γ) z := by
  intro P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro F q Γ γ h t z L coord
  have hsrc : q ∈ t.source := mem_extChartAt_source q
  have ht : t.target ∈ 𝓝 z :=
    (isOpen_extChartAt_target q).mem_nhds (t.map_source hsrc)
  have hi : ContinuousAt t.symm z :=
    (continuousOn_extChartAt_symm q).continuousAt ht
  have hg : ∀ᶠ y in 𝓝 z, Γ (t.symm y) = γ (t.symm y) := by
    have hl : t.symm z = q := t.left_inv hsrc
    have htend : Tendsto t.symm (𝓝 z) (𝓝 q) := by
      have hh : Tendsto t.symm (𝓝 z) (𝓝 (t.symm z)) := hi
      rwa [hl] at hh
    exact htend.eventually h
  have heq : coord Γ =ᶠ[𝓝 z] coord γ := by
    filter_upwards [hg] with y hy
    dsimp only [coord]
    rw [hy]
  have hd : fderiv ℝ (coord Γ) z = fderiv ℝ (coord γ) z := heq.fderiv_eq
  refine ⟨heq, heq.eq_of_nhds, hd, ?_⟩
  unfold extDeriv
  rw [hd]

/- A smaller open set works for both representatives, and for their
   exterior derivatives at every point of that set. -/
private theorem common_open_target
    (a Z : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (U : Set (Model 4)) (z : Model 4)
    (ho : IsOpen U) (hz : z ∈ U)
    (hs : ContDiffOn ℝ ∞ Z U) (hg : a =ᶠ[𝓝 z] Z) :
    ∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧
      ContDiffOn ℝ ∞ a O ∧ EqOn a Z O ∧ EqOn (extDeriv a) (extDeriv Z) O := by
  have hnear : {y | a y = Z y} ∈ 𝓝 z := hg
  obtain ⟨O, hsub, hO, hzo⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hz) hnear)
  have hU : O ⊆ U := fun _ h => (hsub h).1
  have heq : EqOn a Z O := fun _ h => (hsub h).2
  have hsm : ContDiffOn ℝ ∞ a O := (hs.mono hU).congr (fun _ h => heq h)
  refine ⟨O, hO, hzo, hU, hsm, heq, ?_⟩
  intro y hy
  have hp : a =ᶠ[𝓝 y] Z := by
    filter_upwards [hO.mem_nhds hy] with p h
    exact heq h
  exact hp.extDeriv_eq

/-- The value frame can be any tuple with fixed complementary rows.
The exterior derivative is evaluated in the original metric frame.
Both readings descend to every representative of the physical germ. -/
theorem fixed_positive_rows_give_the_actual_uncut_chart_germ :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let V := EuclideanSpace ℝ (Fin 3);
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
    (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let six : V → V → V₂ := fun a b =>
    WithLp.toLp 2 ![a 0,a 1,a 2,b 0,b 1,b 2];
  ∀ γ : F, CovariantSobolev.SmoothTensor ℝ (tensor γ) →
  ∀ (q : P) (E : Fin 4 → TangentSpace (𝓡 4) q),
    let x : V₂ := WithLp.toLp 2 (fun i : Fin 6 =>
      γ q ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)]);
    J x = x →
    let A : V := WithLp.toLp 2 ![x 0,x 1,x 2];
    let c := chartAt (Model 4) q;
    let t := extChartAt (𝓡 4) q;
    let z := c q;
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y;
    let coord := fun (β : F) (y : Model 4) =>
      (Complex.ofRealCLM.compContinuousAlternatingMap (β (t.symm y))).compContinuousLinearMap
        (L y);
    let Z := coord γ;
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4);
    let E₀ := e q;
    let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4);
    let w := W (readOne γ q);
    IsOpen t.target ∧ z ∈ t.target ∧
    ContDiffOn ℝ ∞ Z t.target ∧ ContDiffAt ℝ ∞ Z z ∧
    (∀ i j, g.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3, ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (w j : ℂ)) ∧
    x = six A A ∧ ‖x‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧ inner ℝ x (J x) = 2 * ‖A‖ ^ 2 ∧
    (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) =
      (∑ j : Fin 4, (w j) ^ 2) ∧
    ∀ Γ : F, (∀ᶠ p in 𝓝 q, Γ p = γ p) →
      let a₀ := coord Γ;
      a₀ =ᶠ[𝓝 z] Z ∧
      a₀ z = Z z ∧ fderiv ℝ a₀ z = fderiv ℝ Z z ∧ extDeriv a₀ z = extDeriv Z z ∧
      (∀ i : Fin 3, a₀ z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv a₀ z ![e₀ 1,e₀ 2,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv a₀ z ![e₀ 0,e₀ 1,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (w j : ℂ)) ∧
      (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) =
        (∑ j : Fin 4, (w j) ^ 2) ∧
      (∀ i : Fin 6, Γ q ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)] =
        x i) ∧
      (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
        ContDiffOn ℝ ∞ a₀ O ∧ EqOn a₀ Z O ∧ EqOn (extDeriv a₀) (extDeriv Z) O) ∧
      ∀ (δ : EuclideanSpace ℝ (Fin 4)) (D : ℝ),
        (∀ j : Fin 4, δ j = w j) → D = 2 * ‖δ‖ ^ 2 →
        (∑ j : Fin 4, (w j) ^ 2) = ‖δ‖ ^ 2 ∧
        2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) = D ∧
        2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D := by
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro V₃ F e Dref tensor readOne W V V₂ perm J six γ hγ q E x hx A c t z L coord Z f E₀ e₀ w
  obtain ⟨hsix, hnorm, hpair⟩ := fixed_six_rows x hx
  obtain ⟨ho, hz, hZ, hzZ, hmetric, hvalue, _, hrows, hsum⟩ :=
    complex_chart_exterior_reads_its_actual_metric_rows G g γ hγ q
  let d : TangentSpace (𝓡 4) q → Model 4 :=
    fun v => mfderiv (𝓡 4) (𝓡 4) c q v
  have hv (v : Fin 2 → TangentSpace (𝓡 4) q) :
      Z z (d ∘ v) = (γ q v : ℂ) := hvalue v
  obtain ⟨hfirst, hlast⟩ :=
    chart_pairs_of_six (fun v => γ q v) d E (Z z) hv A hsix
  refine ⟨ho, hz, hZ, hzZ, hmetric, hfirst, hlast, hrows,
    hsix, hnorm, hpair, hsum, ?_⟩
  intro Γ hΓ a₀
  obtain ⟨hg, hcenter, hdiff, hext⟩ := same_native_germ G q Γ γ hΓ
  have h₀ : a₀ z = Z z := hcenter
  have h₁ : extDeriv a₀ z = extDeriv Z z := hext
  have htotal : (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) =
      ∑ j : Fin 4, (w j) ^ 2 := by
    rw [h₁]
    exact hsum
  refine ⟨hg, h₀, hdiff, h₁, ?_, ?_, ?_, htotal, ?_,
    common_open_target a₀ Z t.target z ho hz hZ hg, ?_⟩
  · rw [h₀]
    exact hfirst
  · rw [h₀]
    exact hlast
  · rw [h₁]
    exact hrows
  · intro i
    have hc : Γ q = γ q := hΓ.self_of_nhds
    exact congrArg (fun b : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ =>
      b ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)]) hc
  · intro δ D hδ hD
    exact cyclic_budget (extDeriv a₀ z) e₀ w htotal δ D hδ hD

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let V := EuclideanSpace ℝ (Fin 3);
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
    (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let six : V → V → V₂ := fun a b =>
    WithLp.toLp 2 ![a 0,a 1,a 2,b 0,b 1,b 2];
  ∀ γ : F, CovariantSobolev.SmoothTensor ℝ (tensor γ) →
  ∀ (q : P) (E : Fin 4 → TangentSpace (𝓡 4) q),
    let x : V₂ := WithLp.toLp 2 (fun i : Fin 6 =>
      γ q ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)]);
    J x = x →
    let A : V := WithLp.toLp 2 ![x 0,x 1,x 2];
    let c := chartAt (Model 4) q;
    let t := extChartAt (𝓡 4) q;
    let z := c q;
    let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y;
    let coord := fun (β : F) (y : Model 4) =>
      (Complex.ofRealCLM.compContinuousAlternatingMap (β (t.symm y))).compContinuousLinearMap
        (L y);
    let Z := coord γ;
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4);
    let E₀ := e q;
    let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4);
    let w := W (readOne γ q);
    IsOpen t.target ∧ z ∈ t.target ∧
    ContDiffOn ℝ ∞ Z t.target ∧ ContDiffAt ℝ ∞ Z z ∧
    (∀ i j, g.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
    (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
    (∀ i : Fin 3, ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
    (∀ j : Fin 4,
      ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
        extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j =
          (w j : ℂ)) ∧
    x = six A A ∧ ‖x‖ ^ 2 = 2 * ‖A‖ ^ 2 ∧ inner ℝ x (J x) = 2 * ‖A‖ ^ 2 ∧
    (∑ j : Fin 4, ‖extDeriv Z z (j.removeNth e₀)‖ ^ 2) =
      (∑ j : Fin 4, (w j) ^ 2) ∧
    ∀ Γ : F, (∀ᶠ p in 𝓝 q, Γ p = γ p) →
      let a₀ := coord Γ;
      a₀ =ᶠ[𝓝 z] Z ∧
      a₀ z = Z z ∧ fderiv ℝ a₀ z = fderiv ℝ Z z ∧ extDeriv a₀ z = extDeriv Z z ∧
      (∀ i : Fin 3, a₀ z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![a₀ z ![f 2,f 3],a₀ z ![f 3,f 1],a₀ z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv a₀ z ![e₀ 1,e₀ 2,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv a₀ z ![e₀ 0,e₀ 1,e₀ 3],extDeriv a₀ z ![e₀ 0,e₀ 2,e₀ 1]] j =
            (w j : ℂ)) ∧
      (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) =
        (∑ j : Fin 4, (w j) ^ 2) ∧
      (∀ i : Fin 6, Γ q ![E (ASDGeometry.pairFirst i), E (ASDGeometry.pairSecond i)] =
        x i) ∧
      (∃ O : Set (Model 4), IsOpen O ∧ z ∈ O ∧ O ⊆ t.target ∧
        ContDiffOn ℝ ∞ a₀ O ∧ EqOn a₀ Z O ∧ EqOn (extDeriv a₀) (extDeriv Z) O) ∧
      ∀ (δ : EuclideanSpace ℝ (Fin 4)) (D : ℝ),
        (∀ j : Fin 4, δ j = w j) → D = 2 * ‖δ‖ ^ 2 →
        (∑ j : Fin 4, (w j) ^ 2) = ‖δ‖ ^ 2 ∧
        2 * (∑ j : Fin 4, ‖extDeriv a₀ z (j.removeNth e₀)‖ ^ 2) = D ∧
        2 * (∑ j : Fin 4, (w j) ^ 2) ≤ D := fixed_positive_rows_give_the_actual_uncut_chart_germ

end KnotHolonomy.ProofExecution20261113.OriginalFixedPositiveRowsGiveTheActualUncutChartGerm

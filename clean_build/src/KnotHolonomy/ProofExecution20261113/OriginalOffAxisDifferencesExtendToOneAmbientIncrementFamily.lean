import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall

noncomputable section
open Set Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisDifferencesExtendToOneAmbientIncrementFamily

universe u v

private theorem traceOnConnectedPart
    {X : Type u} [TopologicalSpace X] {S : Set X} (hS : IsConnected S)
    (f : X → ℝ) (hf : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ a : ℝ, ∀ x ∈ S, f x = a := by
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.2
  have hc : IsLocallyConstant (fun x : S => f x.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro x
    exact (continuous_subtype_val.tendsto x).eventually (hf x.val x.property)
  obtain ⟨z, hz⟩ := hS.1
  exact ⟨f z, fun x hx => hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨z, hz⟩⟩

private theorem traceIsUnique
    {X : Type u} [TopologicalSpace X] {P : Set X}
    (hd : ∀ x : X, ∀ U ∈ 𝓝 x, (U ∩ P).Nonempty)
    {f : X → ℝ} {x : X} {a b : ℝ}
    (ha : ∀ᶠ y in 𝓝 x, y ∈ P → f y = a)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ P → f y = b) : a = b := by
  obtain ⟨z, ⟨hza, hzb⟩, hz⟩ := hd x
    {y | (y ∈ P → f y = a) ∧ (y ∈ P → f y = b)} (ha.and hb)
  exact (hza hz).symm.trans (hzb hz)

theorem off_axis_differences_extend_to_one_ambient_increment_family :
∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set X) (p : ι → X → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ P → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ q : ι → X → ℝ, (∀ i, EqOn (q i) (p i) P) ∧
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, q i y - q j y = q i x - q j x) := by
  intro X _inst ι P _hP haxis O p ho hcover hloc
  have shrink : ∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsConnected (W ∩ P) := by
    intro x hx U hu hxu
    obtain ⟨W, c, r, φ, hw, hxw, hwu, hc, hr, hφ⟩ := haxis x hx U hu hxu
    have hball :=
      OriginalASDRegularSourcePRO002HigherFullAxisConnectedBall.same_actual_normal_axis_leaves_every_centered_ball_path_connected
        c hc r hr
    refine ⟨W, hw, hxw, hwu, ?_⟩
    rw [← hφ.2]
    exact hball.isConnected.image φ hφ.1
  have hd : ∀ x : X, ∀ U ∈ 𝓝 x, (U ∩ P).Nonempty := by
    intro x U hu
    by_cases hx : x ∈ P
    · exact ⟨x, mem_of_mem_nhds hu, hx⟩
    obtain ⟨V, hvu, hv, hxv⟩ := mem_nhds_iff.mp hu
    obtain ⟨W, _, _, hwv, hc⟩ := shrink x hx V hv hxv
    obtain ⟨z, hz, hp⟩ := hc.1
    exact ⟨z, hvu (hwv hz), hp⟩
  have atPoint : ∀ x : X, ∃ a : ι → ℝ,
      (x ∈ P → ∀ i, a i = p i x) ∧
      (∀ i j, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, y ∈ P → p i y - p j y = a i - a j) := by
    intro x
    by_cases hx : x ∈ P
    · refine ⟨fun i => p i x, fun _ _ => rfl, ?_⟩
      intro i j hi hj
      exact (hloc i j x hx hi hj).mono fun _ h _ => h
    obtain ⟨k, hk⟩ := hcover x
    have base : ∀ i, ∃ b : ℝ, x ∈ O i →
        ∀ᶠ y in 𝓝 x, y ∈ P → p i y - p k y = b := by
      intro i
      by_cases hi : x ∈ O i
      · obtain ⟨W, hw, hxw, hsub, hc⟩ :=
          shrink x hx (O i ∩ O k) ((ho i).inter (ho k)) ⟨hi, hk⟩
        obtain ⟨b, hb⟩ := traceOnConnectedPart hc (fun y => p i y - p k y)
          (fun y hy => hloc i k y hy.2 (hsub hy.1).1 (hsub hy.1).2)
        refine ⟨b, fun _ => ?_⟩
        filter_upwards [hw.mem_nhds hxw] with y hy
        exact fun hp => hb y ⟨hy, hp⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose a ha using base
    refine ⟨a, fun h => (hx h).elim, ?_⟩
    intro i j hi hj
    filter_upwards [ha i hi, ha j hj] with y hiy hjy
    intro hp
    rw [← hiy hp, ← hjy hp, sub_sub_sub_cancel_right]
  choose a ha using atPoint
  refine ⟨fun i x => a x i, fun i x hx => (ha x).1 hx i, ?_⟩
  intro i j x hi hj
  have ht : {y | y ∈ P → p i y - p j y = a x i - a x j} ∈ 𝓝 x := (ha x).2 i j hi hj
  obtain ⟨U, hU, hu, hxu⟩ := mem_nhds_iff.mp ht
  filter_upwards [hu.mem_nhds hxu, (ho i).mem_nhds hi, (ho j).mem_nhds hj] with y hy yi yj
  refine traceIsUnique hd (f := fun z => p i z - p j z) ((ha y).2 i j yi yj) ?_
  filter_upwards [hu.mem_nhds hy] with z hz
  exact hU hz

private theorem checkedExpected :
  ∀ {X : Type u} [TopologicalSpace X] {ι : Type v} (P : Set X), IsOpen P →
  (∀ x ∉ P, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ (W : Set X) (c : Model 4) (r : ℝ) (φ : Model 4 → X),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ASDGeometry.normalProjection c = 0 ∧ 0 < r ∧
      (let B := Metric.ball c r ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0};
       ContinuousOn φ B ∧ φ '' B = W ∩ P)) →
  ∀ (O : ι → Set X) (p : ι → X → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i j x, x ∈ P → x ∈ O i → x ∈ O j →
      ∀ᶠ y in 𝓝 x, p i y - p j y = p i x - p j x) →
    ∃ q : ι → X → ℝ, (∀ i, EqOn (q i) (p i) P) ∧
      (∀ i j x, x ∈ O i → x ∈ O j →
        ∀ᶠ y in 𝓝 x, q i y - q j y = q i x - q j x) := off_axis_differences_extend_to_one_ambient_increment_family.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisDifferencesExtendToOneAmbientIncrementFamily

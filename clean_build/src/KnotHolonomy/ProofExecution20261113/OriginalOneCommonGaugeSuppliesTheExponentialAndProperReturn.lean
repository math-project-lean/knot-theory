import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

noncomputable section
open Set Function Filter TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open scoped _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

open scoped ContDiff
namespace KnotHolonomy.ProofExecution20261113.OriginalOneCommonGaugeSuppliesTheExponentialAndProperReturn

universe u v w

/-- One converging base pair selects the gauge. Its universal second-pair
clause applies with the same subsequence and the same gauge for every x. -/
private theorem a_dense_family_of_simultaneous_arrows_has_a_common_gauge_at_every_parameter :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ (X : Type v) [Zero X] (Z : Type w) [TopologicalSpace Z] [FirstCountableTopology Z]
      (incl : X → S.Configuration) (act : Z → X → X),
    (∀ x, Continuous (fun z => incl (act z x))) →
    (∃ D : Set Z, Dense D ∧ ∀ z ∈ D, ∃ u : S.Gauge, ∀ x,
      weakArrow S u (incl x) (incl (act z x))) →
    ∀ z, ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (act z x)) := by
  classical
  intro K disk ν omega S hG hM X _ Z _ _ incl act hc hd z
  obtain ⟨D,hD,h⟩ := hd
  obtain ⟨p,hp,hz⟩ := mem_closure_iff_seq_limit.mp (hD z)
  choose u hu using fun n => h (p n) (hp n)
  have ht (x : X) : Tendsto (fun n => incl (act (p n) x)) atTop (𝓝 (incl (act z x))) :=
    ((hc x).tendsto z).comp hz
  have extract := (the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair
    S hG hM).2.2.2
  obtain ⟨φ,hφ,w,_,_,hw⟩ := extract u
    (fun _ => incl 0) (fun n => incl (act (p n) 0)) (incl 0) (incl (act z 0))
    (fun n => hu n 0) tendsto_const_nhds (ht 0)
  refine ⟨w, fun x => hw (fun _ => incl x) (fun n => incl (act (p (φ n)) x))
    (incl x) (incl (act z x)) (fun n => hu (φ n) x) tendsto_const_nhds ?_⟩
  exact (ht x).comp hφ.tendsto_atTop

private theorem invertible_action
    {X : Type v} [TopologicalSpace X] (Ad : (X → X) → Prop)
    (hinv : ∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id)
    (F : X → X) (hF : Ad F) (homeo : ∃ e : X ≃ₜ X, ∀ x, e x = F x) :
    ∃ e : X ≃ₜ X, Ad e ∧ Ad e.symm ∧ ∀ x, e x = F x := by
  obtain ⟨e,he⟩ := homeo
  have ee : (e : X → X) = F := funext he
  obtain ⟨H,hH,hHF,_⟩ := hinv F hF
  have hs : H = (e.symm : X → X) := by
    funext z
    have h := congrFun hHF (e.symm z)
    change H (F (e.symm z)) = e.symm z at h
    rw [← ee,e.apply_symm_apply] at h
    exact h
  exact ⟨e,ee.symm ▸ hF,hs ▸ hH,he⟩

/-- In the high chart no continuity of the gauge inverse is needed.
The closed graph extraction is used first in the forward and then in
the reverse direction, and the two limiting gauges need not be compared. -/
private theorem the_same_affine_actions_have_closed_orbits_and_the_moving_point_subsequence :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S → S.OriginalDomainGaugeAdmissionOutput →
    IsClosed {p : S.Configuration × S.Configuration | S.Equivalent p.1 p.2} →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration), Continuous incl →
    ∀ U : S.Gauge → (X ≃L[ℝ] X),
    (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
      v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 →
      ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) →
    let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) →
    (∀ F, Ad F → ∃ u : S.Gauge,
      (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
      (∀ x z, F (x+z) = F x + U u z) ∧
      (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
      ContDiff ℝ ∞ F) →
    (∀ x : X, let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
      IsClosed O ∧ (∀ y, y ∈ O ↔ S.Equivalent (incl x) (incl y))) ∧
    ∀ (x y : X) (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 y) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 y) := by
  classical
  intro K disk ν omega S hGeom hM hDom hclosed X _ _ incl hi U hbound Ad hinv horb hF
  constructor
  · intro x O
    have hO (y : X) : y ∈ O ↔ S.Equivalent (incl x) (incl y) := by
      rw [horb]
      constructor
      · rintro ⟨F,hF',_,he⟩
        exact ⟨F,hF',he⟩
      · rintro ⟨F,hF',he⟩
        obtain ⟨e,ha,hb,he'⟩ := invertible_action Ad hinv F hF' (hF F hF').choose_spec.2.2.1
        exact ⟨e,ha,hb,(he' x).trans he⟩
    refine ⟨?_,hO⟩
    have hpre : O = (fun y => (incl x,incl y)) ⁻¹'
        {p : S.Configuration × S.Configuration | S.Equivalent p.1 p.2} :=
      Set.ext hO
    rw [hpre]
    exact hclosed.preimage (continuous_const.prodMk hi)
  intro x y F s t hAd hs ht he
  obtain ⟨C,_,hC⟩ := hbound
  have hf (n : ℕ) := hF (F n) (hAd n).1
  let u (n : ℕ) := (hf n).choose
  have hu (n : ℕ) (z : X) : weakArrow S (u n) (incl z) (incl (F n z)) :=
    (hf n).choose_spec.1 z
  have hlin (n : ℕ) (z w : X) : F n (z+w) = F n z + U (u n) w :=
    (hf n).choose_spec.2.1 z w
  have hp (n : ℕ) : weakArrow S (u n) (incl (s n)) (incl (t n)) := by
    rw [← he]
    exact hu n (s n)
  obtain ⟨_,_,reverse,_,_⟩ :=
    OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously.the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hGeom (fun a => (hM.1 a).2.2.2) hDom
  choose v hv hback using fun n => reverse (u n)
  have hv' (n : ℕ) : weakArrow S (v n) (incl (t n)) (incl (s n)) := hback n _ _ (hp n)
  have extract := (the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair
    S hGeom hM).2.2.2
  have hs' := (hi.tendsto _).comp hs
  have ht' := (hi.tendsto _).comp ht
  obtain ⟨φ,hφ,w,hw,_,_⟩ :=
    extract u (incl ∘ s) (incl ∘ t) (incl x) (incl y) hp hs' ht'
  obtain ⟨ψ,hψ,w',hw',_,_⟩ :=
    extract (v ∘ φ) ((incl ∘ t) ∘ φ) ((incl ∘ s) ∘ φ) (incl y) (incl x)
      (fun n => hv' (φ n)) (ht'.comp hφ.tendsto_atTop) (hs'.comp hφ.tendsto_atTop)
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hψ
  let projJet : S.Gauge → ASDWeightedGauge.PositiveJetSpace S.measure S.order := fun z => z.val.2
  have hprojJet : Continuous projJet := continuous_snd.comp continuous_subtype_val
  have h₁ : Tendsto (fun n => (1:ℝ) + ‖projJet (u (τ n))‖) atTop (𝓝 (1 + ‖projJet w‖)) :=
    tendsto_const_nhds.add (((hprojJet.tendsto _).comp hw).comp hψ.tendsto_atTop).norm
  have h₂ : Tendsto (fun n => (1:ℝ) + ‖projJet (v (τ n))‖) atTop (𝓝 (1 + ‖projJet w'‖)) :=
    tendsto_const_nhds.add ((hprojJet.tendsto _).comp hw').norm
  have hd : Tendsto (fun n => x - s (τ n)) atTop (𝓝 0) := by
    have hx : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    simpa only [Function.comp_apply, sub_self] using hx.sub (hs.comp hτ.tendsto_atTop)
  have hu0 : Tendsto (fun n => U (u (τ n)) (x - s (τ n))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => C * (1 + ‖projJet (u (τ n))‖) *
        (1 + ‖projJet (v (τ n))‖) * ‖x - s (τ n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using ((h₁.const_mul C).mul h₂).mul hd.norm
    exact squeeze_zero_norm (fun n => hC (u (τ n)) (v (τ n)) (hv (τ n)) (x - s (τ n))) hlim
  refine ⟨τ,hτ,?_⟩
  have e : (fun n => F (τ n) x) = fun n => t (τ n) + U (u (τ n)) (x - s (τ n)) := by
    funext n
    have h := hlin (τ n) (s (τ n)) (x - s (τ n))
    rw [add_comm (s (τ n)) (x - s (τ n)),sub_add_cancel,he] at h
    exact h
  rw [e]
  simpa only [Function.comp_apply, add_zero] using (ht.comp hτ.tendsto_atTop).add hu0

theorem one_common_gauge_supplies_the_exponential_and_proper_return :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration), Continuous incl →
    ∀ (Z : Type w) [TopologicalSpace Z] [FirstCountableTopology Z] (act : Z → X → X),
    (∀ x, Continuous (fun z => incl (act z x))) →
    (∃ D : Set Z, Dense D ∧ ∀ z ∈ D, ∃ u : S.Gauge, ∀ x,
      weakArrow S u (incl x) (incl (act z x))) →
    let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
    (∀ z, Ad (act z)) ∧
    (S.OriginalDomainGaugeAdmissionOutput →
    IsClosed {p : S.Configuration × S.Configuration | S.Equivalent p.1 p.2} →
    ∀ U : S.Gauge → (X ≃L[ℝ] X),
    (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
      v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 →
      ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) →
    (∀ F, Ad F → ∃ u : S.Gauge,
      (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
      (∀ x z, F (x+z) = F x + U u z) ∧
      (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
      ContDiff ℝ ∞ F) →
    (∀ z, ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ ∀ b, F b = act z b) ∧
    (∀ x : X, let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
      IsClosed O ∧ (∀ y, y ∈ O ↔ S.Equivalent (incl x) (incl y))) ∧
    ∀ (x y : X) (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 y) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 y)) := by
  intro K disk ν omega S hGeom hM X _ _ incl hi Z _ _ act hc hd Ad
  have hall : ∀ z, Ad (act z) :=
    a_dense_family_of_simultaneous_arrows_has_a_common_gauge_at_every_parameter
      S hGeom hM X Z incl act hc hd
  refine ⟨hall, ?_⟩
  intro hDom hclosed U hbound hinv horb hF
  refine ⟨?_, the_same_affine_actions_have_closed_orbits_and_the_moving_point_subsequence
    S hGeom hM hDom hclosed X incl hi U hbound hinv horb hF⟩
  intro z
  exact invertible_action Ad hinv (act z) (hall z) (hF _ (hall z)).choose_spec.2.2.1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (incl : X → S.Configuration), Continuous incl →
    ∀ (Z : Type w) [TopologicalSpace Z] [FirstCountableTopology Z] (act : Z → X → X),
    (∀ x, Continuous (fun z => incl (act z x))) →
    (∃ D : Set Z, Dense D ∧ ∀ z ∈ D, ∃ u : S.Gauge, ∀ x,
      weakArrow S u (incl x) (incl (act z x))) →
    let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
    (∀ z, Ad (act z)) ∧
    (S.OriginalDomainGaugeAdmissionOutput →
    IsClosed {p : S.Configuration × S.Configuration | S.Equivalent p.1 p.2} →
    ∀ U : S.Gauge → (X ≃L[ℝ] X),
    (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
      v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 →
      ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) →
    (∀ F, Ad F → ∃ u : S.Gauge,
      (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
      (∀ x z, F (x+z) = F x + U u z) ∧
      (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
      ContDiff ℝ ∞ F) →
    (∀ z, ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ ∀ b, F b = act z b) ∧
    (∀ x : X, let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
      IsClosed O ∧ (∀ y, y ∈ O ↔ S.Equivalent (incl x) (incl y))) ∧
    ∀ (x y : X) (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 y) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 y)) := one_common_gauge_supplies_the_exponential_and_proper_return.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalOneCommonGaugeSuppliesTheExponentialAndProperReturn

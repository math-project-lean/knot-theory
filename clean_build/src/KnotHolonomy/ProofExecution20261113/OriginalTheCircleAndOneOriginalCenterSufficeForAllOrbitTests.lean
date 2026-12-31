import KnotHolonomy.ProofExecution20261113.OriginalSimultaneousWeakArrowsAndTheAffineFlowGiveTheFullOrbitTangent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCircleAndOneOriginalCenterSufficeForAllOrbitTests

universe u

theorem the_circle_and_one_original_center_suffice_for_all_orbit_tests :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → Measured S →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
    ∀ (W X : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    ∀ incl : X → S.Configuration,
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    ∀ (x : X) (central : S.Gauge → Prop), Continuous incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
    (∀ u : S.Gauge, central u → ∀ z : X, inter u (incl 0) (incl z) → z = 0) →
    ∀ (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (T : X →L[ℝ] Y) (E₀ : W ≃L[ℝ] Λ.ker),
    (∀ w, q (T (d w)) = -(E₀ w).val) →
    ∀ R₁ : X →L[ℝ] X, Function.Injective R₁ → J = R₁.comp P →
    (∀ r : ℝ, ∃ δ : S.Gauge, (∀ z, inter δ (incl z) (incl (R r z))) ∧
      (r = Real.pi / 2 → ¬central δ)) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := by
  intro K disk ν omega S hGeom hMeas hDom inter
    W X _ _ _ _ _ d B P J H hH R a G j incl Both x central hi hcent hbase
    V Y _ _ _ _ q Λ T E₀ hread R₁ hR₁ hJdef hcircle D hdense ha
  have hd : Function.Injective d := by
    intro w w' hw
    apply E₀.injective
    apply Subtype.ext
    have hneg : -(E₀ w).val = -(E₀ w').val := by
      rw [← hread w, ← hread w', hw]
    exact neg_injective hneg
  have hJ : J x ≠ 0 := by
    intro hz
    have hPx : P x = 0 := by
      apply hR₁
      rw [map_zero]
      rw [hJdef, ContinuousLinearMap.comp_apply] at hz
      exact hz
    obtain ⟨δ, hδ, hnoncentral⟩ := hcircle (Real.pi / 2)
    have hfixed : R (Real.pi / 2) x = x := by
      simp only [R, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        hPx, hz, smul_zero, add_zero]
    have hx := hδ x
    rw [hfixed] at hx
    exact hnoncentral rfl (hcent δ hx)
  have hR (r : ℝ) : Both (R r) := by
    obtain ⟨δ, hδ, _⟩ := hcircle r
    intro y z
    exact ⟨δ, hδ y, hδ z⟩
  exact OriginalSimultaneousWeakArrowsAndTheAffineFlowGiveTheFullOrbitTangent.simultaneous_weak_arrows_and_the_affine_flow_give_the_full_orbit_tangent
    S hGeom hMeas hDom W X d B P J H hH incl x hd hJ hi
    (fun u hu => hbase u (hcent u hu)) D hdense ha hR

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → Measured S →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
    ∀ (W X : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    ∀ incl : X → S.Configuration,
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    ∀ (x : X) (central : S.Gauge → Prop), Continuous incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
    (∀ u : S.Gauge, central u → ∀ z : X, inter u (incl 0) (incl z) → z = 0) →
    ∀ (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (T : X →L[ℝ] Y) (E₀ : W ≃L[ℝ] Λ.ker),
    (∀ w, q (T (d w)) = -(E₀ w).val) →
    ∀ R₁ : X →L[ℝ] X, Function.Injective R₁ → J = R₁.comp P →
    (∀ r : ℝ, ∃ δ : S.Gauge, (∀ z, inter δ (incl z) (incl (R r z))) ∧
      (r = Real.pi / 2 → ¬central δ)) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := the_circle_and_one_original_center_suffice_for_all_orbit_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCircleAndOneOriginalCenterSufficeForAllOrbitTests

import KnotHolonomy.ProofExecution20261113.OriginalTheCircleAndOneOriginalCenterSufficeForAllOrbitTests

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

open KnotHolonomy.Dots.Development.ImmersedCobordism

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities

universe u

private theorem fourth_power_injective {X : Type} (R : X → X)
    (h : ∀ x, R (R (R (R x))) = x) : Function.Injective R := by
  intro x y hxy
  calc
    x = R (R (R (R x))) := (h x).symm
    _ = R (R (R (R y))) := congrArg (fun t => R (R (R t))) hxy
    _ = y := h y

private theorem split_angle (r : ℝ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧
      (w * w).re = Real.cos (2 * r) ∧ (w * w).im = Real.sin (2 * r) ∧
      (r = Real.pi / 2 → ¬(w = 1 ∨ w = -1)) := by
  let w : ℂ := ⟨Real.cos r, Real.sin r⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (Real.cos r * Real.cos r + Real.sin r * Real.sin r) = 1
    rw [← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · rw [Complex.mul_re, Real.cos_two_mul']
    change Real.cos r * Real.cos r - Real.sin r * Real.sin r = _
    rw [sq, sq]
  · rw [Complex.mul_im, Real.sin_two_mul]
    change Real.cos r * Real.sin r + Real.sin r * Real.cos r = _
    ring
  · intro hr hsign
    have hi : w.im = 1 := by
      change Real.sin r = 1
      rw [hr, Real.sin_pi_div_two]
    have hz : w.im = 0 := by
      rcases hsign with h | h
      · rw [h, Complex.one_im]
      · rw [h, Complex.neg_im, Complex.one_im, neg_zero]
    exact one_ne_zero (hi.symm.trans hz)

private theorem actual_rotations.{v, w}
    {X : Type} {A : Type v} {U : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (incl : X → A) (inter : U → A → A → Prop) (central : U → Prop)
    (δ : ℂ → U) (ρ : ℂ → X →L[ℝ] X) (P J : X →L[ℝ] X)
    (hc : ∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1))
    (hi : ∀ w : ℂ, ‖w‖ = 1 → ∀ z, inter (δ w) (incl z) (incl (ρ w z)))
    (hρ : ∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P z + (w*w).re • P z + (w*w).im • J z) :
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J
    ∀ r : ℝ, ∃ u : U, (∀ z, inter u (incl z) (incl (R r z))) ∧
      (r = Real.pi / 2 → ¬central u) := by
  intro R r
  obtain ⟨w, hw, hre, him, hsign⟩ := split_angle r
  refine ⟨δ w, ?_, fun hr h => hsign hr ((hc w hw).mp h)⟩
  intro z
  have heq : ρ w z = R r z := by
    rw [hρ w hw z, hre, him]
    change _ = z + (Real.cos (2 * r) - 1) • P z + Real.sin (2 * r) • J z
    rw [sub_smul, one_smul]
    abel
  rw [← heq]
  exact hi w hw z

private theorem forward_ext
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {E : FramedSU2Bundle.{u} disk G} {a b : ASDWeightedGauge.ContinuousGauge E}
    (h : a.map = b.map) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem the_same_split_circle_and_the_vanishing_first_row_supply_all_actual_orbit_velocities :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → Measured S →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
  let P := ASDGeometry.Complement S.completion;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  ∀ (W X : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B₀ : W →L[ℝ] X →L[ℝ] X),
    ∀ (incl : X → S.Configuration) (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X)
      (j₀ : ∀ q : P, ASDAdjoint.Fiber S.bundle q),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
    ∀ (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B₀ ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J₁;
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    ∀ x : X, Continuous incl → Function.Injective incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
    ∀ (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (T : X →L[ℝ] Y) (E₀ : W ≃L[ℝ] Λ.ker),
    (∀ w, q (T (d w)) = -(E₀ w).val) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := by
  intro K disk ν omega S hGeom hMeas hDom inter central P
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  intro W X _ _ _ _ _ d B₀ incl δ ρ j₀ hδ w₀ R₁ P₁ J₁ hfour hρ
    H hH R a G j Both x hi hinj hstab V Y _ _ _ _ q Λ T E₀ hd D hdense ha
  have hplus : (δ 1).val.1 = ASDWeightedGauge.ContinuousGauge.identity S.bundle := by
    apply forward_ext
    funext t
    apply ContinuousLinearEquiv.ext
    funext s
    change (δ 1).val.1.map t s = s
    rw [(hδ 1 (norm_one)).1 t s, Complex.one_re, Complex.one_im,
      one_smul, zero_smul, add_zero]
  have hminus : (δ (-1)).val.1 = ASDWeightedGauge.ContinuousGauge.minusIdentity S.bundle := by
    apply forward_ext
    funext t
    apply ContinuousLinearEquiv.ext
    funext s
    change (δ (-1)).val.1.map t s = -s
    rw [(hδ (-1) (by rw [norm_neg, norm_one])).1 t s,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      neg_zero, neg_one_smul, zero_smul, add_zero]
  have hsign : ∀ u : S.Gauge, central u → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w := by
    intro u hu
    rcases hu with hp | hm
    · refine ⟨1, norm_one, ?_⟩
      exact hDom.gauge_faithful (hp.trans hplus.symm)
    · refine ⟨-1, by rw [norm_neg, norm_one], ?_⟩
      exact hDom.gauge_faithful (hm.trans hminus.symm)
  have hbase : ∀ u : S.Gauge, central u → ∀ z : X,
      inter u (incl 0) (incl z) → z = 0 := by
    intro u hu z hz
    obtain ⟨w, hw, rfl⟩ := hsign u hu
    have hfix := (hδ w hw).2.2 0
    rw [map_zero] at hfix
    apply hinj
    exact (hDom.gauge_action hGeom.order_admissible (δ w) (incl 0)).unique hz hfix
  have hrot := actual_rotations incl inter central δ ρ P₁ J₁
    (fun w hw => (hδ w hw).2.1) (fun w hw => (hδ w hw).2.2) hρ
  exact OriginalTheCircleAndOneOriginalCenterSufficeForAllOrbitTests.the_circle_and_one_original_center_suffice_for_all_orbit_tests
    S hGeom hMeas hDom W X d B₀ P₁ J₁ H hH incl x central hi hstab hbase
    V Y q Λ T E₀ hd R₁ (fourth_power_injective R₁ hfour) rfl hrot D hdense ha

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → Measured S →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
  let P := ASDGeometry.Complement S.completion;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  ∀ (W X : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B₀ : W →L[ℝ] X →L[ℝ] X),
    ∀ (incl : X → S.Configuration) (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X)
      (j₀ : ∀ q : P, ASDAdjoint.Fiber S.bundle q),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
    ∀ (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B₀ ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J₁;
    let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
      inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
    ∀ x : X, Continuous incl → Function.Injective incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) → central u) →
    ∀ (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (T : X →L[ℝ] Y) (E₀ : W ≃L[ℝ] Λ.ker),
    (∀ w, q (T (d w)) = -(E₀ w).val) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B₀ p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := the_same_split_circle_and_the_vanishing_first_row_supply_all_actual_orbit_velocities.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSplitCircleAndTheVanishingFirstRowSupplyAllActualOrbitVelocities

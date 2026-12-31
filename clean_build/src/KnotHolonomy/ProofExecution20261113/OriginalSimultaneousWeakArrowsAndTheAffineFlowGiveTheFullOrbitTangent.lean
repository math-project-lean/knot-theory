import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
import KnotHolonomy.ProofExecution20261113.OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
import KnotHolonomy.ProofExecution20261113.OriginalClosedSimultaneousArrowsAloneForceTheOrbitVelocityToBeInjective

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSimultaneousWeakArrowsAndTheAffineFlowGiveTheFullOrbitTangent

universe u

/-- Joint continuity supplies pointwise continuity of the zero-angle slice.
Only this slice needs approximation by the dense family of physical arrows. -/
private theorem extend_slice {W X : Type} [TopologicalSpace W] [TopologicalSpace X]
    (A : (X → X) → Prop)
    (hclosed : IsClosed {f : X → X | A f})
    (a : W → X → X) (G : (W × ℝ) → X → X)
    (hslice : ∀ ξ z, G (ξ, 0) z = a ξ z)
    (hcont : Continuous (fun u : (W × ℝ) × X => G u.1 u.2))
    (D : Set W) (hdense : Dense D)
    (ha : ∀ ξ ∈ D, A (a ξ)) :
    ∀ ξ, A (a ξ) := by
  have hc : Continuous a := by
    apply continuous_pi
    intro z
    have hi : Continuous (fun ξ : W => ((ξ, (0 : ℝ)), z)) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const
    have heq : (fun ξ => a ξ z) = fun ξ => G (ξ, 0) z :=
      funext fun ξ => (hslice ξ z).symm
    rw [heq]
    exact hcont.comp hi
  have hpre : IsClosed {ξ : W | A (a ξ)} := hclosed.preimage hc
  exact hdense.induction (P := fun ξ => A (a ξ)) ha hpre

/-- The same element acts at the two evaluation points.  In particular
one can apply the stabilizer test even when no gauge is chosen globally. -/
private theorem fixed_origin.{v₁, v₂} {X : Type} [Zero X] {Γ : Type v₁} {C : Type v₂}
    (inter : Γ → C → C → Prop) (incl : X → C) (x : X)
    (hstab : ∀ u, inter u (incl x) (incl x) →
      ∀ z : X, inter u (incl 0) (incl z) → z = 0)
    (f : X → X)
    (hf : ∀ y z, ∃ u, inter u (incl y) (incl (f y)) ∧
      inter u (incl z) (incl (f z)))
    (hfix : f x = x) :
    f 0 = 0 := by
  obtain ⟨u, hx, hzero⟩ := hf x 0
  rw [hfix] at hx
  exact hstab u hx (f 0) hzero

/-- Pass one stationary line of the orbit to the affine flow argument.
The linear and constant terms are taken from the very same splitting. -/
private theorem stationary_line {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : (X → X) → Prop)
    (hcomp : ∀ f g, A f → A g → A (f ∘ g))
    (hclosed : IsClosed {f : X → X | A f})
    (x : X) (hfix : ∀ f, A f → f x = x → f 0 = 0)
    (G : (W × ℝ) → X → X) (hG : ∀ p, A (G p))
    (L : (W × ℝ) → X →L[ℝ] X) (v : (W × ℝ) → X)
    (hL₀ : L 0 = ContinuousLinearMap.id ℝ X) (hv₀ : v 0 = 0)
    (hsplit : ∀ p z, G p z = L p z + v p)
    (p : W × ℝ) (D : X →L[ℝ] X) (b : X)
    (hL : HasDerivAt (fun t : ℝ => L (t • p)) D 0)
    (hv : HasDerivAt (fun t : ℝ => v (t • p)) b 0)
    (hx : HasDerivAt (fun t : ℝ => G (t • p) x) 0 0) :
    b = 0 := by
  let l := fun t : ℝ => L (t • p)
  let w := fun t : ℝ => v (t • p)
  have hl : l 0 = ContinuousLinearMap.id ℝ X := by
    simpa only [l, zero_smul] using hL₀
  have hw : w 0 = 0 := by
    simpa only [w, zero_smul] using hv₀
  have hstep (t : ℝ) : A (fun z => l t z + w t) := by
    have he : G (t • p) = fun z => l t z + w t :=
      funext (hsplit (t • p))
    rw [← he]
    exact hG (t • p)
  have heval : (fun t : ℝ => l t x + w t) = fun t : ℝ => G (t • p) x :=
    funext fun t => (hsplit (t • p) x).symm
  have hz : HasDerivAt (fun t : ℝ => l t x + w t) 0 0 := by
    rw [heval]
    exact hx
  exact OriginalClosedSimultaneousArrowsAloneForceTheOrbitVelocityToBeInjective.closed_simultaneous_arrows_alone_force_the_orbit_velocity_to_be_injective
    X l w D b hl hw hL hv x A hcomp hstep hclosed hfix hz

/-- Once the translation speed vanishes, the first component is zero
and only the nonzero circle generator remains. -/
private theorem separate_components {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (j : X →L[ℝ] X)
    (x : X) (hd : Function.Injective d) (hj : j x ≠ 0)
    (U : (W × ℝ) →L[ℝ] X)
    (hU : ∀ p, U p = B p.1 x - d p.1 + p.2 • j x)
    (hbase : ∀ p, U p = 0 → -d p.1 = 0) :
    Function.Injective U := by
  have hker (p : W × ℝ) (hp : U p = 0) : p = 0 := by
    have hd₀ : d p.1 = 0 := neg_eq_zero.mp (hbase p hp)
    have hfst : p.1 = 0 := hd (hd₀.trans (map_zero d).symm)
    have hphase : p.2 • j x = 0 := by
      rw [hU, hfst, map_zero, map_zero, _root_.zero_apply,
        sub_zero, zero_add] at hp
      exact hp
    have hsnd : p.2 = 0 := (smul_eq_zero.mp hphase).resolve_right hj
    exact Prod.ext hfst hsnd
  intro p q hpq
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hpq, sub_self]

theorem simultaneous_weak_arrows_and_the_affine_flow_give_the_full_orbit_tangent :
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
    ∀ x : X, Function.Injective d → J x ≠ 0 →
    Continuous incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) →
      ∀ z : X, inter u (incl 0) (incl z) → z = 0) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) → (∀ r, Both (R r)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := by
  intro K disk ν omega S hGeom hMeas hDom inter
    W X _ _ _ _ _ d B P J H hH R a G j incl Both x hd hJ hi hstab
    D hdense ha hR
  have hTan := fun q => (hMeas.1 q).2.2.2
  have hcomp : ∀ f g : X → X, Both f → Both g → Both (f ∘ g) :=
    ((OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously.the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hGeom hTan hDom).2.2.2.2 X incl).2.1
  have hclosed : IsClosed {f : X → X | Both f} :=
    ((OriginalTheSimultaneousTwoPointArrowRelationIsClosedOnTheOriginalSpace.the_simultaneous_two_point_arrow_relation_is_closed_on_the_original_space
      S hGeom hMeas).2 X incl hi).1
  have hfix : ∀ f : X → X, Both f → f x = x → f 0 = 0 :=
    fixed_origin inter incl x hstab
  obtain ⟨hzero, hsmooth, L, v, _, _, hL₀, hv₀, hsplit, hline⟩ :=
    OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative.the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  have hR₀ : R 0 = ContinuousLinearMap.id ℝ X := by
    simp [R]
  have hslice : ∀ ξ z, G (ξ, 0) z = a ξ z := by
    intro ξ z
    change a ξ (R 0 z) = a ξ z
    rw [hR₀, ContinuousLinearMap.id_apply]
  have ha' : ∀ ξ, Both (a ξ) :=
    extend_slice Both hclosed a G hslice hsmooth.continuous D hdense ha
  have hG : ∀ p : W × ℝ, Both (G p) := by
    intro p
    exact hcomp (a p.1) (R p.2) (ha' p.1) (hR p.2)
  refine ⟨hG, hzero, ?_⟩
  intro U hU
  have hj : j x ≠ 0 := by
    change (2 : ℝ) • J x ≠ 0
    exact (smul_ne_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mpr hJ
  have hbase (p : W × ℝ) (hp : U p = 0) : -d p.1 = 0 := by
    obtain ⟨hL, hv, heval⟩ := hline p
    have hx : HasDerivAt (fun t : ℝ => G (t • p) x) 0 0 := by
      have hvel : B p.1 x - d p.1 + p.2 • j x = 0 := (hU p).symm.trans hp
      have hder : HasDerivAt (fun t : ℝ => G (t • p) x)
          (B p.1 x - d p.1 + p.2 • j x) 0 := heval x
      rw [hvel] at hder
      exact hder
    exact stationary_line Both hcomp hclosed x hfix G hG L v hL₀ hv₀ hsplit
      p (B p.1 + p.2 • j) (-d p.1) hL hv hx
  refine ⟨separate_components d B j x hd hj U hU hbase, hsmooth, ?_⟩
  intro test htest u
  refine ⟨fun t : ℝ => G (t • u) x, ?_, ?_, ?_⟩
  · simpa only [zero_smul] using hzero x
  · rw [hU]
    exact (hline u).2.2 x
  · have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 (0 : W × ℝ)) := by
      simpa only [id_eq, zero_smul] using
        (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).smul_const u
    exact ht.eventually htest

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
    ∀ x : X, Function.Injective d → J x ≠ 0 →
    Continuous incl →
    (∀ u : S.Gauge, inter u (incl x) (incl x) →
      ∀ z : X, inter u (incl 0) (incl z) → z = 0) →
    ∀ D : Set W, Dense D → (∀ ξ ∈ D, Both (a ξ)) → (∀ r, Both (R r)) →
    (∀ p, Both (G p)) ∧ (∀ z, G 0 z = z) ∧
    ∀ U : (W × ℝ) →L[ℝ] X,
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    Function.Injective U ∧ ContDiff ℝ ∞ (fun u : (W × ℝ) × X => G u.1 u.2) ∧
    ∀ test : X → Prop, (∀ᶠ p in 𝓝 (0 : W × ℝ), test (G p x)) →
    ∀ u : W × ℝ, ∃ c : ℝ → X,
      c 0 = x ∧ HasDerivAt c (U u) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), test (c t) := simultaneous_weak_arrows_and_the_affine_flow_give_the_full_orbit_tangent.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSimultaneousWeakArrowsAndTheAffineFlowGiveTheFullOrbitTangent

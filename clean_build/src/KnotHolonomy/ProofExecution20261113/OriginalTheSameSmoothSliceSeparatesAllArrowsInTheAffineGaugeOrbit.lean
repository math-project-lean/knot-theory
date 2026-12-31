import KnotHolonomy.ProofExecution20261113.OriginalASingleInteriorOrbitPieceControlsAllMovingArrows
import KnotHolonomy.ProofExecution20261113.OriginalASeparableBaseOrbitProvidesTheRequiredCountableTranslations
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueRotationsGiveTheSameReversedLocalOrbit
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTheAffineExponentialGaugeUsesThatSameLocalSlice

noncomputable section
open Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KnotHolonomy.ProofExecution20261113.OriginalASingleInteriorOrbitPieceControlsAllMovingArrows
open KnotHolonomy.ProofExecution20261113.OriginalASeparableBaseOrbitProvidesTheRequiredCountableTranslations
open KnotHolonomy.ProofExecution20261113.OriginalTheTrueRotationsGiveTheSameReversedLocalOrbit
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
open KnotHolonomy.ProofExecution20261113.OriginalTheAffineExponentialGaugeUsesThatSameLocalSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothSliceSeparatesAllArrowsInTheAffineGaugeOrbit

universe u

private def lifted {X : Type u} [TopologicalSpace X]
    (Ad : (X → X) → Prop) (f : X → X) : Prop :=
  ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ ∀ z, F z = f z

private theorem liftedForward {X : Type u} [TopologicalSpace X]
    {Ad : (X → X) → Prop} {f : X → X} (hf : lifted Ad f) : Ad f := by
  obtain ⟨F, hF, _, he⟩ := hf
  exact (funext he : (F : X → X) = f) ▸ hF

private theorem composeLift {X : Type u} [TopologicalSpace X]
    (Ad : (X → X) → Prop)
    (hcomp : ∀ F K, Ad F → Ad K → Ad (F ∘ K))
    (f g : X → X) (hf : lifted Ad f) (hg : lifted Ad g) :
    lifted Ad (f ∘ g) := by
  obtain ⟨F, hF, hi, hfe⟩ := hf
  obtain ⟨K, hK, hk, hge⟩ := hg
  refine ⟨K.trans F, hcomp F K hF hK, hcomp K.symm F.symm hk hi, ?_⟩
  intro z
  exact (hfe (K z)).trans (congrArg f (hge z))

private theorem returnOnOrbit
    (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [SecondCountableTopology X]
    (Ad : (X → X) → Prop) (x : X) (R : ℝ → X →L[ℝ] X) (a : W → X → X)
    (hid : Ad id) (hcomp : ∀ F K, Ad F → Ad K → Ad (F ∘ K))
    (hR : ∀ r, Ad (R r))
    (S : ℝ → X ≃ₜ X)
    (hS : ∀ r z, S r z = R r z)
    (hi : ∀ r z, (S r).symm z = R (-r) z)
    (hadd : ∀ r s z, S (r + s) z = S r (S s z))
    (hsplit : ∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (K b))) :
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y};
    IsClosed O → ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    ∃ F : X → X, lifted Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
  intro O hO C hC hsmall
  let L : Set X := {y | ∃ F : X ≃ₜ X, lifted Ad F ∧ lifted Ad F.symm ∧ F x = y}
  have horbit : L = O := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨F, hF, hFi, hxy⟩
      exact ⟨F, liftedForward hF, liftedForward hFi, hxy⟩
    · rintro ⟨F, hF, hFi, hxy⟩
      exact ⟨F, ⟨F, hF, hFi, fun _ => rfl⟩,
        ⟨F.symm, hFi, hF, fun _ => rfl⟩, hxy⟩
  have hclosed : IsClosed L := horbit.symm ▸ hO
  have hrat (q : ℚ) :
      lifted Ad (S (q : ℝ)) ∧ lifted Ad (S (q : ℝ)).symm := by
    have hs : Ad (S (q : ℝ)) := by
      rw [show (S (q : ℝ) : X → X) = R (q : ℝ) from funext (hS _)]
      exact hR _
    have ht : Ad (S (q : ℝ)).symm := by
      rw [show ((S (q : ℝ)).symm : X → X) = R (-(q : ℝ)) from funext (hi _)]
      exact hR _
    exact ⟨⟨S (q : ℝ), hs, ht, fun _ => rfl⟩, ⟨(S (q : ℝ)).symm, ht, hs, fun _ => rfl⟩⟩
  have hlocal : ∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ K : X → X, lifted Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = S r (a ξ (K b)) := by
    intro D hD
    filter_upwards [hsplit D hD] with v hv
    obtain ⟨ξ, hξ, hfix⟩ := hv
    refine ⟨ξ, hξ, ?_⟩
    intro K hK hKv b
    obtain ⟨r, hr⟩ := hfix K (liftedForward hK) hKv b
    exact ⟨r, hr.trans (hS _ _).symm⟩
  have hpiece : ∀ᶠ p : W × ℝ in 𝓝 0, S p.2 (a p.1 x) ∈ C := by
    filter_upwards [hsmall] with p hp
    rw [hS]
    exact hp
  rw [← horbit]
  exact a_separable_base_orbit_provides_the_required_countable_translations
    W X (lifted Ad) x S a hclosed ⟨Homeomorph.refl X, hid, hid, fun _ => rfl⟩
    (composeLift Ad hcomp) hadd hrat hlocal C hC hpiece

private theorem separateAbstractOrbit :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SecondCountableTopology X]
      (R : ℝ → X →L[ℝ] X) (a : W → X → X),
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z);
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (x : X) (U : (W × ℝ) →L[ℝ] X) (T : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ z, G 0 z = z) →
    (∀ z, J₁ 0 z = z) →
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) →
    ContDiff ℝ ∞ (fun q : (W × ℝ) × X => J₁ q.1 q.2) →
    (∀ p z, G (-p) (J₁ p z) = z) →
    (∀ p, ∃ F : X ≃ₜ X, (∀ z, F z = G p z) ∧ (∀ z, F.symm z = J₁ (-p) z)) →
    (∃ S : ℝ → X ≃ₜ X, (∀ r z, S r z = R r z) ∧
      (∀ r z, (S r).symm z = R (-r) z) ∧
      (∀ r s z, S (r + s) z = S r (S s z))) →
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) →
    (∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      (∀ᶠ z in 𝓝 x, G (c z) z - x ∈ T.ker) ∧
      (∀ᶠ q : (W × ℝ) × X in 𝓝 (0, x), G q.1 q.2 - x ∈ T.ker → q.1 = c q.2) ∧
      (∀ᶠ z in 𝓝 x, z - x ∈ T.ker → c z = 0)) →
    (∀ p, e p = T (U p)) →
    ∀ Ad : (X → X) → Prop, Ad id →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (R r)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
    IsClosed O →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (K b))) →
    (∀ (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 x) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 x)) →
    ∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      ∃ D : Set X, IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ T.ker → t - x ∈ T.ker →
        ∀ F : X ≃ₜ X, Ad F → Ad F.symm → F s = t → s = t) ∧
      ∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ T.ker ∧
        Ad (G (c z)) ∧ (z - x ∈ T.ker → c z = 0) := by
  intro W X _ _ _ _ _ _ _ R a G J₁ V _ _ _ x U T e hG0 hJ0 hG hJ hback hlift
    hrot hder hslice he Ad hid hcomp ha hR hfree O hO hsplit hseq
  obtain ⟨S, hS, hi, hadd⟩ := hrot
  have hg (p : W × ℝ) : Ad (G p) :=
    hcomp (a p.1) (R p.2) (ha _) (hR _)
  have hj (p : W × ℝ) : Ad (J₁ p) :=
    hcomp (R p.2) (a p.1) (hR _) (ha _)
  have hboth (p : W × ℝ) : lifted Ad (G p) := by
    obtain ⟨F, hF, hFi⟩ := hlift p
    have hf : Ad F := by
      rw [show (F : X → X) = G p from funext hF]
      exact hg _
    have hinv : Ad F.symm := by
      rw [show (F.symm : X → X) = J₁ (-p) from funext hFi]
      exact hj _
    exact ⟨F, hf, hinv, hF⟩
  have hx : x ∈ O := ⟨Homeomorph.refl X, hid, hid, rfl⟩
  have horbit (f : X → X) (hf : lifted Ad f) : f x ∈ O := by
    obtain ⟨F, hF, hFi, hp⟩ := hf
    exact ⟨F, hF, hFi, hp x⟩
  have hstab (f : X → X) (hf : lifted Ad f) (hfx : f x = x) : ∀ z, f z = z :=
    hfree f (liftedForward hf) hfx
  have hpiece (C : Set X) (hC : IsClosed C)
      (hsmall : ∀ᶠ p : W × ℝ in 𝓝 0, J₁ p x ∈ C)
      (_ : ∀ z ∈ C, ∃ p, G p z = x) :
      ∃ F : X → X, lifted Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C :=
    returnOnOrbit W X Ad x R a hid hcomp hR S hS hi hadd hsplit hO C hC hsmall
  have hsub (f : ℕ → X → X) (s t : ℕ → X)
      (hf : ∀ n, lifted Ad (f n))
      (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x))
      (hst : ∀ n, f n (s n) = t n)
      (_ : ∀ n, s n - x ∈ T.ker) (_ : ∀ n, t n - x ∈ T.ker) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => f (τ n) x) atTop (𝓝 x) := by
    have hrep (n : ℕ) : ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ ∀ z, F z = f n z :=
      hf n
    let F : ℕ → X ≃ₜ X := fun n => Classical.choose (hrep n)
    have hF (n : ℕ) : Ad (F n) ∧ Ad (F n).symm ∧ ∀ z, F n z = f n z :=
      Classical.choose_spec (hrep n)
    obtain ⟨τ, hτ, hlim⟩ := hseq F s t (fun n => ⟨(hF n).1, (hF n).2.1⟩)
      hs ht (fun n => ((hF n).2.2 (s n)).trans (hst n))
    refine ⟨τ, hτ, ?_⟩
    have heq : (fun n => F (τ n) x) = (fun n => f (τ n) x) :=
      funext fun n => (hF (τ n)).2.2 x
    rw [← heq]
    exact hlim
  have hpair₀ : Continuous (fun p : W × ℝ => (p, x)) :=
    continuous_id.prodMk continuous_const
  have hcont : Continuous (fun p : W × ℝ => J₁ p x) :=
    hJ.continuous.comp hpair₀
  obtain ⟨D, hD, hxD, huniq⟩ :=
    a_single_interior_orbit_piece_controls_all_moving_arrows
      (W × ℝ) X V G x U T e hG0 hG hder he (lifted Ad) (composeLift Ad hcomp)
      hboth hstab (fun p => J₁ p x) hcont.continuousAt (hJ0 x) (fun p => hback p x)
      O hx horbit hpiece hsub
  obtain ⟨c, hcdata⟩ := hslice
  have hcx := hcdata.1
  have hc := hcdata.2.1
  have hker := hcdata.2.2.1
  have hfix := hcdata.2.2.2.2
  refine ⟨c, hcx, hc, D, hD, hxD, ?_, ?_⟩
  · intro s hs t ht hsk htk F hF hFi hst
    have htriv := huniq s hs t ht hsk htk F ⟨F, hF, hFi, fun _ => rfl⟩ hst
    exact (htriv s).symm.trans hst
  · have hpair : ContinuousAt (fun z => (c z, z)) x :=
      hc.continuousAt.prodMk continuousAt_id
    have hs : ContinuousAt (fun z => G (c z) z) x :=
      hG.continuous.continuousAt.comp hpair
    have hmem : G (c x) x ∈ D := by
      rw [hcx, hG0]
      exact hxD
    have hnear : ∀ᶠ z in 𝓝 x, G (c z) z ∈ D := hs (hD.mem_nhds hmem)
    filter_upwards [hnear, hker, hfix] with z hz hk hf
    exact ⟨hz, hk, hg _, hf⟩

theorem the_same_smooth_slice_separates_all_arrows_in_the_affine_gauge_orbit :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SecondCountableTopology X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    P.comp P = P → J.comp J = -P → P.comp J = J → J.comp P = J →
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (x : X) (U : (W × ℝ) →L[ℝ] X) (T : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    (∀ p, e p = T (U p)) →
    ∀ Ad : (X → X) → Prop, Ad id →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (R r)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
    IsClosed O →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (K b))) →
    (∀ (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 x) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 x)) →
    ∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      ∃ D : Set X, IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ T.ker → t - x ∈ T.ker →
        ∀ F : X ≃ₜ X, Ad F → Ad F.symm → F s = t → s = t) ∧
      ∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ T.ker ∧
        Ad (G (c z)) ∧ (z - x ∈ T.ker → c z = 0) := by
  intro W X _ _ _ _ _ _ _ d B P J H hH R a G j hPP hJJ hPJ hJP
    V _ _ _ x U T e hU he Ad hid hcomp ha hR hfree O hO hsplit hseq
  have rotations :=
    the_true_rotations_give_the_same_reversed_local_orbit
      W X d B P J H hH hPP hJJ hPJ hJP
  have regular := rotations.2.2
  have inverses := regular.2.2.2
  have homeos := inverses.2.2
  have slice :=
    the_affine_exponential_gauge_uses_that_same_local_slice
      W X d B P J H hH V x U T e hU he
  refine separateAbstractOrbit W X R a V x U T e rotations.1 rotations.2.1
    regular.1 regular.2.1 inverses.1 homeos.1 homeos.2.2 ?_ slice.2.2.1
    he Ad hid hcomp ha hR hfree hO hsplit hseq
  have physical :=
    the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  obtain ⟨L, hL⟩ := physical.2.2
  obtain ⟨v, hv⟩ := hL
  have hd := hv.2.2.2.2.2
  intro p
  rw [hU p]
  exact (hd p).2.2 x

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SecondCountableTopology X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;
    P.comp P = P → J.comp J = -P → P.comp J = J → J.comp P = J →
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (x : X) (U : (W × ℝ) →L[ℝ] X) (T : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
    (∀ p, e p = T (U p)) →
    ∀ Ad : (X → X) → Prop, Ad id →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (R r)) →
    (∀ F, Ad F → F x = x → ∀ z, F z = z) →
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
    IsClosed O →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (K b))) →
    (∀ (F : ℕ → X ≃ₜ X) (s t : ℕ → X),
      (∀ n, Ad (F n) ∧ Ad (F n).symm) →
      Tendsto s atTop (𝓝 x) → Tendsto t atTop (𝓝 x) →
      (∀ n, F n (s n) = t n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => F (τ n) x) atTop (𝓝 x)) →
    ∃ c : X → W × ℝ, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧
      ∃ D : Set X, IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ T.ker → t - x ∈ T.ker →
        ∀ F : X ≃ₜ X, Ad F → Ad F.symm → F s = t → s = t) ∧
      ∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ T.ker ∧
        Ad (G (c z)) ∧ (z - x ∈ T.ker → c z = 0) := the_same_smooth_slice_separates_all_arrows_in_the_affine_gauge_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothSliceSeparatesAllArrowsInTheAffineGaugeOrbit

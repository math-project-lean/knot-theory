import KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay
import KnotHolonomy.ProofExecution20261113.OriginalFiniteOrbitColumnsGiveTheActualOrdinarySlices
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothSliceSeparatesAllArrowsInTheAffineGaugeOrbit
import KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000000


open Set Function Filter WithLp
open scoped Topology ContDiff BigOperators InnerProductSpace
open Topology TopologicalSpace
open scoped NNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASingleInteriorOrbitPieceControlsAllMovingArrows
open KnotHolonomy.ProofExecution20261113.OriginalASeparableBaseOrbitProvidesTheRequiredCountableTranslations
open KnotHolonomy.ProofExecution20261113.OriginalTheTrueRotationsGiveTheSameReversedLocalOrbit
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
open KnotHolonomy.ProofExecution20261113.OriginalTheAffineExponentialGaugeUsesThatSameLocalSlice

open private liftedForward returnOnOrbit from KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothSliceSeparatesAllArrowsInTheAffineGaugeOrbit
open private on_an_ordinary_slice from KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
open private protected_open from KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow
open private Patch Covers ray_patch from KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay
open private Dir labels finite_saturation one_ordinary_slice from KnotHolonomy.ProofExecution20261113.OriginalFiniteOrbitColumnsGiveTheActualOrdinarySlices
open KnotHolonomy.ProofExecution20261113.OriginalTwoFiniteCoversExcludeAnIsolatedBoundaryRay
open KnotHolonomy.ProofExecution20261113.OriginalFiniteOrbitColumnsGiveTheActualOrdinarySlices

namespace KnotHolonomy.ProofExecution20261113.OriginalOneProtectedRayContradictsTheSameAffineSurgery

universe u

private theorem separateAllArrows :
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
    (∀ p z, J₁ (-p) (G p z) = z) →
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

    (∀ F, Ad F → ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ ∀ z, L z = F z) →
    let J' := fun (p : W × ℝ) => J₁ (-p)
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) ∧
    (∀ p, Ad (G p)) ∧ (∀ p, Ad (J' p)) ∧
    (∀ b, ContDiff ℝ ∞ (fun p => J' p b)) ∧
    (∀ p z, J' p (G p z) = z) ∧
    ∃ (c : X → W × ℝ) (D : Set X),
      c x = 0 ∧ ContinuousAt c x ∧ IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ T.ker → t - x ∈ T.ker →
        ∀ F, Ad F → F s = t → F = id) ∧
      (∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ T.ker) := by
  intro W X _ _ _ _ _ _ _ R a G J₁ V _ _ _ x U T e hG0 hJ0 hG hJ hback hrev
    hrot hder hslice he Ad hid hcomp ha hR hfree O hO hsplit hseq hlift J'
  obtain ⟨S,hS,hi,hadd⟩ := hrot
  have hg (p : W × ℝ) : Ad (G p) := hcomp (a p.1) (R p.2) (ha p.1) (hR p.2)
  have hj (p : W × ℝ) : Ad (J' p) := hcomp (R (-p).2) (a (-p).1) (hR _) (ha _)
  have hpiece (C : Set X) (hC : IsClosed C)
      (hsmall : ∀ᶠ p : W × ℝ in 𝓝 0, J₁ p x ∈ C)
      (_ : ∀ z ∈ C, ∃ p, G p z = x) :
      ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
    obtain ⟨F,hF,hc,hn⟩ :=
      returnOnOrbit W X Ad x R a hid hcomp hR S hS hi hadd hsplit hO C hC hsmall
    exact ⟨F,liftedForward hF,hc,hn⟩
  have horbit (F : X → X) (hF : Ad F) : F x ∈ O := by
    obtain ⟨L,hL,hLi,eL⟩ := hlift _ hF
    exact ⟨L,hL,hLi,eL x⟩
  have hsub (f : ℕ → X → X) (s t : ℕ → X)
      (hf : ∀ n, Ad (f n))
      (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 x))
      (hst : ∀ n, f n (s n) = t n)
      (_ : ∀ n, s n - x ∈ T.ker) (_ : ∀ n, t n - x ∈ T.ker) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => f (τ n) x) atTop (𝓝 x) := by
    let F : ℕ → X ≃ₜ X := fun n => Classical.choose (hlift (f n) (hf n))
    have hfam (n : ℕ) : Ad (F n) ∧ Ad (F n).symm ∧ ∀ z, F n z = f n z :=
      Classical.choose_spec (hlift (f n) (hf n))
    obtain ⟨τ,hτ,ht'⟩ := hseq F s t (fun n => ⟨(hfam n).1,(hfam n).2.1⟩) hs ht
      (fun n => ((hfam n).2.2 (s n)).trans (hst n))
    have heq : (fun n => F (τ n) x) = (fun n => f (τ n) x) :=
      funext fun n => (hfam (τ n)).2.2 x
    rw [heq] at ht'
    exact ⟨τ,hτ,ht'⟩
  have hcont : Continuous (fun p : W × ℝ => J₁ p x) :=
    hJ.continuous.comp (show Continuous (fun p : W × ℝ => (p, x)) from
      continuous_id.prodMk continuous_const)

  have hx : x ∈ O := ⟨Homeomorph.refl X,hid,hid,rfl⟩
  obtain ⟨D,hD,hxD,huniq⟩ :=
    a_single_interior_orbit_piece_controls_all_moving_arrows
      (W × ℝ) X V G x U T e hG0 hG hder he Ad hcomp hg hfree
      (fun p => J₁ p x) hcont.continuousAt (hJ0 x) (fun p => hback p x)
      O hx horbit hpiece hsub
  obtain ⟨c,hcdata⟩ := hslice
  have hcx := hcdata.1
  have hc := hcdata.2.1
  have hker := hcdata.2.2.1
  refine ⟨hG0,hG,hder,hg,hj,?_,hrev,c,D,hcx,hc.continuousAt,hD,hxD,?_,?_⟩
  · intro b
    have hpair : ContDiff ℝ ∞ (fun p : W × ℝ => (-p, b)) :=
      contDiff_id.neg.prodMk contDiff_const
    exact hJ.comp hpair
  · intro s hs t ht hsk htk F hF hst
    exact funext (huniq s hs t ht hsk htk F hF hst)
  · have hs : ContinuousAt (fun z => G (c z) z) x :=
      hG.continuous.continuousAt.comp (hc.continuousAt.prodMk continuousAt_id)
    have hm : G (c x) x ∈ D := by rw [hcx,hG0]; exact hxD
    have hmem : ∀ᶠ z in 𝓝 x, G (c z) z ∈ D := hs (hD.mem_nhds hm)
    exact hmem.and hker

/-- Keep the stronger conclusion of the moving-arrow lemma: the entire map
    of every arrow between two nearby slice representatives is the identity.
    Equality of the two points alone does not transport a bump. -/
private theorem full_identity_on_the_local_slice :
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

    (∀ F, Ad F → ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ ∀ z, L z = F z) →
    let J₁ := fun (p : W × ℝ) (z : X) => R p.2 (a p.1 z)
    let J' := fun (p : W × ℝ) => J₁ (-p)
    (∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) ∧
    (∀ p, Ad (G p)) ∧ (∀ p, Ad (J' p)) ∧
    (∀ b, ContDiff ℝ ∞ (fun p => J' p b)) ∧
    (∀ p z, J' p (G p z) = z) ∧
    ∃ (c : X → W × ℝ) (D : Set X),
      c x = 0 ∧ ContinuousAt c x ∧ IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ T.ker → t - x ∈ T.ker →
        ∀ F, Ad F → F s = t → F = id) ∧
      (∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ T.ker) := by
  intro W X _ _ _ _ _ _ _ d B P J H hH R a G j hPP hJJ hPJ hJP
    V _ _ _ x U T e hU he Ad hid hcomp ha hR hfree O hO hsplit hseq hlift J₁ J'
  have rotations :=
    the_true_rotations_give_the_same_reversed_local_orbit W X d B P J H hH hPP hJJ hPJ hJP
  have regular := rotations.2.2
  have inverses := regular.2.2.2
  have slice :=
    the_affine_exponential_gauge_uses_that_same_local_slice
      W X d B P J H hH V x U T e hU he
  refine separateAllArrows W X R a V x U T e rotations.1 rotations.2.1
    regular.1 regular.2.1 inverses.1 inverses.2.1 inverses.2.2.2.2 ?_ slice.2.2.1
    he Ad hid hcomp ha hR hfree hO hsplit hseq hlift
  have physical :=
    the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  obtain ⟨L,hL⟩ := physical.2.2
  obtain ⟨v,hv⟩ := hL
  have hd := hv.2.2.2.2.2
  intro p
  rw [hU p]
  exact (hd p).2.2 x

section

variable {X Y V Q : Type u}
 [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
 [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
 [TopologicalSpace Q] [T2Space Q]

omit [CompleteSpace X] [SecondCountableTopology X] [CompleteSpace Y] [CompleteSpace V] in
/-- Combine all local data. Only projected equations are needed at ordinary
    points, and the compactness hypothesis concerns the central labels. -/
private theorem combine_ordinary_slices
    (proj : X → Q) (M : Set Q) (b : Q) (q : Y →L[ℝ] V)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (π₀ : Y →L[ℝ] q.ker) (F : X → Y)
    (hc : IsCompact M) (hb : b ∈ M)
    (hz : ∀ n H m, labels proj M b q Ad A π₀ F n H m 0 ↔ m ∈ M)
    (hcentre : ∀ n H, ∃ U : Set Q, IsOpen U ∧ b ∈ U ∧
       ∀ m ∈ U, ∀ p, labels proj M b q Ad A π₀ F n H m p ↔ m ∈ M)
    (φ : NNReal → Q) (d : NNReal) (hd : 0 < d)
    (hφ0 : φ 0 = b) (hφi : InjOn φ (Iic d))
    (hop : IsOpen {m : M | m.val ∈ φ '' Iio d})
    (e : Iio d ≃ₜ {m : M | m.val ∈ φ '' Iio d})
    (he : ∀ t, (e t).val.val = φ t.val) (U : Set Q) (hcomp : IsCompact (M \ U)) :
    let Z := labels proj M b q Ad A π₀ F
    (∀ m ∈ M ∩ U, m ≠ b → ∃ c, Covers Z b m 0 c) →
    (∀ m ∈ M \ U, ∃ V : Set Q, IsOpen V ∧ m ∈ V ∧
       ∃ (k : ℕ) (c : Fin k → ↥(Dir proj M b q Ad A)), ∀ a ∈ M ∩ V, Covers Z b a k c) →
    False := by
  intro Z hpro hact
  refine finite_columns_and_patches Z M U b hc hcomp hz ?_ ?_ ?_ hact
  · intro n H p
    obtain ⟨_,_,hu,h⟩ := hcentre n H
    exact (h b hu p).mpr hb
  · intro n H
    obtain ⟨V,hV,hb',hv⟩ := hcentre n H
    exact ray_patch (Z n H) M b φ d hd hφ0 hφi hop e he V hV hb' hv
  · intro m hm hn n H
    obtain ⟨c,hc'⟩ := hpro m hm hn
    have hi : Function.Injective (Fin.elim0 : Fin 0 → Fin n) := by
      intro i
      exact Fin.elim0 i
    exact hc' n H Fin.elim0 hi (fun i => Fin.elim0 i)

end

private theorem rowsFromSlice :
    ∀ {W X Y V Q : Type u}
      [NormedAddCommGroup W]
      [NormedSpace ℝ W]
      [CompleteSpace W]
      [NormedAddCommGroup X]
      [InnerProductSpace ℝ X]
      [CompleteSpace X]
      [SecondCountableTopology X]
      [NormedAddCommGroup Y]
      [InnerProductSpace ℝ Y]
      [CompleteSpace Y]
      [NormedAddCommGroup V]
      [InnerProductSpace ℝ V]
      [CompleteSpace V]
      [TopologicalSpace Q]
      [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    (Continuous proj) →
    (IsOpenMap proj) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    (Ad id) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    (A id = LinearMap.id) →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    (IsCompact M) →
    (b ∈ M) →
    ∀ (π₀ : Y →L[ℝ] q.ker)
      (F : X → Y)
      (Ω : Set X),
    (IsOpen Ω) →
    (proj ⁻¹' M ⊆ Ω) →
    (ContDiffOn ℝ ∞ F Ω) →
    (∀ x, π₀ (F x) = 0 ↔ proj x ∈ M) →
    let Z := labels proj M b q Ad A π₀ F;
    (∀ n H m, Z n H m 0 ↔ m ∈ M) →
    (∀ n H x p, Z n H (proj x) p ↔
      π₀ (F x) + ∑ j : Fin n, p j.val • π₀ ((H j).val x) = 0) →
    ∀ (G J' : (W × ℝ) → X → X) (x : X), proj x ∈ M → proj x ≠ b →
    ∀ (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
    (∀ p, e p = R (U p)) →
    (∀ z : X, ∃! p, z - U p ∈ R.ker) →
    let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL;
    D.IsFredholm → D.index = 1 →
    (∃ (k : ℕ) (p z : Fin k → X), ∀ y : q.ker,
      ∃ (v : R.ker) (c : Fin k → ℝ), y = D v + ∑ i, c i • π₀ (B (p i) (z i))) →
    ((∀ z, G 0 z = z) ∧ ContDiff ℝ ∞ (fun q : (W × ℝ) × X => G q.1 q.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0) ∧
    (∀ p, Ad (G p)) ∧ (∀ p, Ad (J' p)) ∧
    (∀ b, ContDiff ℝ ∞ (fun p => J' p b)) ∧
    (∀ p z, J' p (G p z) = z) ∧
    ∃ (c : X → W × ℝ) (D : Set X),
      c x = 0 ∧ ContinuousAt c x ∧ IsOpen D ∧ x ∈ D ∧
      (∀ s ∈ D, ∀ t ∈ D, s - x ∈ R.ker → t - x ∈ R.ker →
        ∀ F, Ad F → F s = t → F = id) ∧
      (∀ᶠ z in 𝓝 x, G (c z) z ∈ D ∧ G (c z) z - x ∈ R.ker)) →
    let C := ↥(Dir proj M b q Ad A);
    let onto := fun y : X => Function.Surjective (π₀.comp (fderiv ℝ F y));
      (onto x → ∃ c, Covers Z b (proj x) 0 c) ∧
      (∃ L : Set Q, IsOpen L ∧ proj x ∈ L ∧
        ∃ (k : ℕ) (c : Fin k → C), ∀ m ∈ M ∩ L, Covers Z b m k c) := by
  classical
  intro W X Y V Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj M b q Ad A hπ hop hfix hact hid hcomp hinv
    haff hsm hI hA B hB hq hM hb π₀ F Ω hΩ hMΩ hF hlabels Z hzero hread
    G J' x hx hn U R e he hdec D hfred hidx hspan hslice C onto
  have hxo : x ∈ Ω := hMΩ hx
  have hd := hslice.2.2
  have hj := hd.2.2.2
  obtain ⟨c,D₀,hc⟩ := hj.2.2
  have hopen := hc.2.2
  have hstrong := hopen.2.2
  obtain ⟨S,hS,hs₀,hi,ho,hcol⟩ :=
    actual_ordinary_columns (P := W × ℝ) proj M b q Ad A hπ hop hfix hact hid hcomp hinv
      haff hsm hI hA B hB hq hM hb G x hn U R e he J' hslice.1 hslice.2.1 hd.1
      hd.2.1 hd.2.2.1 hj.1 hj.2.1 c D₀ hc.1 hc.2.1 hopen.1 hopen.2.1 hstrong.1 hstrong.2
  have hG0 := hslice.1
  have hder := hd.1
  have hGa := hd.2.1
  have localRows := one_ordinary_slice proj M b q Ad A π₀ F hπ hzero hread Ω hΩ hF B x hxo hn R
  constructor
  · intro h
    have hγ (p : W × ℝ) : G ((0:ℝ) • p) x = x ∧
        HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0 ∧
        ∀ᶠ t in 𝓝 (0:ℝ), π₀ (F (G (t • p) x)) = 0 := by
      refine ⟨by rw [zero_smul,hG0],hder p,?_⟩
      exact Eventually.of_forall (fun t =>
        (hlabels (G (t • p) x)).mpr (by rw [hfix (G (t • p)) (hGa (t • p))]; exact hx))
    have hsD : Function.Surjective D := on_an_ordinary_slice F x
      ((hF.contDiffAt (hΩ.mem_nhds hxo)).differentiableAt (by simp)) π₀ h R U
      (fun p t => G (t • p) x) hdec hγ
    let u : Fin 0 → X := Fin.elim0
    let d₀ : Fin 0 → C := Fin.elim0
    have hsp (y : q.ker) : ∃ (v : R.ker) (r : Fin 0 → ℝ),
        y = D v + ∑ i, r i • π₀ (B (u i) (u i)) := by
      obtain ⟨v,hv⟩ := hsD y
      exact ⟨v,0,by simp [hv]⟩
    obtain ⟨L,_,hL,hcov⟩ := localRows 0 u u d₀ hfred hidx hsp S hS hs₀ hi ho
      (fun i => Fin.elim0 i)
    exact ⟨d₀,hcov _ ⟨hx,hL⟩⟩
  · obtain ⟨k,p,z,hspan'⟩ := hspan
    let cols : Fin k → C := fun i => Classical.choose (hcol (p i) (z i))
    have hcols (i : Fin k) := Classical.choose_spec (hcol (p i) (z i))
    obtain ⟨L,hL,hxl,hcov⟩ :=
      localRows k p z cols hfred hidx hspan' S hS hs₀ hi ho hcols
    exact ⟨L,hL,hxl,k,cols,hcov⟩

theorem the_same_affine_surgery_cannot_have_just_one_ray :
    ∀ {W X Y V Q : Type u}
      [NormedAddCommGroup W]
      [NormedSpace ℝ W]
      [CompleteSpace W]
      [NormedAddCommGroup X]
      [InnerProductSpace ℝ X]
      [CompleteSpace X]
      [SecondCountableTopology X]
      [NormedAddCommGroup Y]
      [InnerProductSpace ℝ Y]
      [CompleteSpace Y]
      [NormedAddCommGroup V]
      [InnerProductSpace ℝ V]
      [CompleteSpace V]
      [TopologicalSpace Q]
      [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    (Continuous proj) →
    (IsOpenMap proj) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    (Ad id) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    (A id = LinearMap.id) →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    (Function.Surjective proj) →
    (proj 0 = b) →
    (IsCompact M) →
    (b ∈ M) →
    ∀ (π₀ : Y →L[ℝ] q.ker)
      (F : X → Y)
      (Ω : Set X),
    (IsOpen Ω) →
    (proj ⁻¹' M ⊆ Ω) →
    (ContDiffOn ℝ ∞ F Ω) →
    (∀ x, π₀ (F x) = 0 ↔ proj x ∈ M) →
    (∀ (k : ℕ) (c : Fin k → X → Y),
      (∀ j x, q (c j x) = 0) →
      (∀ j L, Ad L → ∀ x, c j (L x) = A L (c j x)) →
      ∀ r : Fin k → ℝ,
      let z := fun x => π₀ (F x) + ∑ j, r j • π₀ (c j x)
      ∀ L, Ad L → ∀ x, (z (L x)).val = A L (z x).val ∧
        (z (L x) = 0 ↔ z x = 0)) →
    ∀ (free : X → Prop),
    (∀ m ∈ M, m ≠ b → ∃ x, proj x = m ∧ π₀ (F x) = 0 ∧ free x) →
    ∀ (s : NNReal → X)
      (d : NNReal),
    (0 < d) →
    (s 0 = 0) →
    (ContinuousAt s 0) →
    (∀ᶠ t in 𝓝 (0:NNReal), 0 < t → free (s t)) →
    (InjOn (proj ∘ s) (Iic d)) →
    (IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}) →
    ∀ (ray : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}),
    (∀ t, (ray t).val.val = proj (s t.val)) →
    (∀ᶠ x in 𝓝 0, Function.Surjective (π₀.comp (fderiv ℝ F x))) →
    ∀ (dA : W →L[ℝ] X)
      (br : W →L[ℝ] X →L[ℝ] X)
      (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (br ξ p.1 - p.2 • dA ξ, 0)) →
    (P.comp P = P) →
    (J.comp J = -P) →
    (P.comp J = J) →
    (J.comp P = J) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J
    let a := fun (ξ : W) (z : X) => (@NormedSpace.exp ((X × ℝ) →L[ℝ] (X × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((X × ℝ) →L[ℝ] (X × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((X × ℝ) →L[ℝ] (X × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (X × ℝ))))) (H ξ) (z, 1)).1
    let _G := fun (p : W × ℝ) (z : X) => a p.1 (rot p.2 z)
    let j := (2 : ℝ) • J
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (rot r)) →
    (∀ x, free x → ∀ L, Ad L → L x = x → ∀ z, L z = z) →
    (∀ x : X, IsClosed {y | ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ L x = y}) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
       ∀ K : X → X, Ad K → K 0 = v → ∀ y : X, ∃ r : ℝ, y = rot r (a ξ (K y))) →
    (∀ x : X, ∀ (L : ℕ → X ≃ₜ X) (u v : ℕ → X),
      (∀ n, Ad (L n) ∧ Ad (L n).symm) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      (∀ n, L n (u n) = v n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => L (τ n) x) atTop (𝓝 x)) →
    (∀ x ∈ Ω, free x → π₀ (F x) = 0 →
      ∃ (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
      (∀ p, U p = br p.1 x - dA p.1 + p.2 • j x) ∧
      (∀ p, e p = R (U p)) ∧
      (∀ z : X, ∃! p, z - U p ∈ R.ker) ∧
      let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL
      D.IsFredholm ∧ D.index = 1 ∧
      ∃ (k : ℕ) (p z : Fin k → X), ∀ y : q.ker,
        ∃ (v : R.ker) (c : Fin k → ℝ), y = D v + ∑ i, c i • π₀ (B (p i) (z i))) →
    False := by
  classical
  intro W X Y V Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj M b q Ad A hπ hop hfix hact hid hcomp hinv
    haff hsm hI hA B hB hq hsurj hb0 hM hb π₀ F Ω hΩ hMΩ hF hlabels htransport free hrep s d hd
    hs hc hfs hinj horay ray hray honto dA br P J H hH hPP hJJ hPJ hJP rot a G j ha hrot hfree
    hcl hsplit hseq hpoint
  let Z := labels proj M b q Ad A π₀ F
  let C := ↥(Dir proj M b q Ad A)
  obtain ⟨hzero,hcentre,hread⟩ :=
    finite_saturation proj M b q Ad A π₀ F hsurj hact hlabels htransport
  let onto := fun x : X => Function.Surjective (π₀.comp (fderiv ℝ F x))
  have hb' : proj 0 ∈ M := by rw [hb0]; exact hb
  obtain ⟨O,_,hO,hKO,hpro⟩ :=
    protected_open proj M hM hb' s d hd hs hc horay ray hray free onto hfs honto
  have hlift (L : X → X) (hL : Ad L) : ∃ K : X ≃ₜ X, Ad K ∧ Ad K.symm ∧ ∀ z, K z = L z := by
    obtain ⟨L',hL',hl,hr⟩ := hinv _ hL
    let K : X ≃ₜ X :=
      { toFun := L
        invFun := L'
        left_inv := fun z => congrFun hl z
        right_inv := fun z => congrFun hr z
        continuous_toFun := (hsm _ hL).continuous
        continuous_invFun := (hsm _ hL').continuous }
    exact ⟨K,hL,hL',fun _ => rfl⟩
  have main (x : X) (hx : proj x ∈ M) (hn : proj x ≠ b) (hfr : free x) :
      (onto x → ∃ c, Covers Z b (proj x) 0 c) ∧
      (∃ L : Set Q, IsOpen L ∧ proj x ∈ L ∧
        ∃ (k : ℕ) (c : Fin k → C), ∀ m ∈ M ∩ L, Covers Z b m k c) := by
    have hxo : x ∈ Ω := hMΩ hx
    obtain ⟨U,R,e,hdata⟩ := hpoint x hxo hfr ((hlabels x).mpr hx)
    have he := hdata.2.1
    have hD := hdata.2.2.2
    let J' := fun (p : W × ℝ) (z : X) => rot (-p).2 (a (-p).1 z)
    refine rowsFromSlice (W := W) proj M b q Ad A hπ hop hfix hact hid hcomp hinv
      haff hsm hI hA B hB hq hM hb π₀ F Ω hΩ hMΩ hF hlabels hzero hread G J' x hx hn
      U R e he hdata.2.2.1 hD.1 hD.2.1 hD.2.2 ?_
    exact full_identity_on_the_local_slice W X dA br P J H hH hPP hJJ hPJ hJP
      V x U R e hdata.1 he Ad hid hcomp ha hrot (hfree x hfr) (hcl x) hsplit (hseq x) hlift
  have hφ0 : (proj ∘ s) 0 = b := (congrArg proj hs).trans hb0
  refine combine_ordinary_slices proj M b q Ad A π₀ F hM hb hzero hcentre (proj ∘ s)
    d hd hφ0 hinj horay ray hray O hKO ?_ ?_
  · intro m hm hn
    obtain ⟨x,hx,hf,ht⟩ := hpro m hm (fun h => hn (h.trans hb0))
    rw [← hx]
    exact (main x (by rw [hx]; exact hm.1) (by rw [hx]; exact hn) hf).1 ht
  · intro m hm
    have hn : m ≠ b := fun h => hm.2 (by rw [h,← hb0]; exact hO)
    obtain ⟨x,hx,_,hf⟩ := hrep m hm.1 hn
    rw [← hx]
    exact (main x (by rw [hx]; exact hm.1) (by rw [hx]; exact hn) hf).2

private theorem checkedExpected :
  ∀ {W X Y V Q : Type u}
      [NormedAddCommGroup W]
      [NormedSpace ℝ W]
      [CompleteSpace W]
      [NormedAddCommGroup X]
      [InnerProductSpace ℝ X]
      [CompleteSpace X]
      [SecondCountableTopology X]
      [NormedAddCommGroup Y]
      [InnerProductSpace ℝ Y]
      [CompleteSpace Y]
      [NormedAddCommGroup V]
      [InnerProductSpace ℝ V]
      [CompleteSpace V]
      [TopologicalSpace Q]
      [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    (Continuous proj) →
    (IsOpenMap proj) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    (Ad id) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    (A id = LinearMap.id) →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    (Function.Surjective proj) →
    (proj 0 = b) →
    (IsCompact M) →
    (b ∈ M) →
    ∀ (π₀ : Y →L[ℝ] q.ker)
      (F : X → Y)
      (Ω : Set X),
    (IsOpen Ω) →
    (proj ⁻¹' M ⊆ Ω) →
    (ContDiffOn ℝ ∞ F Ω) →
    (∀ x, π₀ (F x) = 0 ↔ proj x ∈ M) →
    (∀ (k : ℕ) (c : Fin k → X → Y),
      (∀ j x, q (c j x) = 0) →
      (∀ j L, Ad L → ∀ x, c j (L x) = A L (c j x)) →
      ∀ r : Fin k → ℝ,
      let z := fun x => π₀ (F x) + ∑ j, r j • π₀ (c j x)
      ∀ L, Ad L → ∀ x, (z (L x)).val = A L (z x).val ∧
        (z (L x) = 0 ↔ z x = 0)) →
    ∀ (free : X → Prop),
    (∀ m ∈ M, m ≠ b → ∃ x, proj x = m ∧ π₀ (F x) = 0 ∧ free x) →
    ∀ (s : NNReal → X)
      (d : NNReal),
    (0 < d) →
    (s 0 = 0) →
    (ContinuousAt s 0) →
    (∀ᶠ t in 𝓝 (0:NNReal), 0 < t → free (s t)) →
    (InjOn (proj ∘ s) (Iic d)) →
    (IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}) →
    ∀ (ray : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}),
    (∀ t, (ray t).val.val = proj (s t.val)) →
    (∀ᶠ x in 𝓝 0, Function.Surjective (π₀.comp (fderiv ℝ F x))) →
    ∀ (dA : W →L[ℝ] X)
      (br : W →L[ℝ] X →L[ℝ] X)
      (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (br ξ p.1 - p.2 • dA ξ, 0)) →
    (P.comp P = P) →
    (J.comp J = -P) →
    (P.comp J = J) →
    (J.comp P = J) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J
    let a := fun (ξ : W) (z : X) => (@NormedSpace.exp ((X × ℝ) →L[ℝ] (X × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((X × ℝ) →L[ℝ] (X × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((X × ℝ) →L[ℝ] (X × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (X × ℝ))))) (H ξ) (z, 1)).1
    let _G := fun (p : W × ℝ) (z : X) => a p.1 (rot p.2 z)
    let j := (2 : ℝ) • J
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (rot r)) →
    (∀ x, free x → ∀ L, Ad L → L x = x → ∀ z, L z = z) →
    (∀ x : X, IsClosed {y | ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ L x = y}) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
       ∀ K : X → X, Ad K → K 0 = v → ∀ y : X, ∃ r : ℝ, y = rot r (a ξ (K y))) →
    (∀ x : X, ∀ (L : ℕ → X ≃ₜ X) (u v : ℕ → X),
      (∀ n, Ad (L n) ∧ Ad (L n).symm) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      (∀ n, L n (u n) = v n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => L (τ n) x) atTop (𝓝 x)) →
    (∀ x ∈ Ω, free x → π₀ (F x) = 0 →
      ∃ (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
      (∀ p, U p = br p.1 x - dA p.1 + p.2 • j x) ∧
      (∀ p, e p = R (U p)) ∧
      (∀ z : X, ∃! p, z - U p ∈ R.ker) ∧
      let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL
      D.IsFredholm ∧ D.index = 1 ∧
      ∃ (k : ℕ) (p z : Fin k → X), ∀ y : q.ker,
        ∃ (v : R.ker) (c : Fin k → ℝ), y = D v + ∑ i, c i • π₀ (B (p i) (z i))) →
    False := the_same_affine_surgery_cannot_have_just_one_ray.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneProtectedRayContradictsTheSameAffineSurgery

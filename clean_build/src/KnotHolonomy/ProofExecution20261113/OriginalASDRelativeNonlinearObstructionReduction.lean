import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function Filter ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace Topology MeasureTheory ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeNonlinearObstructionReduction

universe u v w z s

def original_relative_asd_directions_supply_the_exact_finite_universal_inverseExpected : Prop :=
    ∀ (X : Type u) (Y : Type v) (Par : Type w)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c);
    ∀ (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y) (ell : Y →L[ℝ] C)
      (S : C →L[ℝ] Y) (R : Y →L[ℝ] X) (rel : Submodule ℝ Par),
      ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
      (∀ y : Y, R y ∈ Q.kerᗮ) →
      (∀ a : C, a ≠ 0 → ∃ ξ ∈ rel, inner ℝ a (ell (B ξ)) ≠ 0) →
    ∃ (ξ : Fin c → Par) (J : C →L[ℝ] Par),
      (∀ j, ξ j ∈ rel ∧ ell (B (ξ j)) = EuclideanSpace.single j (1 : ℝ)) ∧
      (∀ p : C, J p = ∑ j : Fin c, p j • ξ j) ∧
      J.range ≤ rel ∧ (ell.comp B).comp J = ContinuousLinearMap.id ℝ C ∧
      let W := Q.kerᗮ;
      ∃ T : (W × C) ≃L[ℝ] Y,
        (∀ x : W × C, T x = Q (x.1 : X) + B (J x.2)) ∧
        (∀ y : Y, ((T.symm y).1 : X) = R (y - B (J (ell y))) ∧ (T.symm y).2 = ell y)

def original_gauge_fixed_asd_equation_has_its_exact_local_finite_obstruction_graphExpected : Prop :=
    ∀ (X : Type u) (Y : Type v) (Par : Type w)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c);
    ∀ (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y)
      (ell : Y →L[ℝ] C) (S : C →L[ℝ] Y) (R : Y →L[ℝ] X),
      Q.IsFredholm → ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
      (∀ y : Y, R y ∈ Q.kerᗮ) →
    ∀ (F : Par × X → Y) (O : Set (Par × X)),
      IsOpen O → (0,0) ∈ O → ContDiffOn ℝ ∞ F O → F (0,0) = 0 →
      HasFDerivAt F
        (B.comp (ContinuousLinearMap.fst ℝ Par X) + Q.comp (ContinuousLinearMap.snd ℝ Par X)) (0,0) →
    let K := Q.ker;
    let W := Q.kerᗮ;
    let pr := ContinuousLinearMap.id ℝ Y - S.comp ell;
    let eval := fun (z : (Par × K) × W) => (z.1.1,(z.1.2 : X) + (z.2 : X));
    FiniteDimensional ℝ K ∧
    ∃ (U : Set (Par × K)) (V : Set W) (σ : Par × K → W),
      IsOpen U ∧ IsOpen V ∧ (0,0) ∈ U ∧ 0 ∈ V ∧ MapsTo σ U V ∧ σ (0,0) = 0 ∧
      ContDiffOn ℝ ∞ σ U ∧
      (∀ p ∈ U, ∀ v ∈ V, eval (p,v) ∈ O ∧
        (pr (F (eval (p,v))) = 0 ↔ v = σ p)) ∧
      (∃ Dσ : (Par × K) →L[ℝ] W,
        HasFDerivAt σ Dσ (0,0) ∧ ∀ p : Par × K, (Dσ p : X) = -R (B p.1)) ∧
      let h := fun p : Par × K => ell (F (eval (p,σ p)));
      ContDiffOn ℝ ∞ h U ∧
      HasFDerivAt h (ell.comp (B.comp (ContinuousLinearMap.fst ℝ Par K))) (0,0) ∧
      (∀ p ∈ U,
        Function.Surjective (fderiv ℝ (fun x : X => F (p.1,x)) ((p.2 : X) + (σ p : X))) ↔
        Function.Surjective (fderiv ℝ (fun k : K => h (p.1,k)) p.2)) ∧
      ∃ G : {p : Par × K // p ∈ U ∧ h p = 0} ≃ₜ
          {z : (Par × K) × W // z.1 ∈ U ∧ z.2 ∈ V ∧ F (eval z) = 0},
        ∀ p : {p : Par × K // p ∈ U ∧ h p = 0}, (G p).val = (p.val,σ p.val)

def original_relative_finite_parameter_graph_preserves_regular_value_detectionExpected : Prop :=
    ∀ (Par : Type u) (K : Type v)
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
      (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c);
    let A0 := Par × K;
    let jC := ContinuousLinearMap.inr ℝ A0 C;
    let jA := ContinuousLinearMap.inl ℝ A0 C;
    let jK := ContinuousLinearMap.inr ℝ Par K;
    ∀ (g : A0 × C → C) (O : Set (A0 × C)) (D : (A0 × C) →L[ℝ] C),
      IsOpen O → ((0,0),0) ∈ O → ContDiffOn ℝ ∞ g O → g ((0,0),0) = 0 →
      HasFDerivAt g D ((0,0),0) → D.comp jC = ContinuousLinearMap.id ℝ C →
    ∃ (U : Set A0) (V : Set C) (h : A0 → C),
      IsOpen U ∧ IsOpen V ∧ (0,0) ∈ U ∧ 0 ∈ V ∧ h (0,0) = 0 ∧ MapsTo h U V ∧
      ContDiffOn ℝ ∞ h U ∧
      (∀ p ∈ U, ∀ q ∈ V, (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = h p)) ∧
      ∀ p ∈ U, ∃ A : C ≃L[ℝ] C,
        A.toContinuousLinearMap = (fderiv ℝ g (p,h p)).comp jC ∧
        (fderiv ℝ h p).comp jK =
          -(A.symm.toContinuousLinearMap.comp ((fderiv ℝ g (p,h p)).comp (jA.comp jK))) ∧
        (Function.Surjective ((fderiv ℝ h p).comp jK) ↔
          Function.Surjective ((fderiv ℝ g (p,h p)).comp (jA.comp jK)))



private theorem normal_injective {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →L[ℝ] Y) : Injective (Q.domRestrict Q.kerᗮ) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hk : (x : X) - y ∈ Q.ker := by
    change Q ((x : X) - y) = 0
    rw [map_sub, show Q (x : X) = Q (y : X) from h, sub_self]
  exact (Q.ker.mem_orthogonal _).mp (Q.kerᗮ.sub_mem x.property y.property) _ hk

run_cmd Lean.logInfo "AGY24 FINITE_DIRECTIONS_BEGIN"

theorem original_relative_asd_directions_supply_the_exact_finite_universal_inverse :
    original_relative_asd_directions_supply_the_exact_finite_universal_inverseExpected.{u,v,w} := by
  intro X Y Par _ _ _ _ _ _ _ _ _ c C Q B ell S R rel heQ heS hQR hR hsep
  classical
  let L : rel →L[ℝ] C := (ell.comp B).comp rel.subtypeL
  have htop : L.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro a ha
    by_contra hn
    obtain ⟨x, hx, hne⟩ := hsep a hn
    exact hne ((L.range.mem_orthogonal' a).mp ha _ ⟨⟨x,hx⟩, rfl⟩)
  obtain ⟨s, hs⟩ := L.toLinearMap.exists_rightInverse_of_surjective htop
  let J : C →L[ℝ] Par := rel.subtypeL.comp s.toContinuousLinearMap
  have hj (a : C) : ell (B (J a)) = a := LinearMap.congr_fun hs a
  let ξ : Fin c → Par := fun j => J (EuclideanSpace.single j 1)
  have hsum (p : C) : J p = ∑ j : Fin c, p j • ξ j := by
    have hh := congrArg J ((EuclideanSpace.basisFun (Fin c) ℝ).sum_repr p)
    simpa [map_sum, map_smul, EuclideanSpace.basisFun_apply, ξ] using hh.symm
  let W := Q.kerᗮ
  let T : (W × C) →L[ℝ] Y :=
    (Q.comp W.subtypeL).comp (ContinuousLinearMap.fst ℝ W C) +
      (B.comp J).comp (ContinuousLinearMap.snd ℝ W C)
  have ht (x : W × C) : T x = Q (x.1 : X) + B (J x.2) := rfl
  have het (x : W × C) : ell (T x) = x.2 := by
    rw [ht, map_add, show ell (Q (x.1 : X)) = 0 from DFunLike.congr_fun heQ _, hj, zero_add]
  have hinj : Injective T := by
    intro x y h
    have hc : x.2 = y.2 := (het x).symm.trans ((congrArg ell h).trans (het y))
    apply Prod.ext _ hc
    apply normal_injective Q
    have hh : Q (x.1 : X) + B (J x.2) = Q (y.1 : X) + B (J y.2) := h
    rw [hc] at hh
    exact add_right_cancel hh
  let inv : Y → W × C := fun y => (⟨R (y-B (J (ell y))), hR _⟩, ell y)
  have hright (y : Y) : T (inv y) = y := by
    rw [ht]
    change Q (R (y-B (J (ell y)))) + B (J (ell y)) = y
    have hh := DFunLike.congr_fun hQR (y-B (J (ell y)))
    change Q (R (y-B (J (ell y)))) = (y-B (J (ell y))) - S (ell (y-B (J (ell y)))) at hh
    rw [show ell (y-B (J (ell y))) = 0 by rw [map_sub, hj, sub_self], map_zero, sub_zero] at hh
    rw [hh, sub_add_cancel]
  let e := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (fun y => ⟨inv y, hright y⟩))
  refine ⟨ξ, J, ?_, hsum, ?_, ?_, e, ht, ?_⟩
  · intro j
    exact ⟨(s _).property, hj _⟩
  · rintro x ⟨a,rfl⟩
    exact (s a).property
  · apply ContinuousLinearMap.ext
    intro a
    exact hj a
  · intro y
    have hh : e.symm y = inv y := e.injective ((e.apply_symm_apply y).trans (hright y).symm)
    rw [hh]
    exact ⟨rfl,rfl⟩

run_cmd Lean.logInfo "AGY24 FINITE_DIRECTIONS_END"


/- A single graph, with smoothness and its derivative on the entire chosen open set. -/
private theorem smooth_implicit_graph {A Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (g : A × Z → Z) (O : Set (A × Z)) (hO : IsOpen O) (h0 : (0,0) ∈ O)
    (hg : ContDiffOn ℝ ∞ g O) (hg0 : g (0,0) = 0)
    (hi : ((fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible) :
    ∃ (U : Set A) (V : Set Z) (ψ : A → Z),
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ ψ 0 = 0 ∧ MapsTo ψ U V ∧
      ContDiffOn ℝ ∞ ψ U ∧
      (∀ p ∈ U, ∀ q ∈ V, (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = ψ p)) ∧
      ∀ p ∈ U,
        ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible ∧
        HasFDerivAt ψ
          (-(((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).inverse.comp
             ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inl ℝ A Z)))) p := by
  classical
  have hbase : ContDiffAt ℝ ∞ g (0,0) := hg.contDiffAt (hO.mem_nhds h0)
  let ψ := hbase.implicitFunction (by simp) hi
  have hp0 : ψ 0 = 0 := hbase.implicitFunction_apply_self (by simp) hi
  have hpc : ContinuousAt ψ 0 := (hbase.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have hpe : ∀ᶠ z in 𝓝 ((0:A),(0:Z)), g z = 0 ↔ z.2 = ψ z.1 := by
    filter_upwards [hbase.eventually_apply_eq_iff_implicitFunction (by simp) hi] with z hz
    simpa only [hg0, eq_comm] using hz
  have hcont : ContinuousAt (fun z : A × Z =>
      (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ A Z)) (0,0) := by
    have := hbase.continuousAt_fderiv (by simp)
    fun_prop
  have hei := hcont.tendsto.eventually hi.eventually_nhds
  have hall : {z : A × Z | z ∈ O ∧ (g z = 0 ↔ z.2 = ψ z.1) ∧
      ((fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ A Z)).IsInvertible} ∈ 𝓝 (0,0) := by
    filter_upwards [hO.mem_nhds h0, hpe, hei] with z hz he hi
    exact ⟨hz,he,hi⟩
  obtain ⟨U₀,V,hU₀,h0U₀,hV,h0V,hrect⟩ := mem_nhds_prod_iff'.mp hall
  have hsmall : U₀ ∩ ψ ⁻¹' V ∈ 𝓝 (0:A) :=
    inter_mem (hU₀.mem_nhds h0U₀) (hpc.tendsto (by simpa [hp0] using hV.mem_nhds h0V))
  obtain ⟨U,hsub,hU,h0U⟩ := mem_nhds_iff.mp hsmall
  have hmap : MapsTo ψ U V := fun p hp => (hsub hp).2
  have hgraph (p : A) (hp : p ∈ U) (q : Z) (hq : q ∈ V) :
      (p,q) ∈ O ∧ (g (p,q) = 0 ↔ q = ψ p) :=
    (hrect (show (p,q) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hq⟩)).imp_right And.left
  have hlocal (p : A) (hp : p ∈ U) :
      ContDiffAt ℝ ∞ ψ p ∧
      HasFDerivAt ψ
        (-(((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inr ℝ A Z)).inverse.comp
          ((fderiv ℝ g (p,ψ p)).comp (ContinuousLinearMap.inl ℝ A Z)))) p := by
    have hpt := hgraph p hp (ψ p) (hmap hp)
    have hz : g (p,ψ p) = 0 := hpt.2.mpr rfl
    have hc : ContDiffAt ℝ ∞ g (p,ψ p) := hg.contDiffAt (hO.mem_nhds hpt.1)
    have hj := (hrect (show (p,ψ p) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hmap hp⟩)).2.2
    let τ := hc.implicitFunction (by simp) hj
    have ht : τ p = ψ p := hc.implicitFunction_apply_self (by simp) hj
    have htc : ContinuousAt τ p := (hc.contDiffAt_implicitFunction (by simp) hj).continuousAt
    have hτV : ∀ᶠ a in 𝓝 p, τ a ∈ V := htc.tendsto (by simpa [ht] using hV.mem_nhds (hmap hp))
    have heq : ψ =ᶠ[𝓝 p] τ := by
      filter_upwards [hU.mem_nhds hp, hτV,
        hc.eventually_apply_implicitFunction (by simp) hj] with a ha hta hga
      exact ((hgraph a ha (τ a) hta).2.mp (hga.trans hz)).symm
    exact ⟨(hc.contDiffAt_implicitFunction (by simp) hj).congr_of_eventuallyEq heq,
      (hc.hasStrictFDerivAt_implicitFunction (by simp) hj).hasFDerivAt.congr_of_eventuallyEq heq⟩
  refine ⟨U,V,ψ,hU,hV,h0U,h0V,hp0,hmap,?_,hgraph,?_⟩
  · intro p hp
    exact (hlocal p hp).1.contDiffWithinAt
  · intro p hp
    exact ⟨(hrect (show (p,ψ p) ∈ U₀ ×ˢ V from ⟨(hsub hp).1,hmap hp⟩)).2.2, (hlocal p hp).2⟩



run_cmd Lean.logInfo "AGY24 PARAMETER_GRAPH_BEGIN"

theorem original_relative_finite_parameter_graph_preserves_regular_value_detection :
    original_relative_finite_parameter_graph_preserves_regular_value_detectionExpected.{u,v} := by
  intro Par K _ _ _ _ _ _ _ c C A0 jC jA jK g O D hO h0 hg hg0 hD hi
  have hinv : ((fderiv ℝ g (0,0)).comp jC).IsInvertible := by
    change ((fderiv ℝ g ((0,0),0)).comp jC).IsInvertible
    rw [hD.fderiv, hi]
    exact ⟨ContinuousLinearEquiv.refl ℝ C, rfl⟩
  obtain ⟨U,V,h,hU,hV,h0U,h0V,hh0,hmap,hsm,hgraph,hder⟩ :=
    smooth_implicit_graph g O hO h0 hg hg0 hinv
  refine ⟨U,V,h,hU,hV,h0U,h0V,hh0,hmap,hsm,hgraph,?_⟩
  intro p hp
  obtain ⟨hinv,hd⟩ := hder p hp
  obtain ⟨A,hA⟩ := hinv
  have hf : (fderiv ℝ h p).comp jK =
      -(A.symm.toContinuousLinearMap.comp ((fderiv ℝ g (p,h p)).comp (jA.comp jK))) := by
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, ← hA,
      ContinuousLinearMap.inverse_equiv]
    rfl
  refine ⟨A,hA,hf,?_⟩
  let H := (fderiv ℝ h p).comp jK
  let M := (fderiv ℝ g (p,h p)).comp (jA.comp jK)
  have hv (x : K) : H x = -A.symm (M x) := DFunLike.congr_fun hf x
  constructor
  · intro hs y
    obtain ⟨x,hx⟩ := hs (-A.symm y)
    refine ⟨x,?_⟩
    have hh : -A.symm (M x) = -A.symm y := (hv x).symm.trans hx
    exact A.symm.injective (neg_injective hh)
  · intro hs y
    obtain ⟨x,hx⟩ := hs (-A y)
    refine ⟨x,?_⟩
    rw [hv, hx, map_neg, neg_neg, A.symm_apply_apply]

run_cmd Lean.logInfo "AGY24 PARAMETER_GRAPH_END"


private theorem schur_surjective {X Y K W C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (iK : K →L[ℝ] X) (iW : W →L[ℝ] X)
    (r : Y →L[ℝ] W) (ell : Y →L[ℝ] C) (S : C →L[ℝ] Y)
    (hdec : ∀ x : X, ∃ k w, x = iK k + iW w)
    (hjoint : ∀ y, r y = 0 → ell y = 0 → y = 0)
    (hrS : ∀ a, r (S a) = 0) (heS : ∀ a, ell (S a) = a)
    (D : X →L[ℝ] Y) (a : W ≃L[ℝ] W) (d : K →L[ℝ] W)
    (ha : ∀ w, a w = r (D (iW w)))
    (hd : ∀ k, r (D (iK k + iW (d k))) = 0) :
    Surjective D ↔ Surjective (fun k => ell (D (iK k + iW (d k)))) := by
  constructor
  · intro hs z
    obtain ⟨x,hx⟩ := hs (S z)
    obtain ⟨k,w,hxdec⟩ := hdec x
    have hww : w = d k := by
      apply a.injective
      have h1 : r (D (iK k)) + a w = 0 := by
        rw [ha, ← map_add, ← map_add, ← hxdec, hx, hrS]
      have h2 : r (D (iK k)) + a (d k) = 0 := by
        simpa only [map_add, ha] using hd k
      exact add_left_cancel (h1.trans h2.symm)
    refine ⟨k,?_⟩
    change ell (D (iK k + iW (d k))) = z
    rw [← hww, ← hxdec, hx, heS]
  · intro hs y
    let w := a.symm (r y)
    let z := y - D (iW w)
    have hrz : r z = 0 := by simp only [z,map_sub, ← ha, w, a.apply_symm_apply,sub_self]
    obtain ⟨k,hk⟩ := hs (ell z)
    change ell (D (iK k + iW (d k))) = ell z at hk
    have hdz : D (iK k + iW (d k)) = z := by
      apply sub_eq_zero.mp
      apply hjoint
      · rw [map_sub, hd, hrz, sub_self]
      · rw [map_sub, hk, sub_self]
    refine ⟨iK k + iW (d k) + iW w, ?_⟩
    rw [map_add, hdz]
    exact sub_add_cancel _ _



run_cmd Lean.logInfo "AGY24 OBSTRUCTION_GRAPH_BEGIN"

theorem original_gauge_fixed_asd_equation_has_its_exact_local_finite_obstruction_graph :
    original_gauge_fixed_asd_equation_has_its_exact_local_finite_obstruction_graphExpected.{u,v,w} := by
  intro X Y Par _ _ _ _ _ _ _ _ _ c C Q B ell S R hQ heQ heS hQR hR F O hO h0 hF hF0 hDF K W pr eval
  classical
  let : CompleteSpace K := Q.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace W := Q.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let : FiniteDimensional ℝ K := hQ.finite_ker
  have heq (x : X) : ell (Q x) = 0 := DFunLike.congr_fun heQ x
  have hes (a : C) : ell (S a) = a := DFunLike.congr_fun heS a
  have hqr (y : Y) : Q (R y) = y-S (ell y) := DFunLike.congr_fun hQR y
  let r : Y →L[ℝ] W := R.codRestrict W hR
  have hrq (w : W) : r (Q (w : X)) = w := by
    apply normal_injective Q
    change Q (R (Q (w : X))) = Q (w : X)
    rw [hqr,heq,map_zero,sub_zero]
  have hrs (a : C) : r (S a) = 0 := by
    apply normal_injective Q
    change Q (R (S a)) = Q 0
    rw [hqr, hes, sub_self, map_zero]
  have hjoint (y : Y) (hr : r y = 0) (he : ell y = 0) : y = 0 := by
    have hh := hqr y
    have hz : R y = 0 := congrArg Subtype.val hr
    simpa [hz,he] using hh.symm
  let E : ((Par × K) × W) →L[ℝ] Par × X :=
    ((ContinuousLinearMap.fst ℝ Par K).comp (ContinuousLinearMap.fst ℝ (Par × K) W)).prod
      (((K.subtypeL.comp (ContinuousLinearMap.snd ℝ Par K)).comp (ContinuousLinearMap.fst ℝ (Par × K) W)) +
        W.subtypeL.comp (ContinuousLinearMap.snd ℝ (Par × K) W))
  have hE (z : (Par × K) × W) : E z = eval z := rfl
  let Ω := E ⁻¹' O
  have hΩ : IsOpen Ω := hO.preimage E.continuous
  have h0Ω : (0,0) ∈ Ω := by simpa [Ω,E] using h0
  let g : (Par × K) × W → W := fun z => r (F (E z))
  have hg : ContDiffOn ℝ ∞ g Ω :=
    r.contDiff.comp_contDiffOn (hF.comp E.contDiff.contDiffOn (fun _ hz => hz))
  have hg0 : g (0,0) = 0 := by simp [g,E,hF0]
  let DF := B.comp (ContinuousLinearMap.fst ℝ Par X) + Q.comp (ContinuousLinearMap.snd ℝ Par X)
  have hDg : HasFDerivAt g (r.comp (DF.comp E)) (0,0) := by
    have hh : HasFDerivAt F DF (E (0,0)) := by simpa [E] using hDF
    exact r.hasFDerivAt.comp _ (hh.comp (0,0) E.hasFDerivAt)
  have hpg : ((fderiv ℝ g (0,0)).comp (ContinuousLinearMap.inr ℝ (Par × K) W)) =
      ContinuousLinearMap.id ℝ W := by
    rw [hDg.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change r (B 0 + Q (0+(w:X))) = w
    simpa using hrq w
  obtain ⟨U,V,σ,hU,hV,h0U,h0V,hσ0,hmap,hσ,hgraph,hder⟩ :=
    smooth_implicit_graph g Ω hΩ h0Ω hg hg0 (by rw [hpg]; exact ⟨ContinuousLinearEquiv.refl ℝ W,rfl⟩)
  have hgpr (z : (Par × K) × W) : g z = 0 ↔ pr (F (eval z)) = 0 := by
    change r (F (E z)) = 0 ↔ (F (E z))-S (ell (F (E z))) = 0
    rw [← hqr]
    constructor
    · intro hh
      have hv := congrArg Subtype.val hh
      change R (F (E z)) = 0 at hv
      rw [hv,map_zero]
    · intro hh
      apply normal_injective Q
      exact hh.trans (Q.map_zero).symm
  have hDσ0 : HasFDerivAt σ
      (-(r.comp B).comp (ContinuousLinearMap.fst ℝ Par K)) (0,0) := by
    have hh := (hder (0,0) h0U).2
    have hσ00 : σ ((0:Par),(0:K)) = 0 := hσ0
    have hpg' : ((fderiv ℝ g (((0:Par),(0:K)),0)).comp (ContinuousLinearMap.inr ℝ (Par × K) W)) = ContinuousLinearMap.id ℝ W := hpg
    rw [hσ00,hpg',ContinuousLinearMap.inverse_id] at hh
    have hg00 : fderiv ℝ g (((0:Par),(0:K)),(0:W)) = r.comp (DF.comp E) := hDg.fderiv
    rw [hg00] at hh
    convert hh using 1
    apply ContinuousLinearMap.ext
    intro p
    change -r (B p.1) = -r (B p.1 + Q ((p.2:X)+0))
    have hk : Q (p.2:X) = 0 := p.2.property
    simp [hk]
  let evσ : Par × K → Par × X := fun p => E (p,σ p)
  have hevσ : ContDiffOn ℝ ∞ evσ U := E.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hσ)
  have hinto : MapsTo evσ U O := fun p hp => (hgraph p hp (σ p) (hmap hp)).1
  let h : Par × K → C := fun p => ell (F (eval (p,σ p)))
  have hsm : ContDiffOn ℝ ∞ h U := ell.contDiff.comp_contDiffOn (hF.comp hevσ hinto)
  have hDh : HasFDerivAt h (ell.comp (B.comp (ContinuousLinearMap.fst ℝ Par K))) (0,0) := by
    have hσpair := (hasFDerivAt_id (𝕜 := ℝ) (0 : Par × K)).prodMk hDσ0
    have hev0 : E ((0,0),σ (0,0)) = (0,0) := by
      change ((0:Par),(0:X) + (σ ((0:Par),(0:K)):X)) = (0,0)
      rw [show σ ((0:Par),(0:K)) = 0 from hσ0]
      simp
    have hdf : HasFDerivAt F DF (E ((0,0),σ (0,0))) := by rw [hev0]; exact hDF
    have hh := ell.hasFDerivAt.comp (0 : Par × K)
      (hdf.comp (0:Par × K) (E.hasFDerivAt.comp _ hσpair))
    convert hh using 1
    · funext p; rfl
    · apply ContinuousLinearMap.ext
      intro p
      change ell (B p.1) = ell (B p.1 + Q ((p.2:X) + _))
      rw [map_add,heq,add_zero]
  refine ⟨inferInstance,U,V,σ,hU,hV,h0U,h0V,hmap,hσ0,hσ,?_,?_,hsm,hDh,?_,?_⟩
  · intro p hp v hv
    exact ⟨(hgraph p hp v hv).1, (hgpr (p,v)).symm.trans (hgraph p hp v hv).2⟩
  · exact ⟨_,hDσ0,fun p => rfl⟩
  · intro p hp
    let x : X := (p.2 : X) + (σ p : X)
    let D : X →L[ℝ] Y := fderiv ℝ (fun x : X => F (p.1,x)) x
    have hFat : ContDiffAt ℝ ∞ F (p.1,x) := hF.contDiffAt (hO.mem_nhds (hinto hp))
    have hFD : HasFDerivAt F (fderiv ℝ F (p.1,x)) (p.1,x) := hFat.differentiableAt (by simp) |>.hasFDerivAt
    have hDx : D = (fderiv ℝ F (p.1,x)).comp (ContinuousLinearMap.inr ℝ Par X) := by
      have hh := (hFD.comp x ((hasFDerivAt_const p.1 x).prodMk (hasFDerivAt_id x))).fderiv
      simpa only [D,ContinuousLinearMap.inr,Function.comp_def] using hh
    let d : K →L[ℝ] W := (fderiv ℝ σ p).comp (ContinuousLinearMap.inr ℝ Par K)
    have hσD : HasFDerivAt σ (fderiv ℝ σ p) p :=
      (hσ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
    have hDgpt : fderiv ℝ g (p,σ p) = r.comp ((fderiv ℝ F (p.1,x)).comp E) :=
      by
        have hh : HasFDerivAt F (fderiv ℝ F (p.1,x)) (E (p,σ p)) := hFD
        exact (r.hasFDerivAt.comp _ (hh.comp (p,σ p) E.hasFDerivAt)).fderiv
    obtain ⟨ainv,hdσ⟩ := hder p hp
    obtain ⟨a,ha⟩ := ainv
    have ha' (w : W) : a w = r (D (w:X)) := by
      have hh := DFunLike.congr_fun ha w
      rw [hDgpt] at hh
      simpa [hDx,E] using hh
    have hd (k : K) : r (D ((k:X) + (d k:X))) = 0 := by
      have hform := congrArg (fun t : (Par × K) →L[ℝ] W => t ((0:Par),k)) hdσ.fderiv
      rw [hσD.fderiv, ← ha, ContinuousLinearMap.inverse_equiv] at hform
      have hh : d k = -a.symm (r (D (k:X))) := by
        simpa [d,hDgpt,hDx,E] using hform
      rw [map_add,map_add,← ha',hh,map_neg,a.apply_symm_apply,add_neg_cancel]
    have hH (k : K) :
        (fderiv ℝ (fun k : K => h (p.1,k)) p.2) k = ell (D ((k:X)+(d k:X))) := by
      have hhF : HasFDerivAt F (fderiv ℝ F (p.1,x)) (E (p,σ p)) := hFD
      have hh := ell.hasFDerivAt.comp p
        (hhF.comp p (E.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hσD)))
      have hh' : HasFDerivAt h _ p := hh
      have hhk := hh'.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      have hhk' := hhk.fderiv
      simp only [Function.comp_def, id_eq] at hhk'
      rw [hhk']
      simp [hDx,E,d]
    have hdec (x : X) : ∃ k : K, ∃ w : W, x = (k:X)+(w:X) := by
      refine ⟨K.orthogonalProjectionOnto x, ⟨x-K.starProjection x,K.sub_starProjection_mem_orthogonal x⟩,?_⟩
      change x = K.starProjection x + (x-K.starProjection x)
      abel
    exact (schur_surjective K.subtypeL W.subtypeL r ell S hdec hjoint hrs hes D a d ha' hd).trans
      (by apply Iff.of_eq; congr 1; funext k; exact (hH k).symm)
  · have hzero (p : Par × K) (hp : p ∈ U) :
        F (eval (p,σ p)) = 0 ↔ h p = 0 := by
      constructor
      · intro hh
        change ell (F (eval (p,σ p))) = 0
        rw [hh,map_zero]
      · intro hh
        apply hjoint
        · exact (hgraph p hp (σ p) (hmap hp)).2.mpr rfl
        · exact hh
    let G : {p : Par × K // p ∈ U ∧ h p = 0} ≃ₜ
        {z : (Par × K) × W // z.1 ∈ U ∧ z.2 ∈ V ∧ F (eval z) = 0} :=
      { toFun := fun p => ⟨(p.val,σ p.val),p.property.1,hmap p.property.1,(hzero p p.property.1).mpr p.property.2⟩
        invFun := fun z => ⟨z.val.1,z.property.1,by
          have hw : z.val.2 = σ z.val.1 := (hgraph z.val.1 z.property.1 z.val.2 z.property.2.1).2.mp (by
            change r (F (eval z.val)) = 0
            rw [z.property.2.2,map_zero])
          apply (hzero z.val.1 z.property.1).mp
          simpa only [← hw] using z.property.2.2⟩
        left_inv := by intro p; rfl
        right_inv := by
          intro z
          apply Subtype.ext
          change (z.val.1,σ z.val.1) = z.val
          apply Prod.ext
          · rfl
          · exact ((hgraph z.val.1 z.property.1 z.val.2 z.property.2.1).2.mp (by
              change r (F (eval z.val)) = 0
              rw [z.property.2.2,map_zero])).symm
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.prodMk (hσ.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property.1))
        continuous_invFun := by fun_prop }
    exact ⟨G,fun p => rfl⟩

run_cmd Lean.logInfo "AGY24 OBSTRUCTION_GRAPH_END"
run_cmd Lean.logInfo "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeNonlinearObstructionReduction

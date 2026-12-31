import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Filter TopologicalSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
open private openOriginalQuot from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
open private localOriginalQuot from KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeActionGivesItsLocalQuotientTopology
open scoped _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay
universe u v

private theorem unitSquareClass {a b : ℂ} (he : ‖a‖₊ = ‖b‖₊) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 * a = b := by
  have hn : ‖a‖ = ‖b‖ := congrArg (fun x : NNReal => (x : ℝ)) he
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.mp (hn.symm.trans (by rw [ha,norm_zero]))
    exact ⟨1, norm_one, by rw [ha, hb, mul_zero]⟩
  let z := b / a
  have hz : ‖z‖ = 1 := by
    rw [show z = b / a from rfl, norm_div, ← hn]
    exact div_self (norm_ne_zero_iff.mpr ha)
  let θ := z.arg / 2
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  have hθ : θ + θ = z.arg := add_halves _
  have hez : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  rw [pow_two, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hθ, hez]
  exact div_mul_cancel₀ b ha

private theorem squareKeepsRadius {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    ‖w ^ 2 * z‖₊ = ‖z‖₊ := by
  apply Subtype.ext
  change ‖w ^ 2 * z‖ = ‖z‖
  rw [norm_mul, norm_pow, hw, one_pow, one_mul]

private theorem positiveRadius (t : NNReal) : ‖((t : ℝ) : ℂ)‖₊ = t := by
  apply Subtype.ext
  change ‖((t : ℝ) : ℂ)‖ = (t : ℝ)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_of_nonneg t.property

private theorem quotientRadius
    {A M : Type*} [TopologicalSpace A] [TopologicalSpace M] (m₀ : M)
    (ε : NNReal) (f : A → M) (p : A → NNReal)
    (j : ↥(Iio ε) → A)
    (hf : Continuous f) (hp : Continuous p) (hj : Continuous j)
    (hb : ∀ a, p a < ε) (hinv : ∀ t, p (j t) = t.val)
    (W : Set M) (ho : IsOpen W)
    (e : ↥W ≃ₜ Quot (fun a b : A => p a = p b))
    (h : ∀ a, ∃ hfa : f a ∈ W,
      e ⟨f a,hfa⟩ = Quot.mk (fun a b : A => p a = p b) a) :
    ∃ r : OpenPartialHomeomorph M NNReal,
      r.source = Set.range f ∧ r.target = Iio ε ∧
      (∀ a, r (f a) = p a) ∧
      (∀ t : ↥(Iio ε), r.symm t.val = f (j t)) := by
  classical
  let E := fun a b : A => p a = p b
  let lift : Quot E → NNReal := Quot.lift p (fun _ _ he => he)
  have clift : Continuous lift := isQuotientMap_quot_mk.continuous_iff.mpr hp
  let F : M → NNReal := fun m => if hm : m ∈ W then lift (e ⟨m,hm⟩) else 0
  let G : NNReal → M := fun t => if ht : t < ε then f (j ⟨t,ht⟩) else m₀
  have hF (a) : F (f a) = p a := by
    obtain ⟨hfa,he⟩ := h a
    exact (show F (f a) = lift (e ⟨f a,hfa⟩) from dif_pos hfa).trans (congrArg lift he)
  have hG (t : ↥(Iio ε)) : G t.val = f (j t) :=
    dif_pos (show t.val < ε from t.property)
  have cover (m) (hm : m ∈ W) : ∃ a, f a = m := by
    obtain ⟨a,ha⟩ := Quot.exists_rep (e ⟨m,hm⟩)
    obtain ⟨hfa,he⟩ := h a
    exact ⟨a, congrArg Subtype.val (e.injective (he.trans ha))⟩
  have uniq (a b) (hab : p a = p b) : f a = f b := by
    obtain ⟨ha,ea⟩ := h a
    obtain ⟨hb',eb⟩ := h b
    exact congrArg Subtype.val (e.injective (ea.trans ((show Quot.mk E a = Quot.mk E b from Quot.sound hab).trans eb.symm)))
  have hFc : ContinuousOn F W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcomp : Continuous (fun v : ↥W => lift (e v)) := clift.comp e.continuous
    exact hcomp.congr fun v => (dif_pos v.property : F v.val = lift (e v)).symm
  have hGc : ContinuousOn G (Iio ε) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hf.comp hj).congr fun t => (hG t).symm
  have hlef (m) (hm : m ∈ W) : G (F m) = m := by
    obtain ⟨a, rfl⟩ := cover m hm
    rw [hF, show G (p a) = f (j ⟨p a,hb a⟩) from hG ⟨p a,hb a⟩]
    exact uniq _ a (hinv _)
  have hrig (t) (ht : t ∈ Iio ε) : F (G t) = t := by
    rw [show G t = f (j ⟨t,ht⟩) from hG ⟨t,ht⟩, hF]
    exact hinv ⟨t,ht⟩
  let r : OpenPartialHomeomorph M NNReal :=
    { toFun := F, invFun := G, source := W, target := Iio ε
      map_source' := by
        intro m hm
        obtain ⟨a,rfl⟩ := cover m hm
        rw [hF]
        exact hb a
      map_target' := by
        intro t ht
        rw [show G t = f (j ⟨t,ht⟩) from hG ⟨t,ht⟩]
        exact (h (j ⟨t,ht⟩)).choose
      left_inv' := hlef
      right_inv' := hrig
      open_source := ho
      open_target := isOpen_Iio
      continuousOn_toFun := hFc
      continuousOn_invFun := hGc }
  refine ⟨r, ?_, rfl, hF, hG⟩
  change W = Set.range f
  exact Set.Subset.antisymm (fun m hm => cover m hm)
    (by rintro _ ⟨a,rfl⟩; exact (h a).choose)

private theorem tendsAtRay {Y M : Type*} [TopologicalSpace M]
    (q : Y → M) (base : Y) (r : OpenPartialHomeomorph M NNReal)
    (hb : q base ∈ r.source) (hr : r (q base) = 0) (y : ℕ → Y) :
    Tendsto (q ∘ y) atTop (nhds (q base)) ↔
      (∀ᶠ n in atTop, q (y n) ∈ r.source) ∧
      Tendsto (r ∘ q ∘ y) atTop (nhds 0) := by
  constructor
  · intro ht
    refine ⟨ht.eventually (r.open_source.mem_nhds hb), ?_⟩
    rw [← hr]
    exact (r.continuousAt hb).tendsto.comp ht
  · rintro ⟨he,ht⟩
    rw [← hr] at ht
    have hv := (r.symm.continuousAt (r.map_source hb)).tendsto.comp ht
    rw [r.left_inv hb] at hv
    exact hv.congr' (he.mono fun _ hm => r.left_inv hm)

private theorem openRestrictedOriginal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (adm : ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd)
    (he : Equivalence S.Equivalent) (X : Set S.Configuration)
    (hsat : ∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) :
    IsOpenMap (Quot.mk (fun a b : ↥X => S.Equivalent a.val b.val)) := by
  obtain ⟨_,act,_,_,hAct,_,hCont,_⟩ :=
    @the_same_original_weak_gauge_action_is_affine_and_gives_its_local_quotient.{u,0}
      K disk ν omega S hGeom adm
  have hr : Equivalence (fun a b : ↥X => S.Equivalent a.val b.val) :=
    ⟨fun x => he.refl x.val, fun h => he.symm h, fun h₁ h₂ => he.trans h₁ h₂⟩
  apply openOriginalQuot hr
  intro a b hab
  obtain ⟨u,hu⟩ := hab
  have hh (c : ↥X) : S.Equivalent c.val (act u c.val) :=
    ⟨u, (hAct u c.val (act u c.val)).mpr rfl⟩
  let f : ↥X → ↥X := fun c => ⟨act u c.val, hsat _ c.property _ (hh c)⟩
  exact ⟨f, ((hCont u).comp continuous_subtype_val).subtype_mk _,
    Subtype.ext ((hAct u a.val b.val).mp hu), hh⟩

theorem the_same_original_weight_two_disk_supplies_its_full_gauge_quotient_ray :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ASDWeightedGauge.OriginalActionGoal S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd →
    Equivalence S.Equivalent →
    ∀ (X : Set S.Configuration),
    (∀ a ∈ X, ∀ b, S.Equivalent a b → b ∈ X) →
    let R := fun a b : ↥X => S.Equivalent a.val b.val
    let q : ↥X → Quot R := Quot.mk R
    let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1)
    let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas S.metricData.metric
      S.measure S.order S.reference S.nativeEnd
    ∀ (base : ↥X) (Ah : Type v) [NormedAddCommGroup Ah] [NormedSpace ℝ Ah]
    (incl : Ah → S.Configuration) (Coulomb : Ah → Prop) (U : Set Ah) (ret : Ah → Ah),
    Continuous incl → incl 0 = base.val → (0 : Ah) ∈ U →
    ContinuousOn ret U → MapsTo ret U U →
    (∀ a ∈ U, incl a ∈ X → Coulomb (ret a) ∧ incl (ret a) ∈ X ∧
      S.Equivalent (incl a) (incl (ret a)) ∧ (Coulomb a → ret a = a)) →
    (∀ a ∈ U, ∀ (ha : incl a ∈ X) (d : ℝ), 0 < d →
      ∃ N : Set ↥X, IsOpen N ∧ (⟨incl a,ha⟩ : ↥X) ∈ N ∧
        ∀ b ∈ N, ∃ c : Ah, c ∈ U ∧ ‖c-a‖ < d ∧ incl c ∈ X ∧ S.Equivalent b.val (incl c)) →
    let Slice := {a : Ah // a ∈ U ∧ Coulomb a ∧ incl a ∈ X}
    let point : Slice → ↥X := fun a => ⟨incl a.val,a.property.2.2⟩
    ∀ (ε : NNReal), 0 < ε →
    let D := {z : ℂ | ‖z‖₊ < ε}
    ∀ (κ : Ah →L[ℝ] ℂ) (ξ : ℂ → Ah) (ρ : ℂ → Ah → Ah) (δ : ℂ → S.Gauge),
    ContinuousOn ξ D → ξ 0 = 0 →
    ∀ (hξ : ∀ k ∈ D, ξ k ∈ U ∧ Coulomb (ξ k) ∧ incl (ξ k) ∈ X),
    (∀ k ∈ D, κ (ξ k) = k) →
    (∀ a : Slice, κ a.val ∈ D ∧ ξ (κ a.val) = a.val) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ a : Slice, inter (δ w) (incl a.val) (incl (ρ w a.val))) →
    (∀ (a b : Slice) (g : S.Gauge), inter g (incl a.val) (incl b.val) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ g = δ w ∧ ρ w a.val = b.val) →
    (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1)) →
    ∃ r : OpenPartialHomeomorph (Quot R) NNReal,
      q base ∈ r.source ∧ r (q base) = 0 ∧ r.target = Iio ε ∧
      r.source = Set.range (q ∘ point) ∧
      (∀ a : Slice, r (q (point a)) = ‖κ a.val‖₊) ∧
      (∀ t : NNReal, t < ε → ∃ a : Slice,
        a.val = ξ ((t : ℝ) : ℂ) ∧ r.symm t = q (point a)) ∧
      (∀ a b : Slice, q (point a) = q (point b) ↔ ‖κ a.val‖₊ = ‖κ b.val‖₊) ∧
      (∀ a : Slice, S.Reducible (incl a.val) ↔ q (point a) = q base) ∧
      (∀ (a : Slice) (w : ℂ), ‖w‖ = 1 → κ a.val ≠ 0 →
        (inter (δ w) (incl a.val) (incl a.val) ↔ w = 1 ∨ w = -1)) ∧
      (∀ y : ℕ → ↥X, Tendsto (q ∘ y) atTop (nhds (q base)) ↔
        (∀ᶠ n in atTop, q (y n) ∈ r.source) ∧
        Tendsto (r ∘ q ∘ y) atTop (nhds 0)) := by
  classical
  intro K disk ν omega S hGeom adm he X hsat R q inter central base Ah _ _ incl Coulomb U ret
    hi hbase hU hr hm hfix hnear Slice point ε hε D κ ξ ρ δ hξc hξ0 hξ hk hrec hρ hint hfull hcen
  let rad : Slice → NNReal := fun a => ‖κ a.val‖₊
  let orb : Slice → Quot R := q ∘ point
  have eqClass (a b : Slice) : orb a = orb b ↔ S.Equivalent (incl a.val) (incl b.val) := by
    have hR : Equivalence R :=
      ⟨fun x => he.refl x.val, fun h => he.symm h, fun h₁ h₂ => he.trans h₁ h₂⟩
    change Quot.mk R (point a) = Quot.mk R (point b) ↔ R (point a) (point b)
    exact ⟨fun h => hR.eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩
  have ρa (a : Slice) (w : ℂ) (hw : ‖w‖ = 1) :
      ρ w a.val = ξ (w ^ 2 * κ a.val) :=
    (congrArg (ρ w) (hrec a).2.symm).trans (hρ w hw _ (hrec a).1)
  have κρ (a : Slice) (w : ℂ) (hw : ‖w‖ = 1) :
      κ (ρ w a.val) = w ^ 2 * κ a.val := by
    rw [ρa a w hw]
    apply hk
    change ‖w ^ 2 * κ a.val‖₊ < ε
    rw [squareKeepsRadius hw]
    exact (hrec a).1
  have orbit (a b : Slice) :
      S.Equivalent (incl a.val) (incl b.val) ↔ rad a = rad b := by
    constructor
    · rintro ⟨g,hg⟩
      obtain ⟨w,hw,_,ht⟩ := hfull a b g hg
      change ‖κ a.val‖₊ = ‖κ b.val‖₊
      rw [← ht, κρ a w hw, squareKeepsRadius hw]
    · intro h
      obtain ⟨w,hw,hwk⟩ := unitSquareClass (a := κ a.val) (b := κ b.val) h
      have ht : ρ w a.val = b.val := (ρa a w hw).trans ((congrArg ξ hwk).trans (hrec b).2)
      refine ⟨δ w, ?_⟩
      have hg := hint w hw a
      rw [ht] at hg
      exact hg
  have fixed (a : Slice) (g : S.Gauge) (hg : inter g (incl a.val) (incl a.val))
      (ha : κ a.val ≠ 0) : central g := by
    obtain ⟨w,hw,rfl,ht⟩ := hfull a a g hg
    apply (hcen w hw).mpr
    apply sq_eq_one_iff.mp
    apply mul_right_cancel₀ ha
    rw [one_mul, ← κρ a w hw, ht]
  have zeroD : (0 : ℂ) ∈ D := by
    change ‖(0 : ℂ)‖₊ < ε
    rw [nnnorm_zero]
    exact hε
  let at0 : Slice := ⟨ξ 0, hξ _ zeroD⟩
  have p0 : point at0 = base := Subtype.ext ((congrArg incl hξ0).trans hbase)
  have k0 : κ at0.val = 0 := hk _ zeroD
  have isZero (a : Slice) : orb a = q base ↔ κ a.val = 0 := by
    rw [← p0, show q (point at0) = orb at0 from rfl, eqClass, orbit]
    change ‖κ a.val‖₊ = ‖κ at0.val‖₊ ↔ _
    rw [k0, nnnorm_zero, nnnorm_eq_zero]
  have hred (a : Slice) : S.Reducible (incl a.val) ↔ orb a = q base := by
    rw [isZero]
    constructor
    · rintro ⟨g, hg, hne, hn⟩
      by_contra ha
      exact Or.elim (fixed a g hg ha) hne hn
    · intro ha
      have ha' : ρ Complex.I a.val = a.val :=
        (ρa a _ Complex.norm_I).trans ((congrArg ξ
          (show Complex.I ^ 2 * κ a.val = κ a.val by rw [ha,mul_zero])).trans (hrec a).2)
      have hnc : ¬ central (δ Complex.I) := by
        intro h
        rcases (hcen _ Complex.norm_I).mp h with hI | hI <;>
          have t := congrArg Complex.im hI <;> simp at t
      refine ⟨δ Complex.I, ?_, fun e => hnc (.inl e), fun e => hnc (.inr e)⟩
      have h := hint _ Complex.norm_I a
      rw [ha'] at h
      exact h
  have ho := openRestrictedOriginal S hGeom adm he X hsat
  obtain ⟨W,hw,_,e,hen⟩ :=
    localOriginalQuot (fun b : S.Configuration => b ∈ X) S.Equivalent he base incl Coulomb U ret
      (fun a b : Slice => rad a = rad b) ho hi hbase hU hr hm hfix hnear orbit
  have hrep (a : Slice) :
      ∃ hfa : orb a ∈ W, e ⟨orb a, hfa⟩ = Quot.mk (fun a b : Slice => rad a = rad b) a := by
    obtain ⟨hfa,b,hb,hb'⟩ := hen a.val a.property.1 a.property.2.2
    have heq : b = a := Subtype.ext
      (hb.trans ((hfix a.val a.property.1 a.property.2.2).2.2.2 a.property.2.1))
    exact ⟨hfa, hb'.trans (congrArg (Quot.mk (fun a b : Slice => rad a = rad b)) heq)⟩
  let realK : ↥(Iio ε) → ℂ := fun t => ((t.val : ℝ) : ℂ)
  have hrealK (t : ↥(Iio ε)) : realK t ∈ D := by
    change ‖((t.val : ℝ) : ℂ)‖₊ < ε
    rw [positiveRadius]
    exact t.property
  let ray : ↥(Iio ε) → Slice := fun t => ⟨ξ (realK t),hξ _ (hrealK t)⟩
  have hcr : Continuous realK :=
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_subtype_val)
  have hc : Continuous ray := (hξc.comp_continuous hcr hrealK).subtype_mk _
  have hrc (t) : rad (ray t) = t.val := by
    change ‖κ (ξ (realK t))‖₊ = t.val
    rw [hk _ (hrealK t)]
    exact positiveRadius t.val
  have hq : Continuous q := isQuotientMap_quot_mk.continuous
  have horb : Continuous orb :=
    hq.comp ((hi.comp continuous_subtype_val).subtype_mk _)
  have hrad : Continuous rad := (κ.continuous.comp continuous_subtype_val).nnnorm
  obtain ⟨r,src,tgt,rf,rg⟩ :=
    quotientRadius (q base) ε orb rad ray horb hrad hc (fun a => (hrec a).1) hrc W hw e hrep
  have hb : q base ∈ r.source := by
    rw [src]
    exact ⟨at0, congrArg q p0⟩
  have hr0 : r (q base) = 0 := by
    rw [← p0, show q (point at0) = orb at0 from rfl, rf]
    change ‖κ at0.val‖₊ = 0
    rw [k0,nnnorm_zero]
  refine ⟨r,hb,hr0,tgt,src,rf,?_,fun a b => (eqClass a b).trans (orbit a b),
    hred,?_,tendsAtRay q base r hb hr0⟩
  · intro t ht
    exact ⟨ray ⟨t,ht⟩,rfl,rg ⟨t,ht⟩⟩
  · intro a w hw ha
    refine ⟨fun h => (hcen w hw).mp (fixed a (δ w) h ha), ?_⟩
    intro hw'
    have hw2 := sq_eq_one_iff.mpr hw'
    have ht : ρ w a.val = a.val := by rw [ρa a w hw, hw2, one_mul]; exact (hrec a).2
    have h := hint w hw a
    rw [ht] at h
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalReducerWeightTwoSuppliesItsActualQuotientRay

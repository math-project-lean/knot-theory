import KnotHolonomy.ProofExecution20261113.OriginalAnAlmostEverywhereQuarterTurnOfOneQuadraticReadGivesEveryProjectedIdentity
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

universe u v w

/-- r can be the actual metric readout of the self-dual 2-form, with zero
    first slot. read is the full weighted target readout. No measurable
    choice of physically conjugated high-order values is needed. -/
private theorem read_graph.{v₁, v₂}
    {Y : Type v} {W : Type w} {Ω : Type v₁} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup W] [Module ℝ W]
    [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Type v₂) [∀ q, AddCommGroup (Z q)]
    [∀ q, Module ℝ (Z q)] (r : ∀ q, Z q →ₗ[ℝ] W) (hi : ∀ q, Function.Injective (r q))
    (read : Y → Ω → W)
    (h0 : ∀ᵐ q ∂μ, read 0 q = 0)
    (ha : ∀ x y, ∀ᵐ q ∂μ, read (x + y) q = read x q + read y q)
    (hs : ∀ (c : ℝ) y, ∀ᵐ q ∂μ, read (c • y) q = c • read y q)
    (hf : ∀ y, (∀ᵐ q ∂μ, read y q = 0) → y = 0)
    (H : ∀ q, Submodule ℝ (Z q × Z q))
    (hz : ∀ q b, (0,b) ∈ H q → b = 0) :
    ∃ R : Submodule ℝ (Y × Y), (∀ y, (0,y) ∈ R → y = 0) ∧
      ∀ x y, (x,y) ∈ R ↔ ∀ᵐ q ∂μ, ∃ a b,
        (a,b) ∈ H q ∧ r q a = read x q ∧ r q b = read y q := by
  let p := fun t : Y × Y => ∀ᵐ q ∂μ, ∃ a b,
    (a,b) ∈ H q ∧ r q a = read t.1 q ∧ r q b = read t.2 q
  have hp₀ : p 0 := by
    filter_upwards [h0] with q hq
    exact ⟨0,0,(H q).zero_mem, (map_zero (r q)).trans hq.symm, (map_zero (r q)).trans hq.symm⟩
  have hp₁ (s t : Y × Y) (hs' : p s) (ht' : p t) : p (s+t) := by
    filter_upwards [hs',ht',ha s.1 t.1,ha s.2 t.2] with q h₁ h₂ ha₁ ha₂
    obtain ⟨a,b,hab,h₃,h₄⟩ := h₁
    obtain ⟨c,d,hcd,h₅,h₆⟩ := h₂
    refine ⟨a+c,b+d,(H q).add_mem hab hcd,?_,?_⟩
    · rw [map_add,h₃,h₅]; exact ha₁.symm
    · rw [map_add,h₄,h₆]; exact ha₂.symm
  have hp₂ (c : ℝ) (t : Y × Y) (ht : p t) : p (c • t) := by
    filter_upwards [ht,hs c t.1,hs c t.2] with q h₁ hs₁ hs₂
    obtain ⟨a,b,hab,h₂,h₃⟩ := h₁
    refine ⟨c • a,c • b,(H q).smul_mem c hab,?_,?_⟩
    · rw [map_smul,h₂]; exact hs₁.symm
    · rw [map_smul,h₃]; exact hs₂.symm
  let R : Submodule ℝ (Y × Y) :=
    { carrier := {t | p t}
      zero_mem' := hp₀
      add_mem' := fun {s t} => hp₁ s t
      smul_mem' := fun c {t} => hp₂ c t }
  refine ⟨R,?_,fun _ _ => Iff.rfl⟩
  intro y h
  change p (0,y) at h
  apply hf
  filter_upwards [h,h0] with q h₁ h₂
  obtain ⟨a,b,hab,ha',hb'⟩ := h₁
  have ea : a = 0 := hi q (ha'.trans (h₂.trans (map_zero (r q)).symm))
  subst a
  exact hb'.symm.trans ((congrArg (r q) (hz q b hab)).trans (map_zero (r q)))

/-- The graph need only have unique outputs. No domain, range or boundedness hypothesis. -/
private theorem extend_graph {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    (R : Submodule ℝ (Y × Y)) (hz : ∀ y, (0,y) ∈ R → y = 0) :
    ∃ V : Y →ₗ[ℝ] Y, ∀ x y, (x,y) ∈ R → V x = y := by
  let p := (LinearMap.fst ℝ Y Y).comp R.subtype
  let q := (LinearMap.snd ℝ Y Y).comp R.subtype
  have hp : p.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro z h
    have h₁ : z.val.1 = 0 := h
    have h₂ : (z.val.1,z.val.2) ∈ R := z.property
    rw [h₁] at h₂
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (Prod.ext h₁ (hz _ h₂)))
  refine ⟨q.comp p.leftInverse, ?_⟩
  intro x y h
  exact congrArg q (LinearMap.leftInverse_apply_of_inj hp (⟨(x,y),h⟩ : R))

section
variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def residual (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (x : X) :=
  A x + (1 / 2 : ℝ) • B x x

private theorem chord (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (a d : X) (t : ℝ) :
    let f := residual A B
    (2 * t^2) • f (a + d) =
      (2 * t^2 - 2) • f a + (1 + t) • f (a + t • d) +
        (1 - t) • f (a + t • (-d)) := by
  intro f
  simp only [f, residual, map_add, map_neg, map_smul, _root_.add_apply,
    _root_.smul_apply, _root_.neg_apply]
  (module)

private theorem mixed (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (hsym : ∀ x z, B x z = B z x) (a p z : X) :
    let f := residual A B
    B p z = f (a+p+z) - f (a+p) - f (a+z) + f a := by
  intro f
  simp only [f, residual, map_add, _root_.add_apply, hsym z p]
  (module)

private theorem propagate (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (F : X → X) (U : X →ₗ[ℝ] X) (haff : ∀ x z, F (x+z) = F x + U z)
    (a : X) (V : Y →ₗ[ℝ] Y) :
    let f := residual A B
    (∀ᶠ x in 𝓝 a, V (f x) = f (F x)) → ∀ x, V (f x) = f (F x) := by
  intro f h x
  let d := x-a
  have ht (v : X) : Tendsto (fun t : ℝ => a + t • v) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hpos,hplus,hminus⟩ :=
    (hp.and (((ht d).eventually h).and ((ht (-d)).eventually h))).exists
  have he : (2*t^2) • V (f (a + d)) = (2*t^2) • f (F (a+d)) := by
    rw [← map_smul, show (2*t^2) • f (a+d) = _ from chord A B a d t]
    have h₁ : V (f (a + t • d)) = f (F (a + t • d)) := hplus
    have h₂ : V (f (a + t • (-d))) = f (F (a + t • (-d))) := hminus
    rw [map_add V, map_add V, map_smul V, map_smul V, map_smul V, h.self_of_nhds, h₁, h₂]
    rw [haff a d, haff a (t • d), haff a (t • (-d)), map_smul U, map_smul U, map_neg U]
    exact (chord A B (F a) (U d) t).symm
  have hn : 2*t^2 ≠ 0 := by positivity
  have hs := sub_eq_zero.mpr he
  rw [← smul_sub, show a+d=x by dsimp only [d]; abel] at hs
  exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left hn)

/-- The three transformation laws on B, the quarter-turn and the selected
    finite correction yield equivariance for every rotation on the nose. -/
private theorem actual_rotation_on_the_finite_span
    {Z : Type w} [AddCommGroup Z] [Module ℝ Z]
    (P J R ρ : X →L[ℝ] X) (c s : ℝ)
    (B : X →L[ℝ] X →L[ℝ] Y) (V : Y →ₗ[ℝ] Y)
    (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z) (L : X →ₗ[ℝ] Y)
    (hι : Function.Injective ι)
    (hU : ∀ p z, ι (B (R p) (R z)) = U (ι (B p z)))
    (hV : ∀ p z, V (B p z) = B (ρ p) (ρ z))
    (hpp : ∀ x, P (P x) = P x) (hpj : ∀ x, P (J x) = J x)
    (hj : ∀ x, J x = R (P x))
    (hfix : ∀ a, P a = 0 → R a = a)
    (hρ : ∀ x, ρ x = x - P x + c • P x + s • J x)
    (pairs : List (Y × Y))
    (hpairs : ∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z)))
    (hspan : ∀ x, L x ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2})
    (hLP : ∀ x, L (P x) = L x)
    (hLU : ∀ x, U (ι (L x)) = ι (L (J x))) :
    ∀ x, V (L x) = L (ρ x) := by
  let N := ι.comp V - (c • ι + s • (U.comp ι))
  have hb (a z : X) (ha : P a = 0) (hz : P z = z) : N (B a z) = 0 := by
    have h₁ : ρ a = a := by rw [hρ,hj,ha,map_zero,smul_zero,smul_zero,sub_zero,add_zero,add_zero]
    have h₂ : ρ z = c • z + s • R z := by rw [hρ,hj,hz,sub_self,zero_add]
    change ι (V (B a z)) - (c • ι (B a z) + s • U (ι (B a z))) = 0
    rw [hV,h₁,h₂,map_add (B a),map_smul (B a),map_smul (B a),map_add ι,map_smul ι,map_smul ι,
      ← hU a z,hfix a ha,sub_self]
  have hsub :
      Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2} ≤ N.ker := by
    apply Submodule.span_le.mpr
    rintro y ⟨p,hp,hy⟩
    obtain ⟨a,z,ha,rfl⟩ := hpairs p hp
    change N y = 0
    rcases hy with rfl | rfl
    · change N (-B a (J z)) = 0
      rw [map_neg, hb a _ ha (hpj z), neg_zero]
    · exact hb a _ ha (hpp z)
  intro x
  have h := LinearMap.mem_ker.mp (hsub (hspan x))
  change ι (V (L x)) - (c • ι (L x) + s • U (ι (L x))) = 0 at h
  apply hι
  rw [sub_eq_zero.mp h,hLU,hρ]
  simp only [map_add, map_smul, map_sub, hLP, sub_self, zero_add]

end

/-- Algebraic descent. For an ordinary chart hlocal uses the stronger
    B5770N conclusion retained at B5774M line 206. No global gauge section. -/
private theorem extend_slice
    {X : Type u} {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    (Ad : (X → X) → Prop) (hid : Ad id)
    (hcomp : ∀ F H, Ad F → Ad H → Ad (F ∘ H))
    (hinv : ∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id)
    (V : (X → X) → Y →ₗ[ℝ] Y)
    (hI : V id = LinearMap.id)
    (hV : ∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H))
    (D : Set X) (g : X → Y)
    (hlocal : ∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) :
    ∃ G : X → Y,
      (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
      (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
      (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := by
  classical
  let active := fun x => ∃ F, Ad F ∧ ∃ z ∈ D, F z = x
  have hv (F H : X → X) (hF : Ad F) (hH : Ad H) (h : F ∘ H = id) (v : Y) :
      V F (V H v) = v := by
    change (V F).comp (V H) v = v
    rw [← hV F H hF hH,h,hI, LinearMap.id_apply]
  have rep (x : X) : ∃ y : Y, (∀ F, Ad F → ∀ z ∈ D, F z = x → y = V F (g z)) ∧
      (¬active x → y = 0) := by
    by_cases h : active x
    · obtain ⟨H,hH,w,hw,he⟩ := h
      refine ⟨V H (g w),?_,fun n => (n ⟨H,hH,w,hw,he⟩).elim⟩
      intro F hF z hz hf
      obtain ⟨K,hK,hKF,hFK⟩ := hinv F hF
      have hkw : (K ∘ H) w = z := by
        exact (congrArg K (he.trans hf.symm)).trans (congrFun hKF z)
      have hh := hlocal (K ∘ H) (hcomp K H hK hH) w hw (hkw.symm ▸ hz)
      rw [hkw, hV K H hK hH, LinearMap.comp_apply] at hh
      exact (hv F K hF hK hFK _).symm.trans (congrArg (V F) hh)
    · exact ⟨0,fun F hF z hz he => (h ⟨F,hF,z,hz,he⟩).elim,fun _ => rfl⟩
  choose G hG hzero using rep
  have hdesc : ∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z) :=
    fun F hF z hz => hG _ F hF z hz rfl
  refine ⟨G,hdesc,hzero,?_,?_⟩
  · intro F hF x
    by_cases h : active x
    · obtain ⟨H,hH,z,hz,rfl⟩ := h
      have h' := hdesc _ (hcomp F H hF hH) z hz
      rw [Function.comp_apply,hV F H hF hH,LinearMap.comp_apply] at h'
      rw [h',hdesc H hH z hz]
    · have hn : ¬active (F x) := by
        rintro ⟨H,hH,z,hz,he⟩
        obtain ⟨K,hK,hKF,_⟩ := hinv F hF
        refine h ⟨K ∘ H,hcomp K H hK hH,z,hz,?_⟩
        exact (congrArg K he).trans (congrFun hKF x)
      rw [hzero _ hn,hzero _ h,map_zero]
  · intro x hx
    have h := hdesc id hid x hx
    rw [hI] at h
    exact h

/-- R is the physical weak-curvature conjugacy graph on the pure second row.
    arr is the original Intertwines relation on included points. Ad is a
    predicate on endomorphisms of X. Only the two-point arrow test is used. -/
theorem affine_action_from_one_free_germ :
    ∀ {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {G : Type w} (arr : G → X → X → Prop) (R : G → Submodule ℝ (Y × Y)),
    (∀ u y, (0,y) ∈ R u → y = 0) →
    ∀ Ad : (X → X) → Prop, Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∀ x y, ∃ u, arr u x (F x) ∧ arr u y (F y)) →
    (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
    ∀ a : X,
    (∀ᶠ x in 𝓝 a, ∀ y u v, arr u x y → arr v x y → R u = R v) →
    ∀ (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y), (∀ x z, B x z = B z x) →
    let f := fun x => A x + (1 / 2 : ℝ) • B x x
    (∀ x y, (∃ u, arr u x y) → ∃ v, arr v x y ∧ (f x,f y) ∈ R v) →
    ∃ V : (X → X) → Y →ₗ[ℝ] Y,
      V id = LinearMap.id ∧
      (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) ∧
      (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (V F)) ∧
      (∀ F, Ad F → ∀ x, V F (f x) = f (F x)) ∧
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) ∧
      ∀ (D : Set X) (g : X → Y),
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
        (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
        (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := by
  classical
  intro X Y _ _ _ _ G arr R hzero Ad hid hcomp hinv hboth haff a hfree A B hsym f hw
  have raw (F : X → X) : ∃ L : Y →ₗ[ℝ] Y, Ad F → ∀ x, L (f x) = f (F x) := by
    by_cases hF : Ad F
    · obtain ⟨u,hu,_⟩ := hboth F hF a a
      obtain ⟨L,hL⟩ := extend_graph (R u) (hzero u)
      obtain ⟨U,hU⟩ := haff F hF
      refine ⟨L,fun _ => propagate A B F U hU a L ?_⟩
      filter_upwards [hfree] with x hx
      obtain ⟨w,hw₀,hw₁⟩ := hboth F hF a x
      obtain ⟨v,hv,hR⟩ := hw x (F x) ⟨w,hw₁⟩
      have he : R u = R v :=
        (hfree.self_of_nhds _ u w hu hw₀).trans (hx _ w v hw₁ hv)
      exact hL _ _ (he.symm ▸ hR)
    · exact ⟨0, fun h => (hF h).elim⟩
  choose W hW using raw
  let S := Submodule.span ℝ (range f)
  let P := S.subtype.comp S.subtype.leftInverse
  have hP (y : Y) (hy : y ∈ S) : P y = y :=
    congrArg S.subtype (LinearMap.leftInverse_apply_of_inj S.ker_subtype (⟨y,hy⟩ : S))
  have hPy (y : Y) : P y ∈ S := (S.subtype.leftInverse y).property
  have hPf (x : X) : P (f x) = f x := hP _ (Submodule.subset_span (mem_range_self x))
  let V := fun F => (W F).comp P + ((LinearMap.id : Y →ₗ[ℝ] Y) - P)
  have hV (F : X → X) (hF : Ad F) (x : X) : V F (f x) = f (F x) := by
    change W F (P (f x)) + (f x - P (f x)) = _
    rw [hPf, sub_self, add_zero, hW _ hF]
  have hfix (F : X → X) (y : Y) (hy : P y = 0) : V F y = y := by
    change W F (P y) + (y - P y) = y
    rw [hy, map_zero, zero_add, sub_zero]
  have hext (L N : Y →ₗ[ℝ] Y) (hf : ∀ x, L (f x) = N (f x))
      (hker : ∀ y, P y = 0 → L y = N y) : L = N := by
    have hS : S ≤ (L-N).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf x))
    apply LinearMap.ext
    intro y
    have hy : L (P y) = N (P y) := sub_eq_zero.mp (LinearMap.mem_ker.mp (hS (hPy y)))
    have he := hker (y-P y) (by rw [map_sub, hP _ (hPy y), sub_self])
    rw [map_sub, map_sub, hy] at he
    simpa only [sub_add_cancel] using congrArg (fun z => z + N (P y)) he
  have hI : V id = LinearMap.id := hext _ _ (hV id hid) (hfix id)
  have hmul (F H : X → X) (hF : Ad F) (hH : Ad H) : V (F ∘ H) = (V F).comp (V H) := by
    apply hext
    · intro x
      rw [LinearMap.comp_apply, hV _ hH, hV _ hF, hV _ (hcomp F H hF hH), Function.comp_apply]
    · intro y hy
      rw [LinearMap.comp_apply, hfix H y hy, hfix F y hy, hfix (F ∘ H) y hy]
  refine ⟨V,hI,hmul,?_,hV,?_,extend_slice Ad hid hcomp hinv V hI hmul⟩
  · intro F H hF hH hh
    have hl : Function.LeftInverse (V H) (V F) := by
      intro y
      change (V H).comp (V F) y = y
      rw [← hmul H F hH hF, hh, hI, LinearMap.id_apply]
    exact hl.injective
  · intro F hF U hU p z
    have hb (x v w : X) : B v w = f (x+v+w)-f (x+v)-f (x+w)+f x :=
      mixed A B hsym x v w
    rw [hb 0 p z, map_add (V F), map_sub (V F), map_sub (V F),
      hV _ hF, hV _ hF, hV _ hF, hV _ hF]
    rw [hU (0+p) z, hU 0 p, hU 0 z]
    exact (hb (F 0) (U p) (U z)).symm

private theorem checkedExpected :
  ∀ {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {G : Type w} (arr : G → X → X → Prop) (R : G → Submodule ℝ (Y × Y)),
    (∀ u y, (0,y) ∈ R u → y = 0) →
    ∀ Ad : (X → X) → Prop, Ad id →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∀ x y, ∃ u, arr u x (F x) ∧ arr u y (F y)) →
    (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
    ∀ a : X,
    (∀ᶠ x in 𝓝 a, ∀ y u v, arr u x y → arr v x y → R u = R v) →
    ∀ (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y), (∀ x z, B x z = B z x) →
    let f := fun x => A x + (1 / 2 : ℝ) • B x x
    (∀ x y, (∃ u, arr u x y) → ∃ v, arr v x y ∧ (f x,f y) ∈ R v) →
    ∃ V : (X → X) → Y →ₗ[ℝ] Y,
      V id = LinearMap.id ∧
      (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) ∧
      (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (V F)) ∧
      (∀ F, Ad F → ∀ x, V F (f x) = f (F x)) ∧
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) ∧
      ∀ (D : Set X) (g : X → Y),
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → V F (g x) = g (F x)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ x ∈ D, G (F x) = V F (g x)) ∧
        (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) ∧
        (∀ F, Ad F → ∀ x, G (F x) = V F (G x)) ∧ (∀ x ∈ D, G x = g x) := affine_action_from_one_free_germ.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

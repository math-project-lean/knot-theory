import KnotHolonomy.ProofExecution20261113.OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice
import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
import KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped Topology ContDiff

open KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
open private extend_slice from KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm
open private compact_buffer support_from_slice local_window from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOriginPatchExtendsTheActualSpanCorrection

universe u v w z yu ku

/-- Matching the action on the finite span suffices. No identification of
the pointwise germ action with V outside that span is invoked. -/
private theorem the_actual_span_action_transports_the_whole_time_zero_correction :
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (P J : X →L[ℝ] X) (ρ : ℂ → X →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] Y) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ a, P a = 0 → J a = 0) →
  (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
    ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
  (∀ a z, P a = 0 → Q (ι (B a z)) = ι (B a (P z)) ∧ K (ι (B a z)) = ι (B a (J z))) →
  ∀ pairs : List (Y × Y),
    (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
    let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
    let X₁ := WithLp 2 (X × ℝ)
    ∀ (L : X₁ →L[ℝ] Y) (P' J' : X₁ →L[ℝ] X₁),
      (∀ v, L v ∈ Submodule.span ℝ targets) →
      (∀ v, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
    ∀ (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
      (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
        ∀ p z, V F (B p z) = B (U p) (U z)) →
    let i := fun x : X => WithLp.toLp 2 (x, (0:ℝ))
    (∀ w : ℂ, ‖w‖ = 1 → Ad (ρ w) → ∀ x,
      V (ρ w) (L (i x)) = L (i (ρ w x))) ∧
    ∀ (D : Set X) (χ : X → ℝ),
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) →
      (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
      ∀ F, Ad F → ∀ x ∈ D, F x ∈ D →
        V F (χ x • L (i x)) = χ (F x) • L (i (F x)) := by
  intro X Y Z _ _ _ _ _ _ P J ρ B ι Q K hi hJ0 hρ hpair pairs hp targets X₁
    L P' J' hL hP hJ hQ hK Ad V hV i
  have heq (w : ℂ) (hw : ‖w‖ = 1) (hA : Ad (ρ w)) (x : X) :
      V (ρ w) (L (i x)) = L (i (ρ w x)) := by
    let c := (w*w).re
    let s := (w*w).im
    let W : Z →ₗ[ℝ] Z := ((LinearMap.id : Z →ₗ[ℝ] Z) - Q) + c • Q + s • K
    have hbase (a z : X) (ha : P a = 0) :
        ι (V (ρ w) (B a z)) = W (ι (B a z)) := by
      have ha' : ρ w a = a := by rw [hρ w hw a, ha, hJ0 a ha]; simp
      have hv : V (ρ w) (B a z) = B (ρ w a) (ρ w z) :=
        hV _ hA (ρ w).toLinearMap (fun y t => map_add (ρ w) y t) a z
      change ι (V (ρ w) (B a z)) =
        ι (B a z) - Q (ι (B a z)) + c • Q (ι (B a z)) + s • K (ι (B a z))
      rw [hv,ha',hρ w hw z,(hpair a z ha).1,(hpair a z ha).2]
      simp only [map_add,map_sub,map_smul,c,s]
    let D : Y →ₗ[ℝ] Z := (ι.comp (V (ρ w))) - W.comp ι
    have hgen (a z : X) (ha : P a = 0) : B a z ∈ D.ker :=
      show ι (V (ρ w) (B a z)) - W (ι (B a z)) = 0 from sub_eq_zero.mpr (hbase a z ha)
    have hspan : Submodule.span ℝ targets ≤ D.ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨p,hp',hy⟩
      obtain ⟨a,z,ha,rfl⟩ := hp p hp'
      rcases hy with rfl | rfl
      · exact D.ker.neg_mem (hgen a (J z) ha)
      · exact hgen a (P z) ha
    have hcut : ι (V (ρ w) (L (i x))) = W (ι (L (i x))) :=
      by
        have hm : L (i x) ∈ D.ker := hspan (hL (i x))
        change ι (V (ρ w) (L (i x))) - W (ι (L (i x))) = 0 at hm
        exact sub_eq_zero.mp hm
    let I : X →ₗ[ℝ] WithLp 2 (X × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (X × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ X ℝ)
    have hPi : P' (i x) = I (P x) := hP (i x)
    have hJi : J' (i x) = I (J x) := hJ (i x)
    have hPι : ι (L (I (P x))) = Q (ι (L (I x))) := by
      rw [← hPi]
      exact hQ (i x)
    have hJι : ι (L (I (J x))) = K (ι (L (I x))) := by
      rw [← hJi]
      exact hK (i x)
    apply hi
    rw [hcut]
    change ι (L (I x)) - Q (ι (L (I x))) + c • Q (ι (L (I x))) + s • K (ι (L (I x))) =
      ι (L (I (ρ w x)))
    rw [hρ w hw x]
    simp only [map_add,map_sub,map_smul,hPι,hJι,c,s]
  refine ⟨heq,?_⟩
  intro D χ hχ horb F hF x hx hFx
  obtain ⟨w,hw,rfl⟩ := horb F hF x hx hFx
  rw [map_smul, heq w hw hF x,hχ w hw x]

/-- Take the slice radius smaller than both the compactness radius and
half the weak-exhaustion radius. Then choose the support radius, which
may be strictly smaller. -/
private theorem the_one_origin_patch_supplies_the_local_formula_at_every_retained_point :
    ∀ {X : Type u} {Y : Type v} {Q : Type w} {W : Type yu} {Z : Type ku}
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q] [T2Space Q]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (proj : X → Q) (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y)
      (B : X →L[ℝ] X →L[ℝ] Y),
    Continuous proj → IsOpenMap proj →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    Ad id → (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
    (∀ x y, proj x = proj y → ∃ F H : X → X,
      Ad H ∧ F x = y ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    V id = LinearMap.id →
    (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) →
    (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
       ∀ p q, V F (B p q) = B (U p) (U q)) →
    ∀ (a : W → X → X) (R : X →L[ℝ] Z),
      (∀ ξ, Ad (a ξ)) → (∀ ξ z, a (-ξ) (a ξ z) = z) →
      ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) →
    ∀ (c : X → W) (O₀ : Set X), IsOpen O₀ → 0 ∈ O₀ → ContDiffOn ℝ ∞ c O₀ →
    let ret := fun z => a (c z) z
    ret 0 = 0 → ContDiffOn ℝ ∞ ret O₀ →
    (∀ z ∈ O₀, R (ret z) = 0) →
    ∀ t : ℝ, 0 < t →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ R x = 0}
    ∀ K : Set Q, IsCompact K →
      ∃ (O : Set X) (W₀ : Set Q) (r : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ O₀ ∧
      (∀ z ∈ O, ret z ∈ D ∧ proj (ret z) = proj z) ∧
      IsOpen W₀ ∧ proj 0 ∈ W₀ ∧ 0 < r ∧ r ≤ t ∧
      Metric.closedBall (0:X) r ⊆ O ∩ proj ⁻¹' W₀ ∧
      let U := (closure W₀)ᶜ ∪ proj '' O
      K ⊆ U ∧ IsOpen U ∧
      ∀ g : X → Y,
        (∀ z ∈ D, r ≤ ‖z‖ → g z = 0) →
        (∀ F, Ad F → ∀ z ∈ D, F z ∈ D → V F (g z) = g (F z)) →
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z)) ∧
        (∀ z, (¬∃ F, Ad F ∧ ∃ y ∈ D, F y = z) → G z = 0) ∧
        (∀ F, Ad F → ∀ z, G (F z) = V F (G z)) ∧ (∀ z ∈ D, G z = g z) ∧
        (∀ x, proj x ∉ W₀ → G x = 0) ∧
        (∀ x, proj x ∉ proj '' O → G x = 0) ∧
        let Ω := proj ⁻¹' U
        IsOpen Ω ∧
        ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
          ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
            (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
            (∀ᶠ t in 𝓝 x, G t = V₁ t (g (f t))) ∧
            ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x) := by
  intro X Y Q W Z _ _ _ _ _ _ _ _ _ _ proj Ad V B hc ho hπ hid hcomp hinv haff hmove hI hmul hV
    a R ha hrev hg c O₀ hO₀ hx₀ hcs ret hret0 hrs hr0 t ht D K hK
  let O := O₀ ∩ ret ⁻¹' Metric.ball (0:X) t
  have hO : IsOpen O := hrs.continuousOn.isOpen_inter_preimage hO₀ Metric.isOpen_ball
  have hx : (0:X) ∈ O := ⟨hx₀,show ret 0 ∈ Metric.ball 0 t by
    rw [hret0]; exact Metric.mem_ball_self ht⟩
  have hr (z : X) (hz : z ∈ O) : ret z ∈ D ∧ proj (ret z) = proj z :=
    ⟨⟨Metric.ball_subset_closedBall hz.2,hr0 z hz.1⟩,hπ (a (c z)) (ha (c z)) z⟩
  obtain ⟨W₀,hW,hxW,hcover,r₀,hr₀,hinner⟩ := compact_buffer proj hc ho K hK O hO 0 hx
  let r := min r₀ t
  have hball : Metric.closedBall (0:X) r ⊆ O ∩ proj ⁻¹' W₀ :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hinner
  refine ⟨O,W₀,r,hO,hx,inter_subset_left,hr,hW,hxW,lt_min hr₀ ht,min_le_right _ _,hball,?_⟩
  intro U
  refine ⟨hcover,isClosed_closure.isOpen_compl.union (ho O hO),?_⟩
  intro g hs he
  obtain ⟨G,hdesc,hoff,heq,hfix⟩ := extend_slice Ad hid hcomp hinv V hI hmul D g he
  have hsup (S : Set Q) (hS : ∀ z ∈ Metric.closedBall (0:X) r, proj z ∈ S) :
      ∀ x, proj x ∉ S → G x = 0 := by
    apply support_from_slice proj Ad V hπ D g G hdesc hoff S
    intro z hz hout
    apply hs z hz
    exact le_of_not_gt (fun h => hout (hS z (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using h.le)))
  have hzero := hsup W₀ (fun _ hz => (hball hz).2)
  refine ⟨G,hdesc,hoff,heq,hfix,hzero,hsup (proj '' O) (fun z hz => ⟨z,(hball hz).1,rfl⟩),?_⟩
  let J := fun z => a (-c z)
  refine local_window proj hc ho Ad V hcomp haff hmove B hV D O hO ret J ?_ g G hdesc W₀ hzero
  intro z hz
  have hm := hO₀.mem_nhds hz.1
  refine ⟨(hr z hz).1,ha (-c z),hrev (c z) z,hrs.contDiffAt hm,?_⟩
  intro b
  have hp : ContDiffAt ℝ ∞ (fun y : X => (-c y,b)) z :=
    (hcs.contDiffAt hm).neg.prodMk contDiffAt_const
  exact hg.contDiffAt.comp (f := fun y : X => (-c y,b)) z hp

theorem the_origin_patch_extends_the_actual_span_correction :
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (P J : X →L[ℝ] X) (ρ : ℂ → X →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] Y) (ι : Y →ₗ[ℝ] Z) (A T : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ a, P a = 0 → J a = 0) →
  (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
    ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
  (∀ a z, P a = 0 → A (ι (B a z)) = ι (B a (P z)) ∧ T (ι (B a z)) = ι (B a (J z))) →
  ∀ pairs : List (Y × Y),
    (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
    let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
    let X₁ := WithLp 2 (X × ℝ)
    ∀ (L : X₁ →L[ℝ] Y) (P' J' : X₁ →L[ℝ] X₁),
      (∀ v, L v ∈ Submodule.span ℝ targets) →
      (∀ v, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, ι (L (P' v)) = A (ι (L v))) →
      (∀ v, ι (L (J' v)) = T (ι (L v))) →
    ∀ {Q : Type z} {W : Type yu} {E : Type ku}
      [TopologicalSpace Q] [T2Space Q]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (proj : X → Q) (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    Continuous proj → IsOpenMap proj →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    Ad id → (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
    (∀ x y, proj x = proj y → ∃ F H : X → X,
      Ad H ∧ F x = y ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    V id = LinearMap.id →
    (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) →
    (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
       ∀ p q, V F (B p q) = B (U p) (U q)) →
    ∀ (a : W → X → X) (R : X →L[ℝ] E),
      (∀ ξ, Ad (a ξ)) → (∀ ξ z, a (-ξ) (a ξ z) = z) →
      ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) →
    ∀ (c : X → W) (O₀ : Set X), IsOpen O₀ → 0 ∈ O₀ → ContDiffOn ℝ ∞ c O₀ →
    let ret := fun z => a (c z) z
    ret 0 = 0 → ContDiffOn ℝ ∞ ret O₀ →
    (∀ z ∈ O₀, R (ret z) = 0) →
    ∀ t : ℝ, 0 < t →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ R x = 0}
    (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    let i := fun x : X => WithLp.toLp 2 (x, (0:ℝ))
    (∀ w : ℂ, ‖w‖ = 1 → Ad (ρ w) → ∀ x,
      V (ρ w) (L (i x)) = L (i (ρ w x))) ∧
    ∀ K : Set Q, IsCompact K →
      ∃ (O : Set X) (W₀ : Set Q) (r : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ O₀ ∧
      (∀ z ∈ O, ret z ∈ D ∧ proj (ret z) = proj z) ∧
      IsOpen W₀ ∧ proj 0 ∈ W₀ ∧ 0 < r ∧ r ≤ t ∧
      Metric.closedBall (0:X) r ⊆ O ∩ proj ⁻¹' W₀ ∧
      let U := (closure W₀)ᶜ ∪ proj '' O
      K ⊆ U ∧ IsOpen U ∧
      ∀ χ : X → ℝ,
        (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) →
        (∀ z ∈ D, r ≤ ‖z‖ → χ z = 0) →
      let g := fun x : X => χ x • L (i x)
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z)) ∧
        (∀ z, (¬∃ F, Ad F ∧ ∃ y ∈ D, F y = z) → G z = 0) ∧
        (∀ F, Ad F → ∀ z, G (F z) = V F (G z)) ∧ (∀ z ∈ D, G z = g z) ∧
        (∀ x, proj x ∉ W₀ → G x = 0) ∧
        (∀ x, proj x ∉ proj '' O → G x = 0) ∧
        let Ω := proj ⁻¹' U
        IsOpen Ω ∧
        ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
          ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
            (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
            (∀ᶠ t in 𝓝 x, G t = V₁ t (g (f t))) ∧
            ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x) := by
  intro X Y Z _ _ _ _ _ _ P J ρ B ι A T hi hJ0 hρ hpair pairs hp targets X₁
    L P' J' hL hP hJ hQ hK Q W E _ _ _ _ _ _ proj Ad V hc ho hπ hid hcomp hinv haff hmove hI hmul hV
    a R ha hrev hg c O₀ hO₀ hx₀ hcs ret hret0 hrs hr0 t ht D horb i
  obtain ⟨heq,hmatch⟩ := the_actual_span_action_transports_the_whole_time_zero_correction
    P J ρ B ι A T hi hJ0 hρ hpair pairs hp L P' J' hL hP hJ hQ hK Ad V hV
  refine ⟨heq,?_⟩
  intro K hcompact
  obtain ⟨O,W₀,r,hO,hx,hsub,hr,hW,hxW,hrpos,hrt,hball,hcover,hopen,hext⟩ :=
    the_one_origin_patch_supplies_the_local_formula_at_every_retained_point
      proj Ad V B hc ho hπ hid hcomp hinv haff hmove hI hmul hV
      a R ha hrev hg c O₀ hO₀ hx₀ hcs hret0 hrs hr0 t ht K hcompact
  refine ⟨O,W₀,r,hO,hx,hsub,hr,hW,hxW,hrpos,hrt,hball,?_⟩
  intro U
  refine ⟨hcover,hopen,?_⟩
  intro χ hχ hs g
  refine hext g ?_ (hmatch D χ hχ horb)
  intro z hz hnorm
  exact show χ z • L (i z) = 0 by rw [hs z hz hnorm, zero_smul]

private theorem checkedExpected :
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (P J : X →L[ℝ] X) (ρ : ℂ → X →L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] Y) (ι : Y →ₗ[ℝ] Z) (A T : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ a, P a = 0 → J a = 0) →
  (∀ w : ℂ, ‖w‖ = 1 → ∀ x,
    ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
  (∀ a z, P a = 0 → A (ι (B a z)) = ι (B a (P z)) ∧ T (ι (B a z)) = ι (B a (J z))) →
  ∀ pairs : List (Y × Y),
    (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
    let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
    let X₁ := WithLp 2 (X × ℝ)
    ∀ (L : X₁ →L[ℝ] Y) (P' J' : X₁ →L[ℝ] X₁),
      (∀ v, L v ∈ Submodule.span ℝ targets) →
      (∀ v, P' v = WithLp.toLp 2 (P (WithLp.ofLp v).1, 0)) →
      (∀ v, J' v = WithLp.toLp 2 (J (WithLp.ofLp v).1, 0)) →
      (∀ v, ι (L (P' v)) = A (ι (L v))) →
      (∀ v, ι (L (J' v)) = T (ι (L v))) →
    ∀ {Q : Type z} {W : Type yu} {E : Type ku}
      [TopologicalSpace Q] [T2Space Q]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      (proj : X → Q) (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    Continuous proj → IsOpenMap proj →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    Ad id → (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z) →
    (∀ x y, proj x = proj y → ∃ F H : X → X,
      Ad H ∧ F x = y ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    V id = LinearMap.id →
    (∀ F H, Ad F → Ad H → V (F ∘ H) = (V F).comp (V H)) →
    (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
       ∀ p q, V F (B p q) = B (U p) (U q)) →
    ∀ (a : W → X → X) (R : X →L[ℝ] E),
      (∀ ξ, Ad (a ξ)) → (∀ ξ z, a (-ξ) (a ξ z) = z) →
      ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) →
    ∀ (c : X → W) (O₀ : Set X), IsOpen O₀ → 0 ∈ O₀ → ContDiffOn ℝ ∞ c O₀ →
    let ret := fun z => a (c z) z
    ret 0 = 0 → ContDiffOn ℝ ∞ ret O₀ →
    (∀ z ∈ O₀, R (ret z) = 0) →
    ∀ t : ℝ, 0 < t →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ R x = 0}
    (∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    let i := fun x : X => WithLp.toLp 2 (x, (0:ℝ))
    (∀ w : ℂ, ‖w‖ = 1 → Ad (ρ w) → ∀ x,
      V (ρ w) (L (i x)) = L (i (ρ w x))) ∧
    ∀ K : Set Q, IsCompact K →
      ∃ (O : Set X) (W₀ : Set Q) (r : ℝ),
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ O₀ ∧
      (∀ z ∈ O, ret z ∈ D ∧ proj (ret z) = proj z) ∧
      IsOpen W₀ ∧ proj 0 ∈ W₀ ∧ 0 < r ∧ r ≤ t ∧
      Metric.closedBall (0:X) r ⊆ O ∩ proj ⁻¹' W₀ ∧
      let U := (closure W₀)ᶜ ∪ proj '' O
      K ⊆ U ∧ IsOpen U ∧
      ∀ χ : X → ℝ,
        (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) →
        (∀ z ∈ D, r ≤ ‖z‖ → χ z = 0) →
      let g := fun x : X => χ x • L (i x)
      ∃ G : X → Y,
        (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z)) ∧
        (∀ z, (¬∃ F, Ad F ∧ ∃ y ∈ D, F y = z) → G z = 0) ∧
        (∀ F, Ad F → ∀ z, G (F z) = V F (G z)) ∧ (∀ z ∈ D, G z = g z) ∧
        (∀ x, proj x ∉ W₀ → G x = 0) ∧
        (∀ x, proj x ∉ proj '' O → G x = 0) ∧
        let Ω := proj ⁻¹' U
        IsOpen Ω ∧
        ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
          ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
            (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
            (∀ᶠ t in 𝓝 x, G t = V₁ t (g (f t))) ∧
            ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x) := the_origin_patch_extends_the_actual_span_correction.{u,v,w,z,yu,ku}

end KnotHolonomy.ProofExecution20261113.OriginalTheOriginPatchExtendsTheActualSpanCorrection

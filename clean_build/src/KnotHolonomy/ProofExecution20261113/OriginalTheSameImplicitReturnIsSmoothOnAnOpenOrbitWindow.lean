import KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire
import Mathlib.Topology.Separation.Hausdorff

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

open Set Filter
open scoped Topology ContDiff

open private actionDifferential triangularDifferential from
  KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice
open private smooth_inverse_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

universe u v w

/-- The given c need only be continuous at x. At n = ∞ ContDiffAt alone
    cannot be promoted to ContDiffOn on a whole neighborhood. -/
private theorem same_return_smooth_nearby
    {P X V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (G : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] V) (e : P ≃L[ℝ] V)
    (hzero : ∀ z, G 0 z = z) (hg : ContDiff ℝ ∞ (fun q : P × X => G q.1 q.2))
    (horbit : ∀ p, HasDerivAt (fun t : ℝ => G (t • p) x) (U p) 0)
    (he : ∀ p, e p = R (U p))
    (c : X → P) (hc : c x = 0) (hcont : ContinuousAt c x)
    (hslice : ∀ᶠ z in 𝓝 x, G (c z) z - x ∈ R.ker) :
    ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ContDiffOn ℝ ∞ c D ∧
      ∀ z ∈ D, G (c z) z - x ∈ R.ker := by
  let g : P × X → X := fun q => G q.1 q.2
  let D := fderiv ℝ g (0, x)
  have hd : HasFDerivAt g D (0, x) :=
    (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hact := actionDifferential G x U hzero horbit D hd
  have hrow (p : P) (z : X) : R (D (p, z)) = e p + R z := by
    rw [hact, map_add, he]
  obtain ⟨T, hT⟩ := triangularDifferential G x R e D hd hrow
  let F : P × X → V × X := fun q => (R (G q.1 q.2 - x), q.2)
  have hF : ContDiff ℝ ∞ F := by
    have hr : ContDiff ℝ ∞ (fun q : P × X => R (G q.1 q.2 - x)) :=
      R.contDiff.comp (hg.sub (contDiff_const (c := x)))
    exact hr.prodMk (ContinuousLinearMap.snd ℝ P X).contDiff
  obtain ⟨E,hE,hsrc,_,hs⟩ :=
    smooth_inverse_chart F univ isOpen_univ hF.contDiffOn (0,x) (mem_univ _) T hT
  have hp : ContinuousAt (fun z : X => (c z,z)) x := hcont.prodMk continuousAt_id
  have hx : (c x,x) ∈ E.source := by rw [hc]; exact hsrc
  have hn : ∀ᶠ z in 𝓝 x, (c z,z) ∈ E.source :=
    hp.preimage_mem_nhds (E.open_source.mem_nhds hx)
  obtain ⟨O,hO,ho,hxo⟩ := mem_nhds_iff.mp (hn.and hslice)
  have pair (z : X) (hz : z ∈ O) : E (c z,z) = (0,z) := by
    rw [hE]
    have hz0 : R (G (c z) z - x) = 0 := (hO hz).2
    change (R (G (c z) z - x),z) = (0,z)
    rw [hz0]
  let d := fun z : X => (E.symm (0,z)).1
  have hcd (z : X) (hz : z ∈ O) : c z = d z := by
    dsimp only [d]
    rw [← pair z hz,E.left_inv (hO hz).1]
  refine ⟨O,ho,hxo,?_,fun z hz => (hO hz).2⟩
  intro z hz
  have ht : ((0 : V),z) ∈ E.target := by
    rw [← pair z hz]
    exact E.map_source (hO hz).1
  have hι : ContDiffAt ℝ ∞ (fun w : X => ((0 : V),w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hd' : ContDiffAt ℝ ∞ d z :=
    ((hs _ ht).1.comp (f := fun w : X => ((0 : V),w)) z hι).fst
  apply ContDiffAt.contDiffWithinAt
  apply hd'.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with w hw
  exact hcd w hw

/-- A T₂ separation only around K. No regularity of the whole orbit space. -/
private theorem compact_buffer
    {X : Type u} {Q : Type w} [MetricSpace X] [TopologicalSpace Q] [T2Space Q]
    (proj : X → Q) (hc : Continuous proj) (ho : IsOpenMap proj)
    (K : Set Q) (hK : IsCompact K) (D : Set X) (hD : IsOpen D) (x : X) (hx : x ∈ D) :
    ∃ W : Set Q, IsOpen W ∧ proj x ∈ W ∧ K ⊆ (closure W)ᶜ ∪ proj '' D ∧
      ∃ a : ℝ, 0 < a ∧ Metric.closedBall x a ⊆ D ∩ proj ⁻¹' W := by
  have hn : proj x ∉ K \ proj '' D := fun h => h.2 ⟨x,hx,rfl⟩
  obtain ⟨L,W,hL,hW,hKL,hxW,hLW⟩ := (hK.diff (ho D hD)).separation_of_notMem hn
  have hLW' : closure W ⊆ Lᶜ :=
    closure_minimal (fun _ hw hl => Set.disjoint_left.mp hLW hl hw) hL.isClosed_compl
  refine ⟨W,hW,hxW,?_,?_⟩
  · intro y hy
    by_cases h : y ∈ proj '' D
    · exact Or.inr h
    · exact Or.inl (fun hc' => hLW' hc' (hKL ⟨hy,h⟩))
  · exact Metric.nhds_basis_closedBall.mem_iff.mp
      ((hD.inter (hW.preimage hc)).mem_nhds (show x ∈ D ∩ proj ⁻¹' W from ⟨hx,hxW⟩))

private theorem support_from_slice
    {X : Type u} {Y : Type v} {Q : Type w} [AddCommGroup Y] [Module ℝ Y]
    (proj : X → Q) (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y)
    (hπ : ∀ F, Ad F → ∀ z, proj (F z) = proj z)
    (D : Set X) (g G : X → Y)
    (hdesc : ∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z))
    (hzero : ∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0)
    (W : Set Q) (hs : ∀ z ∈ D, proj z ∉ W → g z = 0) :
    ∀ x, proj x ∉ W → G x = 0 := by
  intro x hx
  by_cases h : ∃ F, Ad F ∧ ∃ z ∈ D, F z = x
  · obtain ⟨F,hF,z,hz,rfl⟩ := h
    rw [hπ F hF] at hx
    rw [hdesc F hF z hz,hs z hz hx,map_zero]
  · exact hzero x h

/-- On each saturated window only a fixed pair of affine maps and the
    local inverse at the original chart are differentiated. -/
private theorem local_window
    {X : Type u} {Y : Type v} {Q : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q]
    (proj : X → Q) (hc : Continuous proj) (ho : IsOpenMap proj)
    (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y)
    (hcomp : ∀ F H, Ad F → Ad H → Ad (F ∘ H))
    (haff : ∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z)
    (hmove : ∀ x y, proj x = proj y → ∃ F H : X → X,
      Ad H ∧ F x = y ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H)
    (B : X →L[ℝ] X →L[ℝ] Y)
    (hV : ∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
       ∀ p z, V F (B p z) = B (U p) (U z))
    (D O : Set X) (hO : IsOpen O)
    (r : X → X) (J : X → X → X)
    (hr : ∀ z ∈ O, r z ∈ D ∧ Ad (J z) ∧ J z (r z) = z ∧
      ContDiffAt ℝ ∞ r z ∧ ∀ b : X, ContDiffAt ℝ ∞ (fun t => J t b) z)
    (g G : X → Y) (hdesc : ∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (g z))
    (W : Set Q) (hzero : ∀ x, proj x ∉ W → G x = 0) :
    let Ω := proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)
    IsOpen Ω ∧
    ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G t = V₁ t (g (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x) := by
  classical
  intro Ω
  refine ⟨((show IsClosed (closure W) from isClosed_closure).isOpen_compl.union (ho O hO)).preimage hc,?_⟩
  intro x hx
  change proj x ∈ (closure W)ᶜ ∪ proj '' O at hx
  rcases hx with hx | ⟨y,hy,hxy⟩
  · left
    have hn : ∀ᶠ t in 𝓝 x, proj t ∈ (closure W)ᶜ :=
      ((show IsClosed (closure W) from isClosed_closure).isOpen_compl.preimage hc).mem_nhds hx
    filter_upwards [hn] with t ht
    exact hzero t (fun h => ht (subset_closure h))
  right
  obtain ⟨F,H,hH,hFx,hHF,hFs,hHs⟩ := hmove x y hxy.symm
  have hx' : F x ∈ O := hFx.symm ▸ hy
  have hn : ∀ᶠ t in 𝓝 x, F t ∈ O := (hO.preimage hFs.continuous).mem_nhds hx'
  let K := fun t : X => H ∘ J (F t)
  have hK (t : X) (ht : F t ∈ O) : Ad (K t) := hcomp _ _ hH (hr _ ht).2.1
  have lin (t : X) : ∃ L : X →ₗ[ℝ] X, F t ∈ O → ∀ p z, K t (p+z) = K t p + L z := by
    by_cases h : F t ∈ O
    · obtain ⟨L,hL⟩ := haff _ (hK t h)
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose U hU using lin
  refine ⟨r ∘ F, U, fun t => V (K t), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hn] with t ht
    exact hV _ (hK _ ht) (U t) (hU _ ht)
  · filter_upwards [hn] with t ht
    have he : K t (r (F t)) = t := by
      change H (J (F t) (r (F t))) = t
      rw [(hr _ ht).2.2.1]
      exact congrFun hHF t
    exact (congrArg G he.symm).trans (hdesc _ (hK _ ht) _ (hr _ ht).1)
  · exact (hr _ hx').2.2.2.1.comp x hFs.contDiffAt
  · intro b
    have hKs (v : X) : ContDiffAt ℝ ∞ (fun t => K t v) x :=
      hHs.contDiffAt.comp x (((hr _ hx').2.2.2.2 v).comp x hFs.contDiffAt)
    apply ((hKs b).sub (hKs 0)).congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    have he := hU t ht 0 b
    rw [zero_add] at he
    change U t b = K t b - K t 0
    rw [he,add_sub_cancel_left]

private theorem ordinary_smooth_column
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (p q : X)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (G : X → Y) (Ω : Set X)
    (hlocal : ∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ z w, V₁ t (B z w) = B (U t z) (U t w)) ∧
        (∀ᶠ t in 𝓝 x, G t = V₁ t (χ (f t) • B p q)) ∧
        ContDiffAt ℝ ∞ f x ∧ (∀ b : X, ContDiffAt ℝ ∞ (fun t => U t b) x)) :
    ContDiffOn ℝ ∞ G Ω := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rcases hlocal x hx with h | ⟨f,U,V,hB,hg,hf,hU⟩
  · exact (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq h
  have hpq : ContDiffAt ℝ ∞ (fun t => B (U t p) (U t q)) x :=
    (B.contDiff.contDiffAt.comp x (hU p)).clm_apply (hU q)
  apply ((hχ.contDiffAt.comp x hf).smul hpq).congr_of_eventuallyEq
  filter_upwards [hB,hg] with t ht h
  change G t = χ (f t) • B (U t p) (U t q)
  rw [h,map_smul,ht]

/-- A chart product can be described without a continuous choice on Q. -/
private theorem open_product_window.{z}
    {X : Type u} {Q : Type v} {E : Type w} {P : Type z} [TopologicalSpace X] [TopologicalSpace Q]
    [TopologicalSpace E] [TopologicalSpace P]
    (proj : X → Q) (ho : IsOpenMap proj) (O : Set X) (hO : IsOpen O)
    (r : X → E) (hr : ContinuousOn r O) (B : Set (E × P)) (hB : IsOpen B) :
    IsOpen {a : Q × P | ∃ x ∈ O, proj x = a.1 ∧ (r x,a.2) ∈ B} := by
  have hId : IsOpenMap (id : P → P) := by
    intro s hs
    rwa [image_id]
  have hs : IsOpen ((O ×ˢ (univ : Set P)) ∩ (Prod.map r id) ⁻¹' B) :=
    (hr.prodMap continuous_id.continuousOn).isOpen_inter_preimage
      (hO.prod isOpen_univ) hB
  have he : {a : Q × P | ∃ x ∈ O, proj x = a.1 ∧ (r x,a.2) ∈ B} =
      Prod.map proj id '' ((O ×ˢ (univ : Set P)) ∩ (Prod.map r id) ⁻¹' B) := by
    ext a
    constructor
    · rintro ⟨x,hx,hπ,hb⟩
      exact ⟨(x,a.2),⟨⟨hx,mem_univ _⟩,hb⟩,Prod.ext hπ rfl⟩
    · rintro ⟨⟨x,p⟩,⟨⟨hx,_⟩,hb⟩,rfl⟩
      exact ⟨x,hx,rfl,hb⟩
  rw [he]
  exact ho.prodMap hId _ hs

private theorem base_window
    {X : Type u} {Q : Type w} [NormedAddCommGroup X] [TopologicalSpace Q]
    (proj : X → Q) (ho : IsOpenMap proj) (O : Set X) (hO : IsOpen O)
    (r : X → X) (hr : ContinuousOn r O)
    (H : X → Prop) (hz : H 0)
    (hret : ∀ x ∈ O, H (r x) ∧ proj (r x) = proj x ∧ (H x → r x = x))
    (a : ℝ) (ha : 0 < a) (hsmall : Metric.closedBall (0:X) a ⊆ O) :
    let D := {x | x ∈ Metric.closedBall (0:X) a ∧ H x}
    ∃ W : Set Q, IsOpen W ∧ proj 0 ∈ W ∧ W ⊆ proj '' D ∧
      (∀ x, H x → ‖x‖ < a → proj x ∈ W) := by
  intro D
  let U := O ∩ r ⁻¹' Metric.ball 0 a
  have hu : IsOpen U := hr.isOpen_inter_preimage hO Metric.isOpen_ball
  have hin (x : X) (hx : H x) (hn : ‖x‖ < a) : proj x ∈ proj '' U := by
    have h : x ∈ Metric.ball 0 a := by rwa [Metric.mem_ball,dist_zero_right]
    have hm := hsmall (Metric.ball_subset_closedBall h)
    exact ⟨x,⟨hm, (show r x ∈ Metric.ball 0 a by rw [(hret _ hm).2.2 hx]; exact h)⟩,rfl⟩
  refine ⟨proj '' U,ho U hu,hin 0 hz (by simpa using ha),?_,hin⟩
  rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
  exact ⟨r x,⟨Metric.ball_subset_closedBall hb,(hret _ hx).1⟩,(hret _ hx).2.1⟩

/-- No compactness of the set of all perturbed zeros is used. This identity
    at p = 0 identifies exactly the finite patching target. -/
private theorem exact_surgery_zero_labels
    {X : Type u} {Y : Type v} {Q : Type w} [AddCommGroup Y]
    (proj : X → Q) (f G H : X → Y) (Old W : Set Q) (D C : Set X)
    (hold : ∀ x, f x = 0 ↔ proj x ∈ Old)
    (horbit : ∀ x y, proj x = proj y → f x + G x = 0 → f y + G y = 0)
    (hoff : ∀ x, proj x ∉ W → G x = 0)
    (hwin : W ⊆ proj '' D) (hDC : D ⊆ C)
    (hker : ∀ x ∈ C, H x = 0 → x ∈ D)
    (hdiag : ∀ x ∈ D, f x + G x = 0 ↔ H x = 0) :
    ∀ x, f x + G x = 0 ↔ proj x ∈ (Old \ W) ∪ proj '' {z | z ∈ C ∧ H z = 0} := by
  intro x
  constructor
  · intro hx
    by_cases hw : proj x ∈ W
    · obtain ⟨z,hz,he⟩ := hwin hw
      exact Or.inr ⟨z,⟨hDC hz,(hdiag z hz).mp (horbit x z he.symm hx)⟩,he⟩
    · rw [hoff x hw,add_zero] at hx
      exact Or.inl ⟨(hold x).mp hx,hw⟩
  · rintro (h | ⟨z,⟨hz,hh⟩,he⟩)
    · rw [hoff x h.2, add_zero]
      exact (hold x).mpr h.1
    · exact horbit z x he ((hdiag z (hker z hz hh)).mpr hh)

theorem smooth_window_for_the_same_return :
    ∀ {P X T : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q] [T2Space Q]
      (A : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] T) (e : P ≃L[ℝ] T),
    (∀ z, A 0 z = z) → ContDiff ℝ ∞ (fun q : P × X => A q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => A (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ c : X → P, c x = 0 → ContinuousAt c x →
    (∀ᶠ z in 𝓝 x, A (c z) z - x ∈ R.ker) →
    ∀ proj : X → Q, Continuous proj → IsOpenMap proj →
    ∀ (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ y z, proj y = proj z → ∃ F H : X → X,
      Ad H ∧ F y = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    ∀ B : X →L[ℝ] X →L[ℝ] Y,
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, V F (B p z) = B (L p) (L z)) →
    ∀ (D : Set X) (J : P → X → X),
    (∀ b, ContDiff ℝ ∞ (fun p => J p b)) →
    (∀ᶠ z in 𝓝 x, A (c z) z ∈ D ∧ Ad (J (c z)) ∧ J (c z) (A (c z) z) = z) →
    ∀ K : Set Q, IsCompact K →
    ∃ (O : Set X) (W : Set Q) (a : ℝ),
      IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      (∀ z ∈ O, A (c z) z - x ∈ R.ker ∧ A (c z) z ∈ D) ∧
      IsOpen W ∧ proj x ∈ W ∧ 0 < a ∧ Metric.closedBall x a ⊆ O ∩ proj ⁻¹' W ∧
      K ⊆ (closure W)ᶜ ∪ proj '' O ∧ IsOpen (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) ∧
      ∀ (p q : X) (χ : X → ℝ), ContDiff ℝ ∞ χ →
      (∀ z ∈ D, z ∉ Metric.closedBall x a → χ z • B p q = 0) →
      ∀ G : X → Y,
      (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (χ z • B p q)) →
      (∀ y, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = y) → G y = 0) →
      (∀ y, proj y ∉ W → G y = 0) ∧ ContDiffOn ℝ ∞ G (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) := by
  intro P X T Y Q _ _ _ _ _ _ _ _ _ _ _ _ _
    A x U R e hzero hg horbit he c hc hcont hslice proj hπ hopen
    Ad V hfix hcomp haff hmove B hB D J hJ hret K hK
  obtain ⟨S,hS,hxS,hcS,hker⟩ :=
    same_return_smooth_nearby A x U R e hzero hg horbit he c hc hcont hslice
  obtain ⟨L,hL,hLo,hxL⟩ := mem_nhds_iff.mp hret
  let O := S ∩ L
  have hO : IsOpen O := hS.inter hLo
  have hx : x ∈ O := ⟨hxS,hxL⟩
  have hco : ContDiffOn ℝ ∞ c O := hcS.mono inter_subset_left
  obtain ⟨W,hW,hxW,hKW,a,ha,hball⟩ := compact_buffer proj hπ hopen K hK O hO x hx
  refine ⟨O,W,a,hO,hx,hco,fun z hz => ⟨hker z hz.1,(hL hz.2).1⟩,
    hW,hxW,ha,hball,hKW,((show IsClosed (closure W) from isClosed_closure).isOpen_compl.union (hopen O hO)).preimage hπ,?_⟩
  intro p q χ hχ hs G hdesc hoff
  let g : X → Y := fun z => χ z • B p q
  have hz : ∀ y, proj y ∉ W → G y = 0 :=
    support_from_slice proj Ad V hfix D g G hdesc hoff W
      (fun z hd hw => hs z hd (fun hb => hw (hball hb).2))
  let r := fun z => A (c z) z
  let j := fun z => J (c z)
  have hr (z : X) (h : z ∈ O) :
      r z ∈ D ∧ Ad (j z) ∧ j z (r z) = z ∧ ContDiffAt ℝ ∞ r z ∧
        ∀ b : X, ContDiffAt ℝ ∞ (fun t => j t b) z := by
    have hcz := hco.contDiffAt (hO.mem_nhds h)
    obtain ⟨hd,hj,hinv⟩ := hL h.2
    refine ⟨hd,hj,hinv,?_,fun b => (hJ b).contDiffAt.comp z hcz⟩
    exact hg.contDiffAt.comp (f := fun t => (c t,t)) z (hcz.prodMk contDiffAt_id)
  have hlocal := local_window proj hπ hopen Ad V hcomp haff hmove B hB D O hO r j hr
    g G hdesc W hz
  exact ⟨hz, ordinary_smooth_column B p q χ hχ G _ hlocal.2⟩

private theorem checkedExpected :
  ∀ {P X T : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q] [T2Space Q]
      (A : P → X → X) (x : X) (U : P →L[ℝ] X) (R : X →L[ℝ] T) (e : P ≃L[ℝ] T),
    (∀ z, A 0 z = z) → ContDiff ℝ ∞ (fun q : P × X => A q.1 q.2) →
    (∀ p, HasDerivAt (fun t : ℝ => A (t • p) x) (U p) 0) →
    (∀ p, e p = R (U p)) →
    ∀ c : X → P, c x = 0 → ContinuousAt c x →
    (∀ᶠ z in 𝓝 x, A (c z) z - x ∈ R.ker) →
    ∀ proj : X → Q, Continuous proj → IsOpenMap proj →
    ∀ (Ad : (X → X) → Prop) (V : (X → X) → Y →ₗ[ℝ] Y),
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ y z, proj y = proj z → ∃ F H : X → X,
      Ad H ∧ F y = z ∧ H ∘ F = id ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ H) →
    ∀ B : X →L[ℝ] X →L[ℝ] Y,
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, V F (B p z) = B (L p) (L z)) →
    ∀ (D : Set X) (J : P → X → X),
    (∀ b, ContDiff ℝ ∞ (fun p => J p b)) →
    (∀ᶠ z in 𝓝 x, A (c z) z ∈ D ∧ Ad (J (c z)) ∧ J (c z) (A (c z) z) = z) →
    ∀ K : Set Q, IsCompact K →
    ∃ (O : Set X) (W : Set Q) (a : ℝ),
      IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      (∀ z ∈ O, A (c z) z - x ∈ R.ker ∧ A (c z) z ∈ D) ∧
      IsOpen W ∧ proj x ∈ W ∧ 0 < a ∧ Metric.closedBall x a ⊆ O ∩ proj ⁻¹' W ∧
      K ⊆ (closure W)ᶜ ∪ proj '' O ∧ IsOpen (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) ∧
      ∀ (p q : X) (χ : X → ℝ), ContDiff ℝ ∞ χ →
      (∀ z ∈ D, z ∉ Metric.closedBall x a → χ z • B p q = 0) →
      ∀ G : X → Y,
      (∀ F, Ad F → ∀ z ∈ D, G (F z) = V F (χ z • B p q)) →
      (∀ y, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = y) → G y = 0) →
      (∀ y, proj y ∉ W → G y = 0) ∧ ContDiffOn ℝ ∞ G (proj ⁻¹' ((closure W)ᶜ ∪ proj '' O)) := smooth_window_for_the_same_return.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

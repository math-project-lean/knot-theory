import KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
import KnotHolonomy.ProofExecution20261113.OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction
import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative

noncomputable section
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace NNReal
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
open private high_ambient old_compact from KnotHolonomy.ProofExecution20261113.OriginalFiniteCompactOrbitPatchesExcludeOneBoundary
open private the_actual_small_stabilizer_test_includes_the_cutoff_transition from KnotHolonomy.ProofExecution20261113.OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction
open private base_window support_from_slice exact_surgery_zero_labels from KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow
open private ordinary_window_without_extra_directions from KnotHolonomy.ProofExecution20261113.OriginalTheProtectedArcAndOneRegularSetKeepAllRetainedPoints
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow

universe u v w

private theorem ambient_and_old_labels
    {X : Type u} {B : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace B] [Zero X] [Zero Y]
    (incl : X → B) (r : B → B → Prop) (hr : Equivalence r) (hc : Continuous incl)
    (hclosed : IsClosed {z : B × B | r z.1 z.2})
    (Ad : (X → X) → Prop)
    (ha : ∀ x y, r (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y)
    (hact : ∀ F, Ad F → Continuous F)
    (f : X → Y) (Z : Set X) (hf : ∀ x, f x = 0 ↔ x ∈ Z)
    (hsat : ∀ x ∈ Z, ∀ y, r (incl x) (incl y) → y ∈ Z)
    (hcomp : CompactSpace (Quot (fun x y : Z => r (incl x.val) (incl y.val))))
    (free : X → Prop) (hred : ∀ x ∈ Z, ¬free x → r (incl 0) (incl x)) :
    let R := fun x y : X => r (incl x) (incl y)
    let proj : X → Quot R := Quot.mk R
    let Old := proj '' Z
    T2Space (Quot R) ∧ IsOpenMap proj ∧ Continuous proj ∧
    (∀ x y, proj x = proj y ↔ r (incl x) (incl y)) ∧
    (∀ x y, proj x = proj y → ∃ F, Ad F ∧ F x = y) ∧
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) ∧
    IsCompact Old ∧ (∀ x, f x = 0 ↔ proj x ∈ Old) ∧
    ∀ x, f x = 0 → proj x ≠ proj 0 → free x := by
  intro R proj Old
  have hm (x y : X) (h : r (incl x) (incl y)) :
      ∃ F : X → X, Continuous F ∧ F x = y ∧ ∀ z, r (incl z) (incl (F z)) := by
    obtain ⟨F,hF,hy⟩ := (ha x y).mp h
    exact ⟨F,hact _ hF,hy,fun z => (ha z _).mpr ⟨F,hF,rfl⟩⟩
  obtain ⟨ht,ho,hc',he⟩ := high_ambient incl r hr hc hclosed hm
  let _ : CompactSpace (Quot (fun x y : Z => R x.val y.val)) := hcomp
  refine ⟨ht,ho,hc',he,fun x y h => (ha _ _).mp ((he x y).mp h),
    fun F hF z => ((he z _).mpr ((ha _ _).mpr ⟨F,hF,rfl⟩)).symm,
    old_compact R Z,?_,?_⟩
  · intro x
    rw [hf]
    constructor
    · intro h
      exact ⟨x,h,rfl⟩
    · rintro ⟨y,hy,heq⟩
      exact hsat y hy x ((he y x).mp heq)
  · intro x hx hn
    by_contra h
    exact hn ((he 0 x).mpr (hred x ((hf x).mp hx) h)).symm

/-- One neighbourhood for both forms of the small stabilizer test. -/
private theorem the_same_small_slice
    {X : Type u} {G : Type v} {V : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Zero V]
    (arr : G → X → X → Prop) (central : G → Prop)
    (δ : ℂ → G) (ρ : ℂ → X →L[ℝ] X) (P J : X →L[ℝ] X)
    (hu : ∀ u x y z, arr u x y → arr u x z → y = z)
    (hδ : ∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1) ∧ ∀ x, arr (δ w) x (ρ w x))
    (hjp : ∀ x, J (P x) = J x) (hjj : ∀ x, J (J x) = -P x)
    (hρ : ∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x)
    (qT : X → V) (hzero : qT 0 = 0)
    (ε : ℝ) (_he : 0 < ε)
    (hsmall : ∀ x y, ‖x‖ + ‖y‖ ≤ ε → qT x = 0 → qT y = 0 →
      ∀ u, arr u x y → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w) :
    let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
    let free := fun x : X => ∀ u, arr u x x → central u
    (∀ x y, ‖x‖ + ‖y‖ ≤ ε → qT x = 0 → qT y = 0 →
      ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) ∧
    ∀ t : ℝ, 0 < t → t ≤ ε/2 →
      let D := {x | x ∈ Metric.closedBall (0:X) t ∧ qT x = 0}
      ∀ x ∈ D, ¬free x → P x = 0 := by
  intro Ad free
  constructor
  · rintro x y h hx hy F ⟨u,hu'⟩ rfl
    obtain ⟨w,hw,rfl⟩ := hsmall x _ h hx hy u (hu' x)
    exact ⟨w,hw,funext (fun z => hu _ _ _ _ (hu' z) ((hδ w hw).2 z))⟩
  · intro t ht ht' D
    have hn (x : X) (hx : x ∈ D) : ‖x‖ ≤ t := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1
    have h0 : 0 ∈ D := ⟨Metric.mem_closedBall_self ht.le,hzero⟩
    have hm := the_actual_small_stabilizer_test_includes_the_cutoff_transition
      arr central δ ρ P J hu hδ hjp hjj hρ D h0
      (fun x hx y hy => hsmall x y (by linarith [hn x hx,hn y hy]) hx.2 hy.2)
    intro x hx hf
    by_contra h
    apply hf
    intro u ha
    by_contra hnu
    exact h (hm.2.1 x hx u ha hnu)

/-- First choose the piece of the old ray where no cokernel columns are
    required. The protected window can be strictly smaller after all finite
    columns have been selected. -/
private theorem protected_open
    {X : Type u} {Q : Type v} [TopologicalSpace X] [Zero X] [TopologicalSpace Q]
    (proj : X → Q) (M : Set Q) (hM : IsCompact M) (hz : proj 0 ∈ M)
    (s : NNReal → X) (d : NNReal) (hd : 0 < d) (hs : s 0 = 0)
    (hc : ContinuousAt s 0)
    (hop : IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d})
    (e : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d})
    (he : ∀ t, (e t).val.val = proj (s t.val))
    (free onto : X → Prop) (hf : ∀ᶠ t in 𝓝 (0:NNReal), 0 < t → free (s t))
    (ho : ∀ᶠ x in 𝓝 (0:X), onto x) :
    ∃ O : Set Q, IsOpen O ∧ proj 0 ∈ O ∧ IsCompact (M \ O) ∧
      ∀ m ∈ M ∩ O, m ≠ proj 0 → ∃ x, proj x = m ∧ free x ∧ onto x := by
  let g : Set.Iio d → M := fun t => (e t).val
  let t₀ : Set.Iio d := ⟨0,hd⟩
  have hgo : IsOpenMap g := hop.isOpenMap_subtype_val.comp e.isOpenMap
  have hs' : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs] using hc.tendsto
  have hv : Tendsto (Subtype.val : Set.Iio d → NNReal) (𝓝 t₀) (𝓝 0) :=
    continuous_subtype_val.tendsto t₀
  have hp : ∀ᶠ t : Set.Iio d in 𝓝 t₀, 0 < t.val → free (s t.val) ∧ onto (s t.val) := by
    filter_upwards [hv.eventually hf,hv.eventually (hs'.eventually ho)] with t h h' ht
    exact ⟨h ht,h'⟩
  obtain ⟨B,hB,hBo,hb⟩ := mem_nhds_iff.mp hp
  obtain ⟨O,hO,heq⟩ := (isOpen_induced_iff (f := (Subtype.val : M → Q))).mp (hgo B hBo)
  have hgz : g t₀ = ⟨proj 0,hz⟩ := Subtype.ext ((he t₀).trans (congrArg proj hs))
  have hm : g t₀ ∈ (Subtype.val : M → Q) ⁻¹' O := by rw [heq]; exact ⟨_,hb,rfl⟩
  rw [hgz] at hm
  refine ⟨O,hO,hm,hM.diff hO,?_⟩
  rintro m ⟨hmem,hmo⟩ hn
  have h : (⟨m,hmem⟩ : M) ∈ g '' B := by rw [← heq]; exact hmo
  obtain ⟨t,ht,hg⟩ := h
  have hx : proj (s t.val) = m := (he t).symm.trans (congrArg Subtype.val hg)
  have ht0 : 0 ≤ t.val := t.val.property
  have ht' : 0 < t.val := lt_of_le_of_ne ht0 (fun he' => hn (by
      rw [← hx,← he',hs]))
  exact ⟨s t.val,hx,(hB ht ht').1,(hB ht ht').2⟩

private theorem real_endomorphism_topological_ring
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalRing (E →L[ℝ] E) := by
  infer_instance

attribute [local instance] real_endomorphism_topological_ring

/-- The orbit derivative is available for each ordinary slice of the protected
    ray. Its projected residual is zero for all real times by the label test. -/
private theorem ordinary_windows_on_the_protected_piece.{z,yu,ku} :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X) (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let R := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J;
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1;
    let G := fun (p : W × ℝ) (z : X) => a p.1 (R p.2 z);
    let j := (2 : ℝ) • J;

    ∀ {Q : Type v} {Y : Type w} {V : Type z} {K : Type yu} {Z : Type ku}
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (proj : X → Q) (M : Set Q) (π₀ : Y →L[ℝ] K) (F : X → Y),
    (∀ p z, proj (G p z) = proj z) →
    (∀ z, π₀ (F z) = 0 ↔ proj z ∈ M) →
    ∀ x : X, proj x ∈ M → DifferentiableAt ℝ F x →
      Function.Surjective (π₀.comp (fderiv ℝ F x)) →
    ∀ (U : (W × ℝ) →L[ℝ] X) (R₀ : X →L[ℝ] V),
      (∀ p, U p = B p.1 x - d p.1 + p.2 • j x) →
      (∀ z, ∃! p, z - U p ∈ R₀.ker) →
      let D := (π₀.comp (fderiv ℝ F x)).comp R₀.ker.subtypeL
      D.IsFredholm → D.index = 1 →
      ∀ T : R₀.ker × Z → K, ContDiffAt ℝ 1 T (0,0) →
        (∀ v : R₀.ker, T (v,0) = π₀ (F (x+v.val))) →
        ∀ᶠ t in 𝓝 ((0:R₀.ker),(0:Z)),
          let A := (fderiv ℝ T t).comp (ContinuousLinearMap.inl ℝ R₀.ker Z)
          Function.Surjective A ∧ A.IsFredholm ∧ A.index = 1 := by
  intro W X _ _ _ _ _ d B P J H hH R a G j Q Y V K Z _ _ _ _ _ _ _ _ _
    proj M π₀ F hproj hlabels x hx hF hsurj U R₀ hU hsplit
  obtain ⟨hz,_,_,_,_,_,_,_,_,hderiv⟩ :=
    the_physical_affine_exponential_and_double_angle_have_one_orbit_derivative
      W X d B P J H hH
  apply ordinary_window_without_extra_directions (Z := Z) F x hF π₀ hsurj R₀ U
    (fun p t => G (t • p) x) hsplit
  intro p
  refine ⟨by rw [zero_smul]; exact hz x,?_,?_⟩
  · rw [hU]
    exact (hderiv p).2.2 x
  · exact Eventually.of_forall (fun t => (hlabels (G (t • p) x)).mpr (by rw [hproj (t • p) x]; exact hx))

/-- Equal labels are related by a single high action. The small window used to
    splice the zero set may be strictly smaller than the smooth extension window.
    Only one free representative of each non-basepoint label is needed. -/
theorem zero_labels_and_free_representatives :
    ∀ {X : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Q]
      (proj : X → Q) (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y),
    Function.Surjective proj → IsOpenMap proj →
    (∀ x y, proj x = proj y → ∃ F, Ad F ∧ F x = y) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    ∀ (f : X → Y) (Old : Set Q),
    (∀ x, f x = 0 ↔ proj x ∈ Old) →
    (∀ F, Ad F → ∀ x, A F (f x) = f (F x)) →
    ∀ free : X → Prop, (∀ x, f x = 0 → proj x ≠ proj 0 → free x) →
    ∀ H : X → Prop, H 0 →
    ∀ O : Set X, IsOpen O → ∀ ret : X → X, ContinuousOn ret O →
    (∀ x ∈ O, H (ret x) ∧ proj (ret x) = proj x ∧ (H x → ret x = x)) →
    ∀ U : Set Q, Old ⊆ U → proj '' O ⊆ U →
    ∀ r : ℝ, 0 < r → Metric.closedBall (0:X) r ⊆ O →
    ∀ D : Set X, (∀ z ∈ Metric.closedBall (0:X) r, H z → z ∈ D) →
    (∀ x ∈ D, H x) →
    ∀ g G : X → Y,
    (∀ F, Ad F → ∀ z ∈ D, G (F z) = A F (g z)) →
    (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) →
    (∀ F, Ad F → ∀ z, G (F z) = A F (G z)) →
    (∀ z ∈ D, G z = g z) →
    (∀ z ∈ D, r ≤ ‖z‖ → g z = 0) →
    (∀ z ∈ D, ¬free z → g z = 0) →
    ∀ L : X → Y, (∀ z, L z = 0 → H z) →
    (∀ z, H z → f z + g z = L z) →
    ∃ W : Set Q, IsOpen W ∧ proj 0 ∈ W ∧
      (∀ x, proj x ∉ W → G x = 0) ∧
      let K := {x | x ∈ Metric.closedBall (0:X) r ∧ L x = 0}
      let M := (Old \ W) ∪ proj '' K
      M ⊆ U ∧
      (∀ x, f x + G x = 0 ↔ proj x ∈ M) ∧
      (∀ x ∈ K, f x + G x = 0 ∧ (proj x ≠ proj 0 → free x)) ∧
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ f x + G x = 0 ∧ free x) := by
  intro X Y Q _ _ _ _ proj Ad A hsurj ho hmove hπ f Old hold hf free hfro H h0
    O hO ret hc hret U hOld hOU r hr hsmall D hsub hD g G hdesc hmiss hG hown hout
    haxis L hker hdiag
  let C := Metric.closedBall (0:X) r
  let D₀ := {x : X | x ∈ C ∧ H x}
  obtain ⟨W,hW,hz,hwin,hcontains⟩ := base_window proj ho O hO ret hc H h0 hret r hr hsmall
  have hsup (x : X) (hx : x ∈ D) (hn : proj x ∉ W) : g x = 0 :=
    hout x hx (le_of_not_gt (fun h => hn (hcontains x (hD x hx) h)))
  have hoff := support_from_slice proj Ad A hπ D g G hdesc hmiss W hsup
  have horbit (x y : X) (he : proj x = proj y) (hx : f x + G x = 0) :
      f y + G y = 0 := by
    obtain ⟨F,hF,rfl⟩ := hmove x y he
    rw [hG F hF,← hf F hF,← map_add,hx,map_zero]
  have hsol (x : X) (hx : x ∈ D₀) : f x + G x = 0 ↔ L x = 0 := by
    rw [hown x (hsub x hx.1 hx.2),hdiag x hx.2]
  have heq := exact_surgery_zero_labels proj f G L Old W D₀ C hold horbit hoff hwin
    (fun _ hx => hx.1) (fun x hx hz' => ⟨hx,hker x hz'⟩) hsol
  let K := {x | x ∈ C ∧ L x = 0}
  have hloc (x : X) (hx : x ∈ K) : f x + G x = 0 ∧ (proj x ≠ proj 0 → free x) := by
    have he : H x := hker x hx.2
    have hs := (hsol x ⟨hx.1,he⟩).mpr hx.2
    refine ⟨hs,?_⟩
    intro hn
    by_contra hnf
    have hd := hsub x hx.1 he
    rw [hown x hd,haxis x hd hnf,add_zero] at hs
    exact hnf (hfro x hs hn)
  refine ⟨W,hW,hz,hoff,?_,heq,hloc,?_⟩
  · rintro m (h | ⟨x,hx,rfl⟩)
    · exact hOld h.1
    · exact hOU ⟨x,hsmall hx.1,rfl⟩
  · rintro m (h | ⟨x,hx,rfl⟩) hn
    · obtain ⟨x,hx⟩ := hsurj m
      have hs := (hold x).mpr (by rw [hx]; exact h.1)
      have ho' := hoff x (by rw [hx]; exact h.2)
      exact ⟨x,hx,by rw [ho',hs,add_zero],hfro x hs (by rw [hx]; exact hn)⟩
    · exact ⟨x,rfl,(hloc x hx).1,(hloc x hx).2 hn⟩

private theorem checkedExpected :
  ∀ {X : Type u} {Y : Type v} {Q : Type w}
      [NormedAddCommGroup X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Q]
      (proj : X → Q) (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y),
    Function.Surjective proj → IsOpenMap proj →
    (∀ x y, proj x = proj y → ∃ F, Ad F ∧ F x = y) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    ∀ (f : X → Y) (Old : Set Q),
    (∀ x, f x = 0 ↔ proj x ∈ Old) →
    (∀ F, Ad F → ∀ x, A F (f x) = f (F x)) →
    ∀ free : X → Prop, (∀ x, f x = 0 → proj x ≠ proj 0 → free x) →
    ∀ H : X → Prop, H 0 →
    ∀ O : Set X, IsOpen O → ∀ ret : X → X, ContinuousOn ret O →
    (∀ x ∈ O, H (ret x) ∧ proj (ret x) = proj x ∧ (H x → ret x = x)) →
    ∀ U : Set Q, Old ⊆ U → proj '' O ⊆ U →
    ∀ r : ℝ, 0 < r → Metric.closedBall (0:X) r ⊆ O →
    ∀ D : Set X, (∀ z ∈ Metric.closedBall (0:X) r, H z → z ∈ D) →
    (∀ x ∈ D, H x) →
    ∀ g G : X → Y,
    (∀ F, Ad F → ∀ z ∈ D, G (F z) = A F (g z)) →
    (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ D, F z = x) → G x = 0) →
    (∀ F, Ad F → ∀ z, G (F z) = A F (G z)) →
    (∀ z ∈ D, G z = g z) →
    (∀ z ∈ D, r ≤ ‖z‖ → g z = 0) →
    (∀ z ∈ D, ¬free z → g z = 0) →
    ∀ L : X → Y, (∀ z, L z = 0 → H z) →
    (∀ z, H z → f z + g z = L z) →
    ∃ W : Set Q, IsOpen W ∧ proj 0 ∈ W ∧
      (∀ x, proj x ∉ W → G x = 0) ∧
      let K := {x | x ∈ Metric.closedBall (0:X) r ∧ L x = 0}
      let M := (Old \ W) ∪ proj '' K
      M ⊆ U ∧
      (∀ x, f x + G x = 0 ↔ proj x ∈ M) ∧
      (∀ x ∈ K, f x + G x = 0 ∧ (proj x ≠ proj 0 → free x)) ∧
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ f x + G x = 0 ∧ free x) := zero_labels_and_free_representatives.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalOneFreeRepresentativeProtectsEveryOrdinaryWindow

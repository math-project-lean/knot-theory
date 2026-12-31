import KnotHolonomy.ProofExecution20261113.OriginalOneGaugeRegularityBoundControlsBothTheFullVelocityOperatorAndEveryActualFrameChange
import KnotHolonomy.ProofExecution20261113.OriginalTrueCoreLimitsInTheMovingFramesInheritTheTranslatedRectangularEstimateOnEveryTimePiece
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113
open OriginalOneGaugeRegularityBoundControlsBothTheFullVelocityOperatorAndEveryActualFrameChange OriginalTrueCoreLimitsInTheMovingFramesInheritTheTranslatedRectangularEstimateOnEveryTimePiece OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges
open private read_the_endpoint_indices from KnotHolonomy.ProofExecution20261113.OriginalTheActualCorrectedPathHasOneSpatialEstimateFromItsLocalFieldsAndBothEndpointGauges
set_option maxHeartbeats 825000000
set_option maxRecDepth 148000
set_option synthInstance.maxHeartbeats 6100000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTransportLimitHasBothFirstDerivativesAndTheThirdIncrementAcrossEveryChartChange

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 380000

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H]

private def Three (K : Set E) (C : ℝ) (f : E → H) : Prop :=
  let d := fun (x y h : E) => (f (x+h) - f x) - (f (y+h) - f y)
  ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
    x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
    x+v+h ∈ K → y+v+h ∈ K →
    ‖d (x+v) (y+v) h - d x y h‖ ≤ C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))

private def Regular (K : Set E) (M : ℝ) (f : E → H) : Prop :=
  (∀ x ∈ K, ∀ h : E, x+h ∈ K → ‖f (x+h) - f x‖ ≤ M * ‖h‖) ∧
  (∀ x ∈ K, ∀ h k : E, x+h ∈ K → x+k ∈ K → x+k+h ∈ K →
    ‖(f (x+k+h) - f (x+k)) - (f (x+h) - f x)‖ ≤ M * (‖h‖ * ‖k‖)) ∧ Three K M f

private theorem finite_bound (N : ℕ) (P : ℕ → ℝ → Prop)
    (h : ∀ j ≤ N, ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, c ≤ m → P j m) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, c ≤ m → ∀ j ≤ N, P j m := by
  induction N with
  | zero =>
    obtain ⟨c,hc,hp⟩ := h 0 le_rfl
    refine ⟨c,hc,?_⟩
    intro m hm j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact hp m hm
  | succ n ih =>
    obtain ⟨c,hc,hp⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    obtain ⟨d,hd,hq⟩ := h (n+1) le_rfl
    refine ⟨max c d,hc.trans_le (le_max_left _ _),?_⟩
    intro m hm j hj
    rcases Nat.eq_or_lt_of_le hj with he | hlt
    · rw [he]
      exact hq m ((le_max_right _ _).trans hm)
    · exact hp m ((le_max_left _ _).trans hm) j (Nat.le_of_lt_succ hlt)

private theorem on_slice {K : Set E} {I : Set ℝ} {r : ℝ} (hr : r ∈ I) {L : ℝ}
    {f : E × ℝ → (E × ℝ) →L[ℝ] Matrix2}
    (hf : Regular (K ×ˢ I) L f) :
    Regular K L (fun x => f (x,r) (0,1)) := by
  let a := fun x : E => (x,r)
  let b := fun h : E => (h,(0 : ℝ))
  have ha : ∀ x ∈ K, a x ∈ K ×ˢ I := fun _ hx => ⟨hx,hr⟩
  have hab : ∀ x h : E, a x + b h = a (x+h) := by
    intro x h
    change (x+h,r+(0 : ℝ)) = (x+h,r)
    rw [add_zero]
  have hn : ∀ h : E, ‖b h‖ = ‖h‖ := by
    intro h
    change max ‖h‖ ‖(0 : ℝ)‖ = ‖h‖
    rw [norm_zero,max_eq_left (norm_nonneg _)]
  have hd : ∀ x y : E, dist (a x) (a y) = dist x y := by
    intro x y
    change max (dist x y) (dist r r) = dist x y
    rw [dist_self,max_eq_left dist_nonneg]
  have ev : ∀ {u : (E × ℝ) →L[ℝ] Matrix2} {m : ℝ}, ‖u‖ ≤ m → ‖u (0,1)‖ ≤ m := by
    intro u m hm
    apply le_trans _ hm
    simpa [Prod.norm_def] using u.le_opNorm (0,1)
  refine ⟨?_,?_,?_⟩
  · intro x hx h hh
    have hh' := hf.1 _ (ha x hx) (b h) (by rw [hab]; exact ha _ hh)
    rw [hab,hn] at hh'
    have hval := ev hh'
    exact hval
  · intro x hx h k hh hk hkh
    have hh' := hf.2.1 _ (ha x hx) (b h) (b k)
      (by rw [hab]; exact ha _ hh) (by rw [hab]; exact ha _ hk)
      (by rw [hab,hab]; exact ha _ hkh)
    simp only [hab,hn] at hh'
    have hval := ev hh'
    exact hval
  · intro x hx y hy h v hv hh hi hj hk hu hw
    have hh' := hf.2.2 _ (ha x hx) _ (ha y hy) (b h) (b v)
      (by rw [hn]; exact hv)
      (by rw [hab]; exact ha _ hh) (by rw [hab]; exact ha _ hi)
      (by rw [hab]; exact ha _ hj) (by rw [hab]; exact ha _ hk)
      (by rw [hab,hab]; exact ha _ hu) (by rw [hab,hab]; exact ha _ hw)
    simp only [hab,hn,hd] at hh'
    have hval := ev hh'
    exact hval

end


theorem the_actual_limit_of_the_path_in_the_two_endpoint_frames_has_the_complete_estimates_from_the_chosen_second_order_rows :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (N : ℕ) (L : ℝ), 0 ≤ L →
    ∀ (K : Set E), IsCompact K → Convex ℝ K →
    let I₀ := Icc (0 : ℝ) 1
    let K₀ := K ×ˢ I₀
    ∀ (Z : ℕ → Set (E × ℝ)) (q : ℕ → E × ℝ → F)
      (P : ℕ → (E × ℝ) × H → (E × ℝ) →L[ℝ] Matrix2),
    (∀ j ≤ N, IsOpen (Z j) ∧ K₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (q j) (Z j) ∧ ContDiffOn ℝ ∞ (P j) (Z j ×ˢ Set.univ)) →
    ∀ (Ω : ℕ → Set E) (q₀ q₁ : ℕ → E → F) (P₀ P₁ : ℕ → E × H → E →L[ℝ] Matrix2),
    (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContDiffOn ℝ ∞ (q₀ j) (Ω j) ∧ ContDiffOn ℝ ∞ (q₁ j) (Ω j) ∧
      ContDiffOn ℝ ∞ (P₀ j) (Ω j ×ˢ Set.univ) ∧ ContDiffOn ℝ ∞ (P₁ j) (Ω j ×ˢ Set.univ)) →
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ J : Set E,
    (∀ x ∈ J, ∀ h : E, ‖h‖ ≤ 2*d → x + h ∈ K) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (W : Set F) (p : ℝ) (a : F → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let control := fun (W : Set F) (a : F → H) =>
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
      ∀ w : ℕ → F → H, (∀ j ≤ N, control (q j '' K₀) (w j)) →
      let A := fun j (x : E) (r : ℝ) => P j ((x,r), w j (q j (x,r))) (0,1)
      ∀ t : ℕ → ℝ,
    let speed := fun j => t (j+1) - t j
    let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
    t 0 = 0 → t (N+1) = 1 →
    (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) →
      ∀ (B D : E → SU2) (F₀ : ℕ → E → ℝ → SU2) (R : E → ℝ → Matrix2),
      let U₀ : ℕ → E → SU2 := fun k => Nat.casesOn k B (fun j x => F₀ j x 1)
      let V₀ : ℕ → E → SU2 := fun k x => if k ≤ N then F₀ k x 0 else D x
      (∀ k ≤ N+1,
        ∃ (a b : F → H) (R₀ : E → E → Matrix2),
          control (q₀ k '' K) a ∧ control (q₁ k '' K) b ∧
          ∀ x ∈ K,
            let u := fun y => ((U₀ k y).val : Matrix2)
            let v := fun y => ((V₀ k y).val : Matrix2)
            DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
            ∀ h : E,
              fderiv ℝ u x h = u x * R₀ x h - P₀ k (x, a (q₀ k x)) h * u x ∧
              fderiv ℝ v x h = v x * R₀ x h - P₁ k (x, b (q₁ k x)) h * v x) →
      let g := fun j x r => ((F₀ j x r).val : Matrix2)
      (∀ j ≤ N, ∀ x ∈ K, ∀ r ∈ I₀, HasDerivWithinAt (g j x)
        (g j x r * (speed j • R x (s j r)) - A j x r * g j x r) I₀ r) →
    ∀ (δ : ℕ → ℝ) (P₂ U : ℕ → E → ℝ → Matrix2),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, ∀ x ∈ K, U n x 0 = 1 ∧ ∀ r ∈ I₀, U n x r ∈ SU2 ∧
      HasDerivWithinAt (U n x) (-(P₂ n x r * U n x r)) I₀ r) →
    (∀ n, ∀ x ∈ K, ∀ r ∈ I₀, ‖P₂ n x r - R x r‖ ≤ δ n) →
    let Y := fun n x => ((D x).val : Matrix2) * U n x 1 * star ((B x).val : Matrix2)
    ∃ f : E → Matrix2,
      (∀ x ∈ K, Tendsto (fun n => Y n x) atTop (𝓝 (f x))) ∧
      (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y) ∧
      (∀ x ∈ J, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ C) ∧
      (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * dist x y) ∧
      third C f := by
  intro E F H _ _ _ _ _ _ _ _ _ N L hL K hc hv I₀ K₀ Z q P hchart
    Ω q₀ q₁ P₀ P₁ hend d hd
  let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
      (W : Set F) (p : ℝ) (a : F → J) =>
    (∀ x ∈ W, ‖a x‖ ≤ L) ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
    (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
    ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
  let control := fun (W : Set F) (a : F → H) =>
    controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
  let pieces := fun (j : ℕ) (m : ℝ) =>
    ∀ w : F → H, control (q j '' K₀) w →
      ∀ r ∈ I₀, Regular K m (fun x => P j ((x,r), w (q j (x,r))) (0,1))
  have hpieces : ∀ j ≤ N, ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, c ≤ m → pieces j m := by
    intro j hj
    obtain ⟨ho,hs,hq,hP⟩ := hchart j hj
    have hc₀ : IsCompact K₀ := hc.prod isCompact_Icc
    have hv₀ : Convex ℝ K₀ := hv.prod (convex_Icc _ _)
    obtain ⟨c,hc',hread⟩ :=
      the_same_second_order_fields_give_three_uniform_increments_for_the_velocity_and_the_frame_change_with_no_original_derivative_bound
        (Z j) K₀ ho hc₀ hv₀ hs (q j) (q j) (P j) (P j) hq hq hP hP L hL
    refine ⟨c,hc',?_⟩
    intro m hm w hw r hr
    exact on_slice (f := fun z => P j (z,w (q j z))) hr (hread m hm w w hw hw).1
  let ends := fun (j : ℕ) (m : ℝ) =>
    ∀ a b : F → H, control (q₀ j '' K) a → control (q₁ j '' K) b →
    ∀ (U V : E → SU2) (R : E → E → Matrix2),
    let u := fun x => ((U x).val : Matrix2)
    let v := fun x => ((V x).val : Matrix2)
    (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
      ∀ w : E, fderiv ℝ u x w = u x * R x w - P₀ j (x,a (q₀ j x)) w * u x ∧
        fderiv ℝ v x w = v x * R x w - P₁ j (x,b (q₁ j x)) w * v x) →
      Regular K m (fun x => v x * star (u x))
  have hends : ∀ j ≤ N+1, ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, c ≤ m → ends j m := by
    intro j hj
    obtain ⟨ho,hs,ha,hb,hp,ht⟩ := hend j hj
    obtain ⟨c,hc',hread⟩ :=
      the_same_second_order_fields_give_three_uniform_increments_for_the_velocity_and_the_frame_change_with_no_original_derivative_bound
        (Ω j) K ho hc hv hs (q₀ j) (q₁ j) (P₀ j) (P₁ j) ha hb hp ht L hL
    refine ⟨c,hc',?_⟩
    intro m hm a b ha' hb'
    exact (hread m hm a b ha' hb').2
  obtain ⟨c,hc',hpcs⟩ := finite_bound N pieces hpieces
  obtain ⟨e,he,hjumps⟩ := finite_bound (N+1) ends hends
  let M := max c e
  have hm : 0 ≤ M := hc'.le.trans (le_max_left _ _)
  obtain ⟨p,hp,base⟩ :=
    smooth_local_reads_and_the_original_gauge_equations_give_the_uniform_holder_and_derivative_estimates_of_the_complete_path
      N 1 L zero_lt_one le_rfl hL K hc hv Z q P hchart Ω q₀ q₁ P₀ P₁ hend d hd
  obtain ⟨u,hu,transp⟩ :=
    the_limit_in_the_two_actual_frames_has_the_third_increment_of_the_local_coefficients_and_jumps
      (E := E) N M hm
  let C := max 1 (max p u)
  have hC : 1 ≤ C := le_max_left _ _
  have hpC : p ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have huC : u ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro J hbuffer controlled' control' diff third w hw A t speed s ht₀ ht₁ ht
    B D F₀ R U₀ V₀ hframe g hg δ P₂ U hδ hlim hU hP Y
  have hall : ∀ k ≤ N+1, Regular K M (fun x => (V₀ k x).val * star (U₀ k x).val) := by
    intro k hk
    obtain ⟨a,b,R₀,ha,hb,heq⟩ := hframe k hk
    exact hjumps M (le_max_right _ _) k hk a b ha hb (U₀ k) (V₀ k) R₀ heq
  obtain ⟨hQ,hG⟩ := read_the_endpoint_indices N B D F₀ (Regular K M) hall
  have hcore := base J True hbuffer w
    (fun j hj => ⟨(hw j hj).1.1,(hw j hj).1.2.1,fun _ => (hw j hj).1.2.2⟩)
    t ht₀ ht₁ ht B D F₀ R
    (fun k hk => by
      obtain ⟨a,b,R₀,ha,hb,heq⟩ := hframe k hk
      exact ⟨a,b,R₀,⟨ha.1.1,ha.1.2.1,fun _ => ha.1.2.2⟩,
        ⟨hb.1.1,hb.1.2.1,fun _ => hb.1.2.2⟩,heq⟩)
    hg δ P₂ U hδ hlim hU hP
  obtain ⟨f,hf,hb,hi,hnext⟩ := hcore
  obtain ⟨hdf,hdi⟩ := hnext trivial
  have hthird := transp K t ht₀ ht₁ ht B D F₀ R A hg δ P₂ U hδ hlim hU hP hQ hG
    (fun j hj => hpcs M (le_max_left _ _) j hj (w j) (hw j hj)) f hf
  refine ⟨f,hf,fun x hx => (hb x hx).trans hC,?_,?_,?_,?_⟩
  · intro x hx y hy
    have h := hi x hx y hy
    rw [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hpC dist_nonneg)
  · intro x hx
    exact ⟨(hdf x hx).1,(hdf x hx).2.1.trans hpC⟩
  · intro x hx y hy
    have h := hdi x hx y hy
    rw [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hpC dist_nonneg)
  · intro x hx y hy h v hv hh hi' hj hk hu' hw'
    exact (hthird x hx y hy h v hv hh hi' hj hk hu' hw').trans
      (mul_le_mul_of_nonneg_right huC (by positivity))

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTransportLimitHasBothFirstDerivativesAndTheThirdIncrementAcrossEveryChartChange

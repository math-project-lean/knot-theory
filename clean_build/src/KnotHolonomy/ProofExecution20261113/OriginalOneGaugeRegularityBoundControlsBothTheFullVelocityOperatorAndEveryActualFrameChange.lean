import KnotHolonomy.ProofExecution20261113.OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement
import KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame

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
open OriginalOneMixedEstimateForTheInputToASmoothDerivativeGivesTheActualThirdIncrement OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters OriginalTwoUnitaryGaugesOfTheSameConnectionHaveAUniformDifferentiatedTransitionInTheCommonFrame
open private exact_rectangle from KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 805000000
set_option maxRecDepth 144000
set_option synthInstance.maxHeartbeats 5800000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGaugeRegularityBoundControlsBothTheFullVelocityOperatorAndEveryActualFrameChange

section
variable {E F H J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

private def Bound (K : Set E) (L p : ℝ) (a : E → H) : Prop :=
  (∀ x ∈ K, ‖a x‖ ≤ L) ∧
  (∀ x ∈ K, ∀ y ∈ K, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
  (∀ x ∈ K, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
  ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p

private def Mixed (K : Set E) (L : ℝ) (w : E → H) : Prop :=
  (∀ x ∈ K, ‖w x‖ ≤ L) ∧
  (∀ x ∈ K, ∀ y ∈ K, ‖w x - w y‖ ≤ L * dist x y) ∧
  ∀ x ∈ K, ∀ y ∈ K, ∀ v : E, ‖v‖ ≤ 1 → x+v ∈ K → y+v ∈ K →
    ‖(w (x+v) - w x) - (w (y+v) - w y)‖ ≤ L * (dist x y * ‖v‖ ^ (1/4 : ℝ))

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

variable {K Ω : Set E} {L D C M p : ℝ}

private theorem regular_of_three (hc : Convex ℝ K) {f : E → H}
    (hf : Bound K D 1 f) (ht : Three K C f) (hd : D ≤ M) (he : C ≤ M) :
    Regular K M f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx h hxh
    have h₁ := hf.2.1 _ hxh x hx
    rw [Real.rpow_one, dist_eq_norm, add_sub_cancel_left] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · intro x hx h k hh hk hkh
    have h₂ := exact_rectangle hc (fun z hz => (hf.2.2.1 z hz).1) hf.2.2.2 hx hh hk hkh
    rw [Real.rpow_one] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · intro x hx y hy h v hv hh hi hj hk hu hw
    exact (ht x hx y hy h v hv hh hi hj hk hu hw).trans
      (mul_le_mul_of_nonneg_right he (by positivity))

omit [NormedSpace ℝ E] [NormedSpace ℝ H] [NormedSpace ℝ J] in
private theorem mixed_pair {f : E → H} {g : E → J} (hf : Mixed K L f) (hg : Mixed K L g) :
    Mixed K L (fun x => (f x,g x)) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy v hv hxv hyv => ?_⟩
  · exact max_le (hf.1 x hx) (hg.1 x hx)
  · exact max_le (hf.2.1 x hx y hy) (hg.2.1 x hx y hy)
  · exact max_le (hf.2.2 x hx y hy v hv hxv hyv) (hg.2.2 x hx y hy v hv hxv hyv)

private theorem mixed_of_bound (hc : Convex ℝ K) (hL : 0 ≤ L) (hp : 1/4 ≤ p)
    {f : E → H} (hf : Bound K L p f) (hl : L ≤ D) : Mixed K D f := by
  refine ⟨fun x hx => (hf.1 x hx).trans hl, ?_, ?_⟩
  · intro x hx y hy
    have hd : ∀ z ∈ K, HasFDerivWithinAt f (fderiv ℝ f z) K z :=
      fun z hz => (hf.2.2.1 z hz).1.hasFDerivWithinAt
    rw [dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (fun z hz => (hf.2.2.1 z hz).2.trans hl) hy hx
  · intro x hx y hy v hv hxv hyv
    have he : y + (x-y) = x := by abel
    have hr := exact_rectangle (h := x-y) (k := v) hc
      (fun z hz => (hf.2.2.1 z hz).1) hf.2.2.2 hy (by rwa [he]) hyv
      (by rw [add_right_comm, he]; exact hxv)
    rw [add_right_comm y v (x-y), he, sub_sub_sub_comm, ← dist_eq_norm x y] at hr
    have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg v) hv
      (show (0 : ℝ) ≤ 1/4 by norm_num) hp
    exact hr.trans (mul_le_mul hl (mul_le_mul_of_nonneg_left hh dist_nonneg)
      (by positivity) (hL.trans hl))

private theorem graph_bound [FiniteDimensional ℝ H] (ho : IsOpen Ω) (hk : IsCompact K)
    (hc : Convex ℝ K) (hs : K ⊆ Ω) {q : E → F} {P : E × H → J}
    (hq : ContDiffOn ℝ ∞ q Ω) (hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ))
    (hp : 0 < p) (hp' : p ≤ 1) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : F → H, Bound (q '' K) L p a →
      let A := fun x => P (x,a (q x))
      Bound K D p A ∧ ∀ x ∈ K, fderiv ℝ A x = (fderiv ℝ P (x,a (q x))).comp
        ((ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ a (q x)).comp (fderiv ℝ q x))) := by
  obtain ⟨d,hd,read⟩ :=
    the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates
      Ω K ho hk hc hs q P hq hP p L hp hp' hL
  refine ⟨d,hd,?_⟩
  intro a ha
  obtain ⟨hv,hi,hj⟩ := read a ha.1 ha.2.1
  obtain ⟨hg,hh⟩ := hj ha.2.2.1 ha.2.2.2
  exact ⟨⟨hv,hi,fun x hx => ⟨(hg x hx).1,(hg x hx).2.2⟩,hh⟩,fun x hx => (hg x hx).2.1⟩

private def velocityRead (q : E → F) (P : E × H → J)
    (z : E × (H × (F →L[ℝ] H))) : E →L[ℝ] J :=
  (fderiv ℝ P (z.1,z.2.1)).comp
    ((ContinuousLinearMap.id ℝ E).prod (z.2.2.comp (fderiv ℝ q z.1)))

private theorem velocity_smooth (ho : IsOpen Ω) {q : E → F} {P : E × H → J}
    (hq : ContDiffOn ℝ ∞ q Ω) (hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (velocityRead q P) (Ω ×ˢ Set.univ) := by
  let S := Ω ×ˢ (Set.univ : Set (H × (F →L[ℝ] H)))
  have hp : ContDiffOn ℝ ∞ (fun z : E × (H × (F →L[ℝ] H)) => (z.1,z.2.1)) S :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  have ha : ContDiffOn ℝ ∞ (fun z : E × (H × (F →L[ℝ] H)) => z.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ P) (Ω ×ˢ Set.univ) :=
    hP.fderiv_of_isOpen (ho.prod isOpen_univ) (by simp)
  have hm : MapsTo (fun z : E × (H × (F →L[ℝ] H)) => (z.1,z.2.1)) S
      (Ω ×ˢ Set.univ) := fun _ hz => ⟨hz.1, Set.mem_univ _⟩
  have hdq : ContDiffOn ℝ ∞ (fderiv ℝ q) Ω := hq.fderiv_of_isOpen ho (by simp)
  have hproj : ContDiffOn ℝ ∞ Prod.fst S := contDiff_fst.contDiffOn
  let d := fun z : E × (H × (F →L[ℝ] H)) => z.2.2.comp (fderiv ℝ q z.1)
  have hs : ContDiffOn ℝ ∞ d S :=
    ha.clm_comp (hdq.comp hproj (fun _ hz => hz.1))
  have hb : ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.id ℝ E).prod (d z)) S := by
    have h₁ : ContDiffOn ℝ ∞ (fun _ => ContinuousLinearMap.inl ℝ E H) S := contDiffOn_const
    have h₂ : ContDiffOn ℝ ∞ (fun _ => ContinuousLinearMap.inr ℝ E H) S := contDiffOn_const
    have he : (fun z => (ContinuousLinearMap.id ℝ E).prod (d z)) =
        (fun z => ContinuousLinearMap.inl ℝ E H + (ContinuousLinearMap.inr ℝ E H).comp (d z)) := by
      funext z
      apply ContinuousLinearMap.ext
      intro t
      change (t, d z t) = (t + 0, 0 + d z t)
      rw [add_zero, zero_add]
    rw [he]
    exact h₁.add (h₂.clm_comp hs)
  exact (hd.comp hp hm).clm_comp hb

private theorem velocity_regular [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (ho : IsOpen Ω) (hk : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ Ω)
    {q : E → F} {P : E × H → J}
    (hq : ContDiffOn ℝ ∞ q Ω) (hP : ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ))
    (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M → ∀ a : F → H,
      Bound (q '' K) L 1 a → Bound (q '' K) L (1/4) a →
      Bound (q '' K) L (1/4) (fderiv ℝ a) →
      Regular K M (fun x => P (x,a (q x))) := by
  obtain ⟨d,hd,hA⟩ := graph_bound ho hk hc hs hq hP zero_lt_one le_rfl hL
  have hp : 0 < (1/4 : ℝ) := by norm_num
  have hp' : (1/4 : ℝ) ≤ 1 := by norm_num
  obtain ⟨u,hu,hU⟩ := graph_bound ho hk hc hs hq
    (P := fun z : E × H => z.2) contDiff_snd.contDiffOn hp hp' hL
  obtain ⟨v,hv,hV⟩ := graph_bound ho hk hc hs hq
    (P := fun z : E × (F →L[ℝ] H) => z.2) contDiff_snd.contDiffOn hp hp' hL
  obtain ⟨c,hc',read⟩ :=
    a_smooth_read_of_values_with_bounded_rectangles_as_the_true_derivative_gives_uniform_translated_increments
      Ω K ho hk hc hs (velocityRead q P) (velocity_smooth ho hq hP) (max u v)
      (hu.le.trans (le_max_left _ _))
  refine ⟨max d c,hd.trans_le (le_max_left _ _),?_⟩
  intro M hM a ha hb he
  obtain ⟨hbA,heA⟩ := hA a ha
  have hi := mixed_pair
    (mixed_of_bound hc hu.le le_rfl (hU a hb).1 (le_max_left u v))
    (mixed_of_bound hc hv.le le_rfl (hV _ he).1 (le_max_right u v))
  refine regular_of_three (C := c) hc hbA ?_ (le_trans (le_max_left _ _) hM)
    (le_trans (le_max_right _ _) hM)
  refine read (fun x => (a (q x), fderiv ℝ a (q x))) hi (fun x => P (x,a (q x))) ?_
  intro x hx
  have hdA := (hbA.2.2.1 x hx).1
  rw [heA x hx] at hdA
  exact hdA

private abbrev Fields (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Matrix2 × ((E →L[ℝ] Matrix2) × (E →L[ℝ] Matrix2))

private def frameRead (z : E × Fields E) : E →L[ℝ] Matrix2 :=
  (matrixLeftMultiplication z.2.1).comp z.2.2.1 -
  (matrixLeftMultiplication.flip z.2.1).comp z.2.2.2

private theorem frame_smooth :
    ContDiffOn ℝ ∞ (frameRead (E := E)) (Ω ×ˢ Set.univ) := by
  have hg : ContDiff ℝ ∞ (fun z : E × Fields E => z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun z : E × Fields E => z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ (fun z : E × Fields E => z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (((matrixLeftMultiplication.contDiff.comp hg).clm_comp ha).sub
    ((matrixLeftMultiplication.flip.contDiff.comp hg).clm_comp hb)).contDiffOn

private theorem apply_bound {A : E → E →L[ℝ] Matrix2} (ha : Bound K L 1 A) (hl : L ≤ D) :
    (∀ x ∈ K, ∀ w : E, ‖A x w‖ ≤ D * ‖w‖) ∧
    (∀ x ∈ K, ∀ y ∈ K, ∀ w : E, ‖A x w - A y w‖ ≤ D * dist x y ^ (1 : ℝ) * ‖w‖) := by
  refine ⟨fun x hx w => ((A x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((ha.1 x hx).trans hl) (norm_nonneg _)), ?_⟩
  intro x hx y hy w
  exact ((A x - A y).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((ha.2.1 x hx y hy).trans (mul_le_mul_of_nonneg_right hl (by positivity))) (norm_nonneg _))

private theorem frame_regular [FiniteDimensional ℝ E]
    (ho : IsOpen Ω) (hk : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ Ω)
    (hL : 0 < L) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M →
      ∀ A B : E → E →L[ℝ] Matrix2, Bound K L 1 A → Bound K D 1 B →
      ∀ (U V : E → SU2) (R : E → E → Matrix2),
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ w : E, fderiv ℝ u x w = u x * R x w - A x w * u x ∧
          fderiv ℝ v x w = v x * R x w - B x w * v x) →
        Regular K M G := by
  obtain ⟨d,hd,readG⟩ :=
    the_actual_relative_frame_has_one_holder_derivative_bound_independent_of_the_original_connection
      (E := E) 1 (max L D) zero_lt_one le_rfl (hL.le.trans (le_max_left _ _))
  let e := max 1 d
  let l := max e (max L D)
  have hde : d ≤ e := le_max_right _ _
  have he : 0 ≤ e := hd.le.trans hde
  have hel : e ≤ l := le_max_left _ _
  have hl : max L D ≤ l := le_max_right _ _
  obtain ⟨c,hc',read⟩ :=
    a_smooth_read_of_values_with_bounded_rectangles_as_the_true_derivative_gives_uniform_translated_increments
      Ω K ho hk hc hs frameRead frame_smooth l (he.trans hel)
  refine ⟨max e c,hc'.trans_le (le_max_right _ _),?_⟩
  intro M hM A B ha hb U V R u v G h
  have ax := apply_bound ha (le_max_left L D)
  have bx := apply_bound hb (le_max_right L D)
  obtain ⟨hg,hi⟩ := readG K hc U V R (fun x w => A x w) (fun x w => B x w) h
    (fun x hx w => ⟨ax.1 x hx w,bx.1 x hx w⟩)
    (fun x hx y hy w => ⟨ax.2 x hx y hy w,bx.2 x hx y hy w⟩)
  have bg : Bound K e 1 G :=
    ⟨fun x hx => (hg x hx).2.1.trans (le_max_left _ _),
     fun x hx y hy => (hi x hx y hy).2.1.trans (mul_le_mul_of_nonneg_right hde (by positivity)),
     fun x hx => ⟨(hg x hx).2.2.1,(hg x hx).2.2.2.1.trans hde⟩,
     fun x hx y hy => (hi x hx y hy).2.2.trans (mul_le_mul_of_nonneg_right hde (by positivity))⟩
  have hp : (1/4 : ℝ) ≤ 1 := by norm_num
  have hm := mixed_pair (mixed_of_bound hc he hp bg hel)
    (mixed_pair (mixed_of_bound hc hL.le hp ha ((le_max_left L D).trans hl))
      (mixed_of_bound hc hD.le hp hb ((le_max_right L D).trans hl)))
  refine regular_of_three (C := c) hc bg ?_ (le_trans (le_max_left _ _) hM)
    (le_trans (le_max_right _ _) hM)
  refine read (fun x => (G x,A x,B x)) hm G ?_
  intro x hx
  have eq : fderiv ℝ G x = frameRead (x,G x,A x,B x) := by
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ G x w =
      matrixLeftMultiplication (G x) (A x w) - matrixLeftMultiplication (B x w) (G x)
    rw [matrixLeftMultiplication_apply,matrixLeftMultiplication_apply]
    exact (hg x hx).2.2.2.2 w
  rw [← eq]
  exact (bg.2.2.1 x hx).1

end


theorem the_same_second_order_fields_give_three_uniform_increments_for_the_velocity_and_the_frame_change_with_no_original_derivative_bound :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (q r : E → F) (P T : E × H → E →L[ℝ] Matrix2),
      ContDiffOn ℝ ∞ q Ω → ContDiffOn ℝ ∞ r Ω →
      ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) → ContDiffOn ℝ ∞ T (Ω ×ˢ Set.univ) →
    ∀ L : ℝ, 0 ≤ L →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (W : Set F) (p : ℝ) (a : F → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let control := fun (W : Set F) (a : F → H) =>
      controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
    let diff₀ := fun (f : E → (E →L[ℝ] Matrix2)) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third₀ := fun (C : ℝ) (f : E → (E →L[ℝ] Matrix2)) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff₀ f (x+v) (y+v) h - diff₀ f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let reg₀ := fun (L : ℝ) (f : E → (E →L[ℝ] Matrix2)) =>
      (∀ x ∈ K, ∀ h : E, x+h ∈ K → ‖f (x+h) - f x‖ ≤ L * ‖h‖) ∧
      (∀ x ∈ K, ∀ h k : E, x+h ∈ K → x+k ∈ K → x+k+h ∈ K →
        ‖diff₀ f (x+k) x h‖ ≤ L * (‖h‖ * ‖k‖)) ∧ third₀ L f
    let diff := fun (f : E → Matrix2) (x y h : E) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (C : ℝ) (f : E → Matrix2) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : E, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    let reg := fun (L : ℝ) (f : E → Matrix2) =>
      (∀ x ∈ K, ∀ h : E, x+h ∈ K → ‖f (x+h) - f x‖ ≤ L * ‖h‖) ∧
      (∀ x ∈ K, ∀ h k : E, x+h ∈ K → x+k ∈ K → x+k+h ∈ K →
        ‖diff f (x+k) x h‖ ≤ L * (‖h‖ * ‖k‖)) ∧ third L f
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M →
      ∀ (a b : F → H), control (q '' K) a → control (r '' K) b →
      let A := fun x => P (x, a (q x))
      let B := fun x => T (x, b (r x))
      reg₀ M A ∧
      ∀ (U V : E → SU2) (R : E → E → Matrix2),
      let u := fun x => (U x : Matrix2)
      let v := fun x => (V x : Matrix2)
      let G := fun x => v x * star (u x)
      (∀ x ∈ K, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x ∧
        ∀ w : E, fderiv ℝ u x w = u x * R x w - A x w * u x ∧
          fderiv ℝ v x w = v x * R x w - B x w * v x) →
        reg M G := by
  intro E F H _ _ _ _ _ _ _ _ _ Ω K ho hk hc hs q r P T hq hr hP hT L hL
    controlled control diff₀ third₀ reg₀ diff third reg
  obtain ⟨d,hd,hA⟩ := graph_bound ho hk hc hs hq hP zero_lt_one le_rfl hL
  obtain ⟨e,he,hB⟩ := graph_bound ho hk hc hs hr hT zero_lt_one le_rfl hL
  obtain ⟨c,hc',hv⟩ := velocity_regular ho hk hc hs hq hP hL
  obtain ⟨s,hs',hg⟩ := frame_regular ho hk hc hs hd he
  refine ⟨max c s,hc'.trans_le (le_max_left _ _),?_⟩
  intro M hM a b ha hb A B
  exact ⟨hv M ((le_max_left _ _).trans hM) a ha.1 ha.2.1 ha.2.2,
    hg M ((le_max_right _ _).trans hM) A B (hA a ha.1).1 (hB b hb.1).1⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneGaugeRegularityBoundControlsBothTheFullVelocityOperatorAndEveryActualFrameChange

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set Filter
open scoped _root_.Topology NNReal
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero

universe u v w

def ExpectedActualParametricClosedBallContraction : Prop :=
  ∀ (P : Type u) [TopologicalSpace P]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f : P → X → X) (z : X) (r : ℝ) (q : ℝ≥0),
    0 ≤ r → q < 1 →
    (∀ p, MapsTo (f p) (Metric.closedBall z r) (Metric.closedBall z r)) →
    (∀ p, LipschitzOnWith q (f p) (Metric.closedBall z r)) →
    (∀ x ∈ Metric.closedBall z r, Continuous (fun p => f p x)) →
    ∃ s : P → X, Continuous s ∧
      (∀ p, s p ∈ Metric.closedBall z r) ∧
      (∀ p, f p (s p) = s p) ∧
      (∀ p x, x ∈ Metric.closedBall z r → f p x = x → x = s p) ∧
      ∀ p, (1 - (q : ℝ)) * ‖s p - z‖ ≤ ‖f p z - z‖

def ExpectedActualParameterFamilyHasLocalZeroWithSameInverse : Prop :=
  ∀ (P : Type u) [TopologicalSpace P]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P → X → Y) (D : P → X → (X →L[ℝ] Y)),
    Continuous (fun p : P × X => F p.1 p.2) →
    Continuous (fun p : P × X => D p.1 p.2) →
    (∀ p x, HasFDerivAt (F p) (D p x) x) →
    ∀ (p₀ : P) (x₀ : X) (K : Y →L[ℝ] X) (ε : ℝ),
      F p₀ x₀ = 0 →
      (D p₀ x₀).comp K = ContinuousLinearMap.id ℝ Y →
      K.comp (D p₀ x₀) = ContinuousLinearMap.id ℝ X →
      0 < ε →
      ∃ (U : Set P) (r : ℝ),
        IsOpen U ∧ p₀ ∈ U ∧ 0 < r ∧ r < ε ∧
        ∃ s : U → X, Continuous s ∧
          (∀ p : U, (p : P) = p₀ → s p = x₀) ∧
          (∀ p : U, ‖s p - x₀‖ ≤ r) ∧
          (∀ p : U, F p (s p) = 0) ∧
          (∀ (p : U) x, ‖x - x₀‖ ≤ r → F p x = 0 → x = s p) ∧
          ∀ p : U, ‖s p - x₀‖ ≤ 2 * ‖K (F p x₀)‖

theorem the_same_actual_closed_ball_contractions_have_a_continuous_fixed_point :
    ExpectedActualParametricClosedBallContraction.{u, v} := by
  intro P _ X _ _ _ f z r q hr hq hMaps hLip hParam
  let C := ↥(Metric.closedBall z r)
  let zC : C := ⟨z, Metric.mem_closedBall_self hr⟩
  let : Nonempty C := ⟨zC⟩
  let : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
  let g (p : P) (x : C) : C := ⟨f p x, hMaps p x.property⟩
  have hg (p : P) : ContractingWith q (g p) :=
    ⟨hq, fun x y => hLip p x.property y.property⟩
  let c (p : P) : C := (hg p).fixedPoint (g p)
  let s (p : P) : X := c p
  have hc (p : P) : g p (c p) = c p := (hg p).fixedPoint_isFixedPt
  have hs (p : P) : f p (s p) = s p := congrArg Subtype.val (hc p)
  have hMem (p : P) : s p ∈ Metric.closedBall z r := (c p).property
  have hPos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
  have hCompare (p p₀ : P) :
      dist (s p) (s p₀) ≤ dist (f p (s p₀)) (f p₀ (s p₀)) / (1 - (q : ℝ)) := by
    have h := (hg p).dist_fixedPoint_le (c p₀)
    change dist (s p₀) (s p) ≤ dist (s p₀) (f p (s p₀)) / (1 - (q : ℝ)) at h
    rw [dist_comm (s p₀) (s p), dist_comm (s p₀) (f p (s p₀))] at h
    rw [hs p₀]
    exact h
  have hContinuity : Continuous s := by
    refine continuous_iff_continuousAt.mpr fun p₀ => Metric.continuousAt_iff'.mpr ?_
    intro ε hε
    have hAt : ContinuousAt (fun p : P => f p (s p₀)) p₀ :=
      (hParam (s p₀) (hMem p₀)).continuousAt
    have hNear := Metric.continuousAt_iff'.mp hAt (ε * (1 - (q : ℝ))) (mul_pos hε hPos)
    filter_upwards [hNear] with p hp
    exact (hCompare p p₀).trans_lt ((div_lt_iff₀ hPos).mpr hp)
  refine ⟨s, hContinuity, hMem, hs, ?_, ?_⟩
  · intro p x hx hFixed
    have hxC : g p ⟨x, hx⟩ = (⟨x, hx⟩ : C) := Subtype.ext hFixed
    exact congrArg Subtype.val ((hg p).fixedPoint_unique hxC)
  · intro p
    have h := (hg p).dist_fixedPoint_le zC
    change dist z (s p) ≤ dist z (f p z) / (1 - (q : ℝ)) at h
    rw [dist_comm z (s p), dist_comm z (f p z), dist_eq_norm, dist_eq_norm] at h
    simpa only [mul_comm] using (le_div_iff₀ hPos).mp h

theorem the_same_actual_parameter_family_has_its_local_zero_with_the_same_inverse :
    ExpectedActualParameterFamilyHasLocalZeroWithSameInverse.{u, v, w} := by
  intro P _ X _ _ _ Y _ _ F D hF hD hDerivative p₀ x₀ K ε hZero hRight hLeft hε
  let T (p : P) (x : X) : X := x - K (F p x)
  let DT (p : P) (x : X) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - K.comp (D p x)
  have hDT : Continuous (fun z : P × X => DT z.1 z.2) :=
    continuous_const.sub (continuous_const.clm_comp hD)
  have hDTzero : DT p₀ x₀ = 0 := by simp only [DT, hLeft, sub_self]
  have hSmall : {z : P × X | ‖DT z.1 z.2‖ < (1 / 2 : ℝ)} ∈ 𝓝 (p₀, x₀) :=
    (isOpen_lt hDT.norm continuous_const).mem_nhds (by simp [hDTzero])
  obtain ⟨U₀, V, hU₀, hp₀, hV, hx₀, hUV⟩ := mem_nhds_prod_iff'.mp hSmall
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r < ε := (min_le_right ..).trans_lt (by linarith)
  have hrδ : r < δ := (min_le_left ..).trans_lt (by linarith)
  have hClosed : Metric.closedBall x₀ r ⊆ V := (Metric.closedBall_subset_ball hrδ).trans hBall
  have hCenter : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr.le
  let U₁ : Set P := {p | ‖K (F p x₀)‖ < r / 2}
  have hAtCenter : Continuous (fun p => K (F p x₀)) :=
    K.continuous.comp (hF.comp (continuous_id.prodMk continuous_const))
  have hU₁ : IsOpen U₁ := isOpen_lt hAtCenter.norm continuous_const
  have hp₁ : p₀ ∈ U₁ := by
    change ‖K (F p₀ x₀)‖ < r / 2
    rw [hZero, map_zero, norm_zero]
    positivity
  let U : Set P := U₀ ∩ U₁
  have hfiber (p : P) (x : X) : HasFDerivAt (T p) (DT p x) x :=
    (hasFDerivAt_id x).sub (K.hasFDerivAt.comp x (hDerivative p x))
  let q : ℝ≥0 := 1 / 2
  have hqreal : (q : ℝ) = 1 / 2 := by norm_num [q]
  have hq : q < 1 := by exact_mod_cast (show (q : ℝ) < 1 by rw [hqreal]; norm_num)
  have hLipschitz (p : U) : LipschitzOnWith q (T (p : P)) (Metric.closedBall x₀ r) := by
    refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x _ => (hfiber (p : P) x).hasFDerivWithinAt) ?_
    intro x hx
    apply NNReal.coe_le_coe.mp
    change ‖DT (p : P) x‖ ≤ (q : ℝ)
    rw [hqreal]
    have hxPair : ((p : P), x) ∈ U₀ ×ˢ V := ⟨p.property.1, hClosed hx⟩
    have hxSmall := @hUV ((p : P), x) hxPair
    change ‖DT (p : P) x‖ < (1 / 2 : ℝ) at hxSmall
    exact hxSmall.le
  have hOffset (p : P) : ‖T p x₀ - x₀‖ = ‖K (F p x₀)‖ := by
    change ‖x₀ - K (F p x₀) - x₀‖ = _
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
  have hSelf (p : U) : MapsTo (T (p : P)) (Metric.closedBall x₀ r) (Metric.closedBall x₀ r) := by
    intro x hx
    have hStep := (hLipschitz p).dist_le_mul x hx x₀ hCenter
    rw [dist_eq_norm, dist_eq_norm, hqreal] at hStep
    have hx' : ‖x - x₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hp : ‖K (F (p : P) x₀)‖ < r / 2 := p.property.2
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖T (p : P) x - T (p : P) x₀‖ + ‖T (p : P) x₀ - x₀‖ := by
        simpa only [dist_eq_norm] using dist_triangle (T (p : P) x) (T (p : P) x₀) x₀
      _ ≤ r := by rw [hOffset]; linarith
  have hTparam (x : X) : Continuous (fun p : U => T (p : P) x) :=
    continuous_const.sub <| K.continuous.comp <|
      hF.comp (continuous_subtype_val.prodMk continuous_const)
  have hFixed (p : P) (x : X) : T p x = x ↔ F p x = 0 := by
    constructor
    · intro hx
      have hK : K (F p x) = 0 := sub_eq_self.mp hx
      have h := congrArg (fun L : Y →L[ℝ] Y => L (F p x)) hRight
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hK, map_zero]
        using h.symm
    · intro hx
      simp only [T, hx, map_zero, sub_zero]
  obtain ⟨s, hsContinuous, hsMem, hsFixed, hsUnique, hsBound⟩ :=
    the_same_actual_closed_ball_contractions_have_a_continuous_fixed_point
      U X (fun p => T (p : P)) x₀ r q hr.le hq hSelf hLipschitz (fun x _ => hTparam x)
  refine ⟨U, r, hU₀.inter hU₁, ⟨hp₀, hp₁⟩, hr, hrε, s, hsContinuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpZero : F (p : P) x₀ = 0 := by rw [hp, hZero]
    exact (hsUnique p x₀ hCenter ((hFixed (p : P) x₀).mpr hpZero)).symm
  · intro p
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hsMem p
  · intro p
    exact (hFixed (p : P) (s p)).mp (hsFixed p)
  · intro p x hx hZeroX
    apply hsUnique p x (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx)
    exact (hFixed (p : P) x).mpr hZeroX
  · intro p
    have h := hsBound p
    rw [hOffset, hqreal] at h
    linarith

end KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero

#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero.the_same_actual_closed_ball_contractions_have_a_continuous_fixed_point
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero.the_same_actual_parameter_family_has_its_local_zero_with_the_same_inverse

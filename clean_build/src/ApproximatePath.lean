import HSEndpoint

/-! A weak Green identity between two approximate families. At the left
endpoint only the regularized adjoint acts. At the right endpoint only
the regularized differential acts. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open Set

/-- U is an approximate fundamental solution. L is the corresponding
second-order term, and R is the residual in the initial-value equation. -/
structure Approximation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : ℝ → E →L[ℝ] E
  L : ℝ → E →L[ℝ] E
  R : ℝ → E →L[ℝ] E
  initial : ∀ x, U 0 x = x
  continuous : ∀ x, ContinuousOn (fun s => U s x) (Ici (0:ℝ))
  derivative : ∀ s : ℝ, 0 < s → ∀ x,
    HasDerivAt (fun r => U r x) (R s x - L s x) s

/-- For differential comparison X = D A and Y = D* B. For transposing
a single family take X and Y equal to that family. -/
structure GreenPair (A : Approximation H) (B : Approximation K) where
  X : ℝ → H →L[ℝ] K
  Y : ℝ → K →L[ℝ] H
  continuous_X : ∀ s : ℝ, 0 < s → ∀ x, ContinuousAt (fun u => X u x) s
  continuous_Y : ∀ r : ℝ, 0 < r → ∀ y, ContinuousAt (fun u => Y u y) r
  green : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ x y,
    ⟪A.U s x, Y r y⟫_ℝ = ⟪X s x, B.U r y⟫_ℝ
  second : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ x y,
    ⟪A.L s x, Y r y⟫_ℝ = ⟪X s x, B.L r y⟫_ℝ

namespace GreenPair
variable {A : Approximation H} {B : Approximation K} (P : GreenPair A B)

def through (t s : ℝ) : H →L[ℝ] K := by
  classical
  exact if s = 0 then adjoint (P.Y t)
    else (adjoint (B.U (t-s))).comp (P.X s)

def leftError (t s : ℝ) : H →L[ℝ] K :=
  (adjoint (P.Y (t-s))).comp (A.R s)
def rightError (t s : ℝ) : H →L[ℝ] K :=
  (adjoint (B.R (t-s))).comp (P.X s)

theorem endpoints {t : ℝ} (ht : 0 < t) :
    P.through t t - P.through t 0 = P.X t - adjoint (P.Y t) := by
  have h : B.U 0 = ContinuousLinearMap.id ℝ K := ContinuousLinearMap.ext B.initial
  have h' : adjoint (B.U 0) = ContinuousLinearMap.id ℝ K := by
    rw [h]
    ext y
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left]
    rfl
  simp only [through, ht.ne', ite_false, sub_self, h', ite_true, id_comp]

theorem through_zero {t s : ℝ} (hs : s ∈ Ico 0 t) (x : H) (y : K) :
    ⟪P.through t s x, y⟫_ℝ = ⟪A.U s x, P.Y (t-s) y⟫_ℝ := by
  rcases hs.1.eq_or_lt with hz|hp
  · subst s
    simp only [through,ite_true,A.initial,sub_zero,adjoint_inner_left]
  · simp only [through,hp.ne',ite_false,comp_apply,adjoint_inner_left]
    exact (P.green s hp (t-s) (sub_pos.mpr hs.2) x y).symm

theorem through_pos {t s : ℝ} (hs : 0 < s) (x : H) (y : K) :
    ⟪P.through t s x, y⟫_ℝ = ⟪P.X s x, B.U (t-s) y⟫_ℝ := by
  simp only [through,hs.ne',ite_false,comp_apply,adjoint_inner_left]

theorem through_continuous {t : ℝ} (ht : 0 < t) (x : H) (y : K) :
    ContinuousOn (fun s => ⟪P.through t s x,y⟫_ℝ) (Icc 0 t) := by
  intro s hs
  rcases hs.1.eq_or_lt with hz | hp
  · subst s
    have ha := (A.continuous x 0 self_mem_Ici).mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1)
    have hy : ContinuousAt (fun u : ℝ => P.Y (t-u) y) 0 :=
      (P.continuous_Y (t-0) (by simpa using ht) y).comp (continuousAt_const.sub continuousAt_id)
    refine (ha.inner (𝕜:=ℝ) hy.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with u hu hu'
      exact P.through_zero ⟨hu.1,hu'⟩ x y
    · exact P.through_zero ⟨le_rfl,ht⟩ x y
  · have hx := (P.continuous_X s hp x).continuousWithinAt (s:=Icc 0 t)
    have he : ContinuousWithinAt (fun u : ℝ => B.U (t-u) y) (Icc 0 t) s :=
      (B.continuous y).comp (continuous_const.sub continuous_id).continuousOn
        (fun u hu => sub_nonneg.mpr hu.2) s hs
    refine (hx.inner (𝕜:=ℝ) he).congr_of_eventuallyEq ?_ (P.through_pos hp x y)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with u hu
    exact P.through_pos hu x y

theorem through_derivative (t s : ℝ) (hs : s ∈ Ioo 0 t) (x : H) (y : K) :
    HasDerivAt (fun u => ⟪P.through t u x,y⟫_ℝ)
      (⟪P.leftError t s x,y⟫_ℝ - ⟪P.rightError t s x,y⟫_ℝ) s := by
  have hr := sub_pos.mpr hs.2
  have hb : ContinuousAt (fun u : ℝ => P.Y (t-u) y) s :=
    (P.continuous_Y (t-s) hr y).comp (continuousAt_const.sub continuousAt_id)
  have hd : HasDerivAt (fun u : ℝ => B.U (t-u) y) (-(B.R (t-s) y - B.L (t-s) y)) s := by
    simpa only [Function.comp_def,neg_one_smul] using
      (B.derivative (t-s) hr y).scomp s ((hasDerivAt_id' s).const_sub t)
  have h := weak_pair_deriv (fun u => A.U u x) (fun u => P.Y (t-u) y)
    (fun u => P.X u x) (fun u => B.U (t-u) y) s _ _ (A.derivative s hs.1 x) hb hd
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact P.green u hu.1 (t-u) (sub_pos.mpr hu.2) x y)
    (by
      filter_upwards [Iio_mem_nhds hs.2] with u hu
      exact P.green s hs.1 (t-u) (sub_pos.mpr hu) x y)
  have he : ⟪P.leftError t s x,y⟫_ℝ - ⟪P.rightError t s x,y⟫_ℝ =
      ⟪A.R s x - A.L s x,P.Y (t-s) y⟫_ℝ + ⟪P.X s x,-(B.R (t-s) y - B.L (t-s) y)⟫_ℝ := by
    rw [leftError,rightError,comp_apply,comp_apply,adjoint_inner_left,adjoint_inner_left,
        inner_sub_left,inner_neg_right,inner_sub_right,P.second s hs.1 _ hr x y]
    ring
  rw [he]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs.1] with u hu
  exact P.through_pos hu x y

end GreenPair
#print axioms GreenPair.through_continuous
#print axioms GreenPair.through_derivative
end Knot036.ShortIndex
end

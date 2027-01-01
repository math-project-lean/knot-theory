import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04TwoGronwall
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
private theorem derivative_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Z : ℝ → F) (v : F) (s : ℝ)
      (H : HasDerivAt Z v (-s)) : HasDerivAt (fun s => Z (-s)) (-v) s := by
    simpa [Function.comp_def] using H.scomp s (hasDerivAt_id s).neg
theorem two_sided_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : E → E →L[ℝ] E) (S : Set E) (M L T : ℝ) (hm : 0 < M)
    (hl : 0 ≤ L) (hT : 0 ≤ T) (bd : ∀ x ∈ S, ∀ y ∈ S, ‖A x‖ ≤ M ∧
      ‖f y-f x‖ ≤ M*‖y-x‖ ∧ ‖f y-f x-A x (y-x)‖ ≤ L*‖y-x‖^2)
    (X Y : ℝ → E) (J : ℝ → E →L[ℝ] E) (z h : E) (hx0 : X 0 = z)
    (hy0 : Y 0 = z+h) (hj0 : J 0 = ContinuousLinearMap.id ℝ E)
    (HX : ∀ t ∈ Icc (-T) T, HasDerivAt X (f (X t)) t ∧ X t ∈ S)
    (HY : ∀ t ∈ Icc (-T) T, HasDerivAt Y (f (Y t)) t ∧ Y t ∈ S)
    (HJ : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A (X t)).comp (J t)) t)
    (t : ℝ) (ht : t ∈ Icc (-T) T) :
    ‖Y t-X t-J t h‖ ≤ (L * (Real.exp (M*T))^2 / M * (Real.exp (M*T)-1)) * ‖h‖^2 := by
  have pos (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ Icc (-T) T := ⟨(neg_nonpos.mpr hT).trans hs.1,hs.2⟩
  by_cases hp : 0 ≤ t
  · exact two_gronwall f A S M L T hm hl hT bd X Y J z h hx0 hy0 hj0
      (fun s hs => HX s (pos s hs)) (fun s hs => HY s (pos s hs))
      (fun s hs => HJ s (pos s hs)) t ⟨hp,ht.2⟩
  have neg (s : ℝ) (hs : s ∈ Icc 0 T) : -s ∈ Icc (-T) T := ⟨neg_le_neg hs.2,(neg_nonpos.mpr hs.1).trans hT⟩
  have hb (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖-A x‖ ≤ M ∧ ‖-f y- -f x‖ ≤ M*‖y-x‖ ∧ ‖-f y- -f x-(-A x) (y-x)‖ ≤ L*‖y-x‖^2 := by
    have B := bd x hx y hy
    simpa only [ContinuousLinearMap.neg_apply,show -f y - -f x = -(f y-f x) by abel,
      show -(f y-f x) - -(A x (y-x)) = -(f y-f x-A x (y-x)) by abel,norm_neg] using B
  have H := two_gronwall (fun x => -f x) (fun x => -A x) S M L T hm hl hT hb
    (fun s => X (-s)) (fun s => Y (-s)) (fun s => J (-s)) z h (by simpa using hx0)
    (by simpa using hy0) (by simpa using hj0)
    (fun s hs => ⟨derivative_reflect _ _ _ (HX _ (neg s hs)).1,(HX _ (neg s hs)).2⟩)
    (fun s hs => ⟨derivative_reflect _ _ _ (HY _ (neg s hs)).1,(HY _ (neg s hs)).2⟩)
    (fun s hs => by simpa using derivative_reflect _ _ _ (HJ _ (neg s hs))) (-t)
    (show -t ∈ Icc 0 T from ⟨by linarith,by linarith [ht.1]⟩)
  simpa using H
#print axioms two_sided_gronwall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04

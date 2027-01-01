import DG11R996CanonicalZeroConsumer
noncomputable section
set_option autoImplicit false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
/-- Finite zero sets have pairwise disjoint CLOSED metric balls. No
orientation, source sphere, or Thom-class premise occurs here. -/
theorem finite_separated_closedBalls {X:Type*} [MetricSpace X]
 (C:Set X) (hc:C.Finite) :
 ∃r:C→ℝ,(∀z,0<r z) ∧
 (∀z w:C,z≠w→Disjoint (closedBall (z:X) (r z)) (closedBall (w:X) (r w))) ∧
 ∀z:C,closedBall (z:X) (r z)∩C={z.val} := by
 classical
 have hi:∀z:C,∃a:ℝ,0<a ∧ ∀y∈ball (z:X) a,y∈C→y=(z:X):=
   fun z=>DG10C993.finite_actual_zero_isolated C hc z
 choose a ha hiso using hi
 refine ⟨fun z=>a z/3,fun z=>div_pos (ha z) (by norm_num),?_,?_⟩
 · intro z w hzw
   have hne:(z:X)≠(w:X):=fun h=>hzw (Subtype.ext h)
   have hz:a z≤dist (z:X) (w:X):=by
     by_contra h
     have h':(w:X)=(z:X):=hiso z w (by simpa [mem_ball,dist_comm] using lt_of_not_ge h) w.property
     exact hne h'.symm
   have hw:a w≤dist (z:X) (w:X):=by
     by_contra h
     exact hne (hiso w z (by simpa [mem_ball] using lt_of_not_ge h) z.property)
   rw [Set.disjoint_left]
   intro y hyz hyw
   have h1:=mem_closedBall.mp hyz
   have h2:=mem_closedBall.mp hyw
   have ht:=dist_triangle (z:X) y (w:X)
   rw [dist_comm (z:X) y] at ht
   nlinarith [ha z]
 · intro z
   ext y
   constructor
   · intro hy
     have hlt:dist y (z:X)<a z:=lt_of_le_of_lt (mem_closedBall.mp hy.1) (by linarith [ha z])
     exact Set.mem_singleton_iff.mpr (hiso z y hlt hy.2)
   · intro hy
     have h:=Set.mem_singleton_iff.mp hy
     subst y
     exact ⟨mem_closedBall_self (le_of_lt (div_pos (ha z) (by norm_num))),z.property⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002

import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorWedge

/-! # Explicit two-covector identities on actual topological vector spaces -/
noncomputable section
open Set Function
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]


omit [AddCommGroup V] [TopologicalSpace V] [Module ℝ V] in
theorem realPair_update_zero (a b x : V) : Function.update ![a,b] (0 : Fin 2) x = ![x,b] := by
  funext i
  fin_cases i <;> rfl

omit [AddCommGroup V] [TopologicalSpace V] [Module ℝ V] in
theorem realPair_update_one (a b x : V) : Function.update ![a,b] (1 : Fin 2) x = ![a,x] := by
  funext i
  fin_cases i <;> rfl

theorem realTwoForm_add_left (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x y z : V) :
    A ![x+y,z] = A ![x,z] + A ![y,z] := by
  simpa only [realPair_update_zero] using A.map_update_add ![0,z] 0 x y

theorem realTwoForm_add_right (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x y z : V) :
    A ![z,x+y] = A ![z,x] + A ![z,y] := by
  simpa only [realPair_update_one] using A.map_update_add ![z,0] 1 x y

theorem realTwoForm_smul_left (A : V [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x z : V) :
    A ![c • x,z] = c * A ![x,z] := by
  simpa only [realPair_update_zero, smul_eq_mul] using A.map_update_smul ![0,z] 0 c x

theorem realTwoForm_smul_right (A : V [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x z : V) :
    A ![z,c • x] = c * A ![z,x] := by
  simpa only [realPair_update_one, smul_eq_mul] using A.map_update_smul ![z,0] 1 c x

theorem realTwoForm_same (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x : V) : A ![x,x] = 0 :=
  A.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)

theorem realTwoForm_swap (A : V [⋀^Fin 2]→L[ℝ] ℝ) (x y : V) : A ![y,x] = -A ![x,y] := by
  have h := A.toAlternatingMap.map_swap (v := ![x,y]) (i := 0) (j := 1) (by decide)
  have he : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact h

theorem realTwoForm_pair_continuous (A : V [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin 4) :
    Continuous (fun v : Fin 4 → V => A ![v i,v j]) := by
  apply A.cont.comp
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_apply i
  · exact continuous_apply j

theorem realLinearMap_pair {W : Type*} [AddCommGroup W] [TopologicalSpace W] [Module ℝ W]
    (L : W →L[ℝ] V) (x y : W) : L ∘ ![x,y] = ![L x,L y] := by
  funext i
  fin_cases i <;> rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism

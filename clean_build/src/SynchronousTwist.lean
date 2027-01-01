import RadialTwist
import SpinRows
import IdentityJet

/-! Synchronous gauge.  The first row identities are consequences of
coefficient equalities, antisymmetry, and ordinary matrix traces. -/
noncomputable section
namespace Knot036.Gaussian
open Finset
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

variable {I : Type*} [Fintype I] [DecidableEq I]

def skewSix (F : Fin 6 → Matrix I I ℝ) : Fin 4 → Fin 4 → I → I → ℝ :=
  fun k l i j =>
    (!![0, F 0 i j, F 1 i j, F 2 i j;
      -F 0 i j, 0, F 5 i j, -F 4 i j;
      -F 1 i j, -F 5 i j, 0, F 3 i j;
      -F 2 i j, F 4 i j, -F 3 i j, 0] : Matrix (Fin 4) (Fin 4) ℝ) k l

theorem skewSix_skew (F : Fin 6 → Matrix I I ℝ) (k l : Fin 4) (i j : I) :
    skewSix F k l i j = -skewSix F l k i j := by
  fin_cases k <;> fin_cases l <;> simp [skewSix]

theorem skewSix_trace (F : Fin 6 → Matrix I I ℝ) (hF : ∀ p, (F p).trace = 0) (k l : Fin 4) :
    ∑ i, skewSix F k l i i = 0 := by
  have ht (p : Fin 6) : ∑ i, F p i i = 0 := hF p
  fin_cases k <;> fin_cases l <;> simp [skewSix,sum_neg_distrib,ht]

theorem skewSix_read (F : Fin 6 → Matrix I I ℝ) (p : Fin 6) (i j : I) :
    skewSix F (diracPairFirst p) (diracPairSecond p) i j = F p i j := by
  fin_cases p <;> rfl

structure Synchronous (J J₀ : Jet (Fin 4 × I)) (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ)
    (F : Fin 6 → Matrix I I ℝ) where
  pure : Jet (Fin 4)
  norm2 : ∀ u v j k, J.second 0 u v j k = 0
  norm1 : ∀ u v j, J.first 0 u v j = 0
  norm2₀ : ∀ u v j k, J₀.second 0 u v j k = 0
  norm1₀ : ∀ u v j, J₀.first 0 u v j = 0
  b2 : ∀ s t i j a b, J₀.second 1 (s,i) (t,j) a b = if i=j then pure.second 1 s t a b else 0
  b1 : ∀ s t i j a, J₀.first 1 (s,i) (t,j) a = if i=j then pure.first 1 s t a else 0
  b0 : ∀ s t i j, J₀.potential 0 (s,i) (t,j) = if i=j then pure.potential 0 s t else 0
  t2 : ∀ u v a b, J.second 1 u v a b = J₀.second 1 u v a b
  t1 : ∀ s t i j k, J.first 1 (s,i) (t,j) k - J₀.first 1 (s,i) (t,j) k =
        if s=t then radialField (skewSix F) k i j else 0
  t0 : ∀ u v, J.potential 0 u v - J₀.potential 0 u v = MvPolynomial.C (V u v)

def Synchronous.twistAt {J J₀ : Jet (Fin 4 × I)}
    {V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ} {F : Fin 6 → Matrix I I ℝ}
    (d : Synchronous J J₀ V F) (hF : ∀ p, (F p).trace = 0) : TwistAt J J₀ V where
  P := spinOperator d.pure
  Q := radialAct (radialField (skewSix F))
  base := base_spin_rows d.pure J₀ d.b2 d.b1 d.b0
  twisted := by
    intro K
    rw [twist_rows J J₀ (radialField (skewSix F)) V _ (radialAct_apply _) d.t2 d.t1 d.t0 K,
      base_spin_rows d.pure J₀ d.b2 d.b1 d.b0]
  radial := radialAct_const _ (radialField_radial _ (skewSix_skew F))
  traceless := radialAct_trace _ (radialField_trace _ (skewSix_trace F hF))
  normal := J.first_vanish d.norm2 d.norm1
  normal₀ := J₀.first_vanish d.norm2₀ d.norm1₀

#print axioms skewSix_skew
#print axioms skewSix_trace
#print axioms skewSix_read
#print axioms Synchronous.twistAt
end Knot036.Gaussian
end

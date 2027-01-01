import Tri883ChartIsometry
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03

theorem gc887_intrinsic_nonneg {m:ℕ} (g:MetricCoeff m) (O:Set (Coord m)) (a b:Coord m) :
 0 ≤ intrinsicBoxDistance g O a b := by
 unfold intrinsicBoxDistance
 by_cases ne:({l|PiecewiseLength g O a b l}:Set ℝ).Nonempty
 · exact le_csInf ne (fun _ h=>length_nonneg h)
 · have em:({l|PiecewiseLength g O a b l}:Set ℝ)=∅:=Set.not_nonempty_iff_eq_empty.mp ne
   rw [em]
   simp

theorem gc887_ofReal_injective_on_nonneg {r s:ℝ} (hr:0≤r) (hs:0≤s)
 (h:ENNReal.ofReal r=ENNReal.ofReal s) : r=s := by
 have q:=congrArg ENNReal.toReal h
 simpa only [ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal hs] using q

theorem gc887_intrinsic_ofReal_injective {m n:ℕ}
 (g:MetricCoeff m) (O:Set (Coord m)) (a b:Coord m)
 (g':MetricCoeff n) (O':Set (Coord n)) (a' b':Coord n)
 (h:ENNReal.ofReal (intrinsicBoxDistance g O a b)=ENNReal.ofReal (intrinsicBoxDistance g' O' a' b')) :
 intrinsicBoxDistance g O a b=intrinsicBoxDistance g' O' a' b' :=
 gc887_ofReal_injective_on_nonneg (gc887_intrinsic_nonneg g O a b) (gc887_intrinsic_nonneg g' O' a' b') h
#print axioms gc887_intrinsic_nonneg
#print axioms gc887_intrinsic_ofReal_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06

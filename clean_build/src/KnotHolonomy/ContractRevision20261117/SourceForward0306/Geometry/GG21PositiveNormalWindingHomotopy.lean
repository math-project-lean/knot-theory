import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingLinear
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
noncomputable section
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
abbrev PuncturedNormal := {z : ℂ // z ≠ 0}

def puncturedMap (f : Circle → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0) :
    C(Circle,PuncturedNormal) := ⟨fun z => ⟨f z,hn z⟩,hf.subtype_mk _⟩

def puncturedHomotopy (f g : C(Circle,PuncturedNormal)) (H : unitInterval×Circle → ℂ)
    (hc : Continuous H) (hn : ∀ x, H x ≠ 0)
    (h0 : ∀ z, H (0,z)=(f z).val) (h1 : ∀ z, H (1,z)=(g z).val) : f.Homotopy g where
  toFun x := ⟨H x,hn x⟩
  continuous_toFun := hc.subtype_mk _
  map_zero_left z := Subtype.ext (h0 z)
  map_one_left z := Subtype.ext (h1 z)

def positiveCircle : C(Circle,PuncturedNormal) :=
  puncturedMap (fun z => (z:ℂ)) continuous_subtype_val (fun z => Circle.coe_ne_zero z)

def positiveLinearCircle (L : ℂ →L[ℝ] ℂ) (hL : 0 < normalDet L) :
    C(Circle,PuncturedNormal) :=
  puncturedMap (fun z => L (z:ℂ)) (L.continuous.comp continuous_subtype_val)
    (fun z => by simpa [linearStraightening] using
      linearStraightening_nonzero L hL 0 (by norm_num) (z:ℂ) (Circle.coe_ne_zero z))

def multiplicationCircle (a : ℂ) (ha : a ≠ 0) : C(Circle,PuncturedNormal) :=
  puncturedMap (fun z => a*(z:ℂ)) (continuous_const.mul continuous_subtype_val)
    (fun z => mul_ne_zero ha (Circle.coe_ne_zero z))

def linearColumnHomotopy (L : ℂ →L[ℝ] ℂ) (hL : 0 < normalDet L) :
    (positiveLinearCircle L hL).Homotopy (multiplicationCircle (L 1) (first_column_ne_zero L hL)) := by
  apply puncturedHomotopy _ _ (fun x => linearStraightening L (x.1:ℝ) (x.2:ℂ))
  · have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun x : unitInterval×Circle => (x.2:ℂ)) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul (L.continuous.comp hz)).add
      (ht.smul (continuous_const.mul hz))
  · intro x
    exact linearStraightening_nonzero L hL x.1 x.1.property x.2 (Circle.coe_ne_zero x.2)
  · intro z
    simp [linearStraightening,positiveLinearCircle,puncturedMap]
  · intro z
    simp [linearStraightening,multiplicationCircle,puncturedMap]

def multiplicationHomotopy (a : ℂ) (ha : a ≠ 0) :
    (multiplicationCircle a ha).Homotopy positiveCircle := by
  apply puncturedHomotopy _ _ (fun x => Complex.exp (((1-(x.1:ℝ)):ℂ)*Complex.log a)*(x.2:ℂ))
  · have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun x : unitInterval×Circle => (x.2:ℂ)) := continuous_subtype_val.comp continuous_snd
    have hreal : Continuous (fun x : unitInterval×Circle => ((1-(x.1:ℝ)):ℂ)) :=
      continuous_const.sub (Complex.continuous_ofReal.comp ht)
    exact (Complex.continuous_exp.comp (hreal.mul continuous_const)).mul hz
  · intro x
    exact mul_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero x.2)
  · intro z
    simp [multiplicationCircle,puncturedMap,Complex.exp_log ha]
  · intro z
    simp [positiveCircle,puncturedMap]

def positiveLinearHomotopy (L : ℂ →L[ℝ] ℂ) (hL : 0 < normalDet L) :
    (positiveLinearCircle L hL).Homotopy positiveCircle :=
  (linearColumnHomotopy L hL).trans (multiplicationHomotopy (L 1) (first_column_ne_zero L hL))

#print axioms positiveLinearHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

import FieldJet
import PureJet
import ZeroParts
import FirstDifference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {A a : FirstMatrix} {B b : ZeroMatrix} {c : Colours}
  (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
  (hA : regularSpin A B W) (ha : regularSpin a b W) (hc : regularColour c W)

private theorem smooth_pair {U : Set Plane} (hu : IsOpen U)
    (hs : ∀ j, ContDiffOn ℝ ∞ (A j) U) (ht : ContDiffOn ℝ ∞ B U)
    (hs' : ∀ j, ContDiffOn ℝ ∞ (a j) U) (ht' : ContDiffOn ℝ ∞ b U) :
    (∀ k, ContDiffOn ℝ ∞ (oneField A B a b k) U) ∧
      ContDiffOn ℝ ∞ (zeroField A B b) U := by
  have hd (f : ZeroMatrix) (h : ContDiffOn ℝ ∞ f U) (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (unit j)) U :=
    (h.fderiv_of_isOpen (m := ∞) hu (by simp)).clm_apply contDiffOn_const
  exact ⟨fun k => ((ht.mul (hs' k)).add ((hs k).mul ht')).add
    (ContDiffOn.sum (fun j _ => (hs j).mul (hd _ (hs' k) j))),
    (ht.mul ht').add (ContDiffOn.sum (fun j _ => (hs j).mul (hd _ ht' j)))⟩

include hW h0 hA ha hc

theorem jet_parts :
    (∀ k, ContDiffAt ℝ ∞ (onePart A B a b c k) 0) ∧
    ContDiffAt ℝ ∞ (zeroPart A B a b c) 0 ∧
    (∀ r i l k, (withColour A B a b c).first r i l k -
      (blockJet A B a b).first r i l k = fieldJet r (onePart A B a b c k) i l) ∧
    (∀ r i l, (withColour A B a b c).potential r i l -
      (blockJet A B a b).potential r i l = fieldJet r (zeroPart A B a b c) i l) := by
  obtain ⟨h₁,h₀⟩ := smooth_pair hW hA.1 hA.2.1 ha.1 ha.2.1
  obtain ⟨g₁,g₀⟩ := smooth_pair hW hA.1 (coupled_smooth _ _ _ _ hA.1 hA.2.1 hc.1)
    ha.1 (coupled_smooth _ _ _ _ ha.1 ha.2.1 hc.1)
  have hw := hW.mem_nhds h0
  refine ⟨fun k => ((g₁ k).sub (h₁ k)).contDiffAt hw,
    (g₀.sub h₀).contDiffAt hw, ?_, ?_⟩
  · intro r i l k
    rw [withColour,fieldJet_first,fieldJet_first]
    exact fieldJet_sub r ((g₁ k).contDiffAt hw) ((h₁ k).contDiffAt hw) i l
  · intro r i l
    rw [withColour,fieldJet_potential,fieldJet_potential]
    exact fieldJet_sub r (g₀.contDiffAt hw) (h₀.contDiffAt hw) i l

theorem first_colour (r : ℕ) (s t k : Fin 4) :
    ∑ i, ((withColour A B a b c).first r (s,i) (t,i) k -
      (blockJet A B a b).first r (s,i) (t,i) k) = 0 := by
  obtain ⟨h,_,he,_⟩ := jet_parts hW h0 hA ha hc
  simp only [he]
  exact fieldJet_colour _ (h k) ((hW.eventually_mem h0).mono (onePart_colour hA ha hc k)) _ _

theorem potential_swap (r : ℕ) :
    (∑ i, ((withColour A B a b c).potential r i i - (blockJet A B a b).potential r i i)) =
      ∑ i, ((withColour a b A B c).potential r i i - (blockJet a b A B).potential r i i) := by
  obtain ⟨_,h,_,he⟩ := jet_parts hW h0 hA ha hc
  obtain ⟨_,h',_,he'⟩ := jet_parts hW h0 ha hA hc
  simp only [he,he']
  exact fieldJet_trace_eq _ h h' ((hW.eventually_mem h0).mono (zeroPart_trace_swap hW hA ha hc))

theorem first_sum_vanish (r : ℕ) (k : Fin 4) :
    (∑ i, ((withColour A B a b c).first r i i k - (blockJet A B a b).first r i i k)) = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun s _ => first_colour hW h0 hA ha hc r s s k

theorem block_twist {P Q : Fin 4 → Spin} {F : Fin 6 → Hue}
    (hF : atCurvature c F) (hP : atSymbol A P) (hQ : atSymbol a Q) (hPQ : symbolProduct P Q) :
    Nonempty (AffineTwist (withColour A B a b c) (blockJet A B a b) (mixedCurvature P Q F) F) := by
  obtain ⟨J,hJ⟩ := pure_jet A B a b W hW h0 hA ha
  obtain ⟨ho,hz,eo,ez⟩ := jet_parts hW h0 hA ha hc
  have hf := first_difference W hW h0 A B a b c P Q F hA ha hc hF hP hQ hPQ
  have hZero (k : Fin 4) : onePart A B a b c k 0 = 0 := (hf k 0).1
  have hD (k l : Fin 4) : fibreMatrix (fderiv ℝ (onePart A B a b c k) 0 (unit l)) =
      (1 : Spin) ⊗ₖ (Matrix.of (skewSix F k l) : Hue) := (hf k l).2
  have hV : fibreMatrix (zeroPart A B a b c 0) = mixedCurvature P Q F :=
    extra_potential W hW h0 A B a b c P Q F hA ha hc hP hQ hF
  refine ⟨⟨J,rfl,?_,(hJ 0).1,(hJ 0).2.1,(hJ 1).1,(hJ 1).2.1,(hJ 0).2.2,
    fun _ _ _ _ => rfl,?_,?_,?_,first_colour hW h0 hA ha hc 2,?_⟩⟩
  · funext i l k
    apply sub_eq_zero.mp
    rw [eo,fieldJet_zero,hZero,fibreMatrix_zero,Matrix.zero_apply,map_zero]
  · intro s t i j k
    rw [eo, fieldJet_one (ho k)]
    by_cases h : s = t
    · subst t
      simp only [hD,Matrix.kronecker_apply,Matrix.one_apply,ite_true,one_mul,
        Matrix.of_apply,radialField]
    · simp [hD,Matrix.kronecker_apply,Matrix.one_apply,h]
  · intro i l
    rw [ez, fieldJet_zero, hV]
  · intro s t j k
    simp only [second_same,sub_self,Finset.sum_const_zero]
  · intro s t
    simp only [ez]
    exact fieldJet_deriv_colour hz (zeroPart_deriv_colour hW h0 hA ha hc hF.1) s t
#print axioms jet_parts
#print axioms first_colour
#print axioms potential_swap
#print axioms first_sum_vanish
#print axioms block_twist
end Knot036.Chart
end

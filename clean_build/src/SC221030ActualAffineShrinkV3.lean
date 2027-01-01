import SC221030AffineSimplexClosureV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Filter
open scoped BigOperators Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
def affineBarycenter (m : ℕ) : IF01.Coordinates m := fun _ => 1/((m:ℝ)+1)
def affineInnerShrink (m : ℕ) (e : ℝ) (y : IF01.Coordinates m) : IF01.Coordinates m :=
 (1-e) • y + e • affineBarycenter m

theorem affine_strict_mem_interior (m : ℕ) (y : IF01.Coordinates m)
 (hy : (∀ i, 0<y i) ∧ (∑ i,y i)<1) : y ∈ interior (IF01.coordinateSimplex m) := by
 let S : Set (IF01.Coordinates m) := {x | (∀ i, 0<x i) ∧ (∑ i,x i)<1}
 have hp : IsOpen {x : IF01.Coordinates m | ∀ i, 0<x i} := by
   simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite (fun i : Fin m =>
     isOpen_lt (continuous_const : Continuous (fun _ : IF01.Coordinates m => (0:ℝ))) (continuous_apply i))
 have hsum : Continuous (fun x : IF01.Coordinates m => ∑ i,x i) :=
   continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)
 have hS : IsOpen S := hp.inter (isOpen_lt hsum continuous_const)
 have hsub : S ⊆ IF01.coordinateSimplex m := fun _ h => ⟨fun i => le_of_lt (h.1 i), le_of_lt h.2⟩
 exact interior_mono hsub (by rwa [hS.interior_eq])

theorem affine_inner_shrink_maps (m : ℕ) {e : ℝ} (he : 0<e) (he1 : e≤1) :
 MapsTo (affineInnerShrink m e) (IF01.coordinateSimplex m) (interior (IF01.coordinateSimplex m)) := by
 intro y hy
 apply affine_strict_mem_interior
 constructor
 · intro i
   change 0 < (1-e)*y i + e*(1/((m:ℝ)+1))
   have ha := mul_nonneg (sub_nonneg.mpr he1) (hy.1 i)
   have hb : 0 < e*(1/((m:ℝ)+1)) := mul_pos he (by positivity)
   linarith
 · change (∑ i, ((1-e)*y i+e*(1/((m:ℝ)+1)))) < 1
   rw [Finset.sum_add_distrib,←Finset.mul_sum]
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   have hb : (m:ℝ)*(1/((m:ℝ)+1))<1 := by
     rw [mul_one_div]
     exact (div_lt_one (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr (by linarith)
   have hy' := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr he1)
   nlinarith [mul_lt_mul_of_pos_left hb he]

theorem affine_inner_shrink_smooth (m : ℕ) (e : ℝ) : ContDiff ℝ ∞ (affineInnerShrink m e) := by
 unfold affineInnerShrink
 fun_prop

theorem affine_inner_shrink_deriv (m : ℕ) (e : ℝ) (y : IF01.Coordinates m) :
 fderiv ℝ (affineInnerShrink m e) y = (1-e) • ContinuousLinearMap.id ℝ (IF01.Coordinates m) := by
 have h : HasFDerivAt (affineInnerShrink m e)
   ((1-e) • ContinuousLinearMap.id ℝ (IF01.Coordinates m) + 0) y := ((hasFDerivAt_id y).const_smul (1-e)).add
   (hasFDerivAt_const (e • affineBarycenter m) y)
 simpa only [add_zero] using h.fderiv

theorem affine_inner_shrink_open_neighborhood (m : ℕ) {e : ℝ} (he : 0<e) (he1 : e≤1) :
 IsOpen ((affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m)) ∧
 IF01.coordinateSimplex m ⊆ (affineInnerShrink m e) ⁻¹' interior (IF01.coordinateSimplex m) :=
 ⟨isOpen_interior.preimage (affine_inner_shrink_smooth m e).continuous,affine_inner_shrink_maps m he he1⟩
#print axioms affine_inner_shrink_maps
#print axioms affine_inner_shrink_deriv
#print axioms affine_inner_shrink_open_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1

import SC24LowerShuffleCoordinates
import SC24LowerShuffleDegree
import SC24NativeShuffle

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory Convexity
open scoped Simplicial BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC22R1 SC22
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts



def lowerFront (S : SSet.{0}) (l : LowerSplit) (s : S _⦋l.degree⦌) : S _⦋l.left⦌ :=
  S.map (lowerCutFront l l.left (LowerSplit.left_le l)).op s
def lowerBack (S : SSet.{0}) (l : LowerSplit) (s : S _⦋l.degree⦌) : S _⦋l.degree-l.left⦌ :=
  S.map (lowerCutBack l l.left (LowerSplit.left_le l)).op s

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem lowerCellEvaluation_native_product (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌)
    (A : List ℕ) (hA : A ∈ subsets l.degree) (hp : A.length = l.left) :
    lowerCellEvaluation x d n hn l.degree l a b s (simplex (shuffleCell l.degree A)) =
      coefficientIntegral l.degree (Euclidean.pathLowForm l
        (pullbackCoefficient x d n hn l.left l.left (lowerFront (actualSmoothSingular x d n hn) l s) a)
        (pullbackCoefficient x d n hn l.right l.right (lowerBack (actualSmoothSingular x d n hn) l s) b) A) := by
  rw [lowerCellEvaluation_valid x d n hn l.degree l a b s _ (lower_shuffle_valid l A hA)]
  have hleft : realizeCell (actualSmoothSingular x d n hn) l.degree l.degree s (shuffleCell l.degree A)
      (lower_shuffle_valid l A hA) false =
        (actualSmoothSingular x d n hn).map (lowerShuffleLeftFor l A hA hp).op
          (lowerFront (actualSmoothSingular x d n hn) l s) := by
    unfold realizeCell lowerFront
    rw [lower_shuffle_leftFor_factor l A hA hp,op_comp,Functor.map_comp]
    rfl
  have hright : realizeCell (actualSmoothSingular x d n hn) l.degree l.degree s (shuffleCell l.degree A)
      (lower_shuffle_valid l A hA) true =
        (actualSmoothSingular x d n hn).map (lowerShuffleRightFor l A hA hp).op
          (lowerBack (actualSmoothSingular x d n hn) l s) := by
    unfold realizeCell lowerBack
    rw [lower_shuffle_rightFor_factor l A hA hp,op_comp,Functor.map_comp]
    rfl
  apply coefficientIntegral_congr l.degree
  intro z hz
  have ha := pullbackCoefficient_natural x d n hn l.left l.degree l.left (lowerShuffleLeftFor l A hA hp)
    (lowerFront (actualSmoothSingular x d n hn) l s) a hz
  have hb := pullbackCoefficient_natural x d n hn l.right l.degree l.right (lowerShuffleRightFor l A hA hp)
    (lowerBack (actualSmoothSingular x d n hn) l s) b hz
  simp only [lower_shuffle_left_coordinate,lower_shuffle_left_derivative] at ha
  simp only [lower_shuffle_right_coordinate,lower_shuffle_right_derivative] at hb
  exact congrArg₂ (lowerWedge l)
    ((congrArg (fun t => pullbackCoefficient x d n hn l.degree l.left t a z) hleft).trans ha)
    ((congrArg (fun t => pullbackCoefficient x d n hn l.degree l.right t b z) hright).trans hb)

theorem lowerCellEvaluation_shuffle (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree) =
      (((subsets l.degree).filter (fun A => A.length = l.left)).map (fun A =>
        shuffleSign A • coefficientIntegral l.degree (Euclidean.pathLowForm l
          (pullbackCoefficient x d n hn l.left l.left (lowerFront (actualSmoothSingular x d n hn) l s) a)
          (pullbackCoefficient x d n hn l.right l.right (lowerBack (actualSmoothSingular x d n hn) l s) b) A))).sum := by
  unfold alexanderWhitneyDiagonal
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_apply,map_zsmul]
  rw [list_sum_map_filter_eq (subsets l.degree) _ (fun A => A.length = l.left) (by
    intro A hA hp
    change lowerCellEvaluation x d n hn l.degree l a b s (shuffleSign A • simplex (shuffleCell l.degree A)) = 0
    rw [map_zsmul,lowerCellEvaluation_wrong_degree x d n hn l a b s A hA hp,smul_zero])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro A hA
  have h := List.mem_filter.mp hA
  change lowerCellEvaluation x d n hn l.degree l a b s (shuffleSign A • simplex (shuffleCell l.degree A)) = _
  rw [map_zsmul]
  rw [lowerCellEvaluation_native_product x d n hn l a b s A h.1 (of_decide_eq_true h.2)]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

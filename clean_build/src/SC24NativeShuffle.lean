import SC24ShuffleCoordinates
import SC24ShuffleDegree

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

namespace Euclidean
def pathTopForm (p : Fin 5)
    (a : IF01.Coordinates p.val → (IF01.Coordinates p.val) [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : IF01.Coordinates (4-p.val) → (IF01.Coordinates (4-p.val)) [⋀^Fin (4-p.val)]→L[ℝ] ℂ)
    (A : List ℕ) (z : IF01.Coordinates 4) : (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ :=
  topWedge p ((a (pathLeftN p.val A z)).compContinuousLinearMap (pathLeftN p.val A))
    ((b (pathRightN (4-p.val) A z)).compContinuousLinearMap (pathRightN (4-p.val) A))
end Euclidean

def topFront (S : SSet.{0}) (p : Fin 5) (s : S _⦋4⦌) : S _⦋p.val⦌ :=
  S.map (cutFront p.val (Nat.le_of_lt_succ p.isLt)).op s
def topBack (S : SSet.{0}) (p : Fin 5) (s : S _⦋4⦌) : S _⦋4-p.val⦌ :=
  S.map (cutBack p.val (Nat.le_of_lt_succ p.isLt)).op s

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem topCellEvaluation_native_product (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) (hp : A.length = p.val) :
    topCellEvaluation x d n hn 4 p a b s (simplex (shuffleCell 4 A)) =
      coefficientIntegral 4 (Euclidean.pathTopForm p
        (pullbackCoefficient x d n hn p.val p.val (topFront (actualSmoothSingular x d n hn) p s) a)
        (pullbackCoefficient x d n hn (4-p.val) (4-p.val) (topBack (actualSmoothSingular x d n hn) p s) b) A) := by
  rw [topCellEvaluation_valid x d n hn 4 p a b s _ (original_shuffle_valid A hA)]
  have hleft : realizeCell (actualSmoothSingular x d n hn) 4 4 s (shuffleCell 4 A)
      (original_shuffle_valid A hA) false =
        (actualSmoothSingular x d n hn).map (shuffleLeftFor p A hA hp).op
          (topFront (actualSmoothSingular x d n hn) p s) := by
    unfold realizeCell topFront
    rw [shuffle_leftFor_factor p A hA hp,op_comp,Functor.map_comp]
    rfl
  have hright : realizeCell (actualSmoothSingular x d n hn) 4 4 s (shuffleCell 4 A)
      (original_shuffle_valid A hA) true =
        (actualSmoothSingular x d n hn).map (shuffleRightFor p A hA hp).op
          (topBack (actualSmoothSingular x d n hn) p s) := by
    unfold realizeCell topBack
    rw [shuffle_rightFor_factor p A hA hp,op_comp,Functor.map_comp]
    rfl
  apply coefficientIntegral_congr 4
  intro z hz
  have ha := pullbackCoefficient_natural x d n hn p.val 4 p.val (shuffleLeftFor p A hA hp)
    (topFront (actualSmoothSingular x d n hn) p s) a hz
  have hb := pullbackCoefficient_natural x d n hn (4-p.val) 4 (4-p.val) (shuffleRightFor p A hA hp)
    (topBack (actualSmoothSingular x d n hn) p s) b hz
  simp only [shuffle_left_coordinate,shuffle_left_derivative] at ha
  simp only [shuffle_right_coordinate,shuffle_right_derivative] at hb
  exact congrArg₂ (topWedge p)
    ((congrArg (fun t => pullbackCoefficient x d n hn 4 p.val t a z) hleft).trans ha)
    ((congrArg (fun t => pullbackCoefficient x d n hn 4 (4-p.val) t b z) hright).trans hb)

theorem list_sum_map_filter_eq {T G : Type*} [AddCommMonoid G]
    (l : List T) (f : T → G) (P : T → Prop) [DecidablePred P]
    (hz : ∀ a ∈ l, ¬ P a → f a = 0) :
    (l.map f).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl : ∀ b ∈ l, ¬ P b → f b = 0 := fun b hb => hz b (by simp [hb])
    by_cases ha : P a
    · simp [ha,ih hl]
    · simp [ha,hz a (by simp) ha,ih hl]

theorem topCellEvaluation_shuffle (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4) =
      (((subsets 4).filter (fun A => A.length = p.val)).map (fun A =>
        shuffleSign A • coefficientIntegral 4 (Euclidean.pathTopForm p
          (pullbackCoefficient x d n hn p.val p.val (topFront (actualSmoothSingular x d n hn) p s) a)
          (pullbackCoefficient x d n hn (4-p.val) (4-p.val) (topBack (actualSmoothSingular x d n hn) p s) b) A))).sum := by
  unfold alexanderWhitneyDiagonal
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_apply,map_zsmul]
  rw [list_sum_map_filter_eq (subsets 4) _ (fun A => A.length = p.val) (by
    intro A hA hp
    change topCellEvaluation x d n hn 4 p a b s (shuffleSign A • simplex (shuffleCell 4 A)) = 0
    rw [map_zsmul,topCellEvaluation_wrong_degree x d n hn p a b s A hA hp,smul_zero])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro A hA
  have h := List.mem_filter.mp hA
  change topCellEvaluation x d n hn 4 p a b s (shuffleSign A • simplex (shuffleCell 4 A)) = _
  rw [map_zsmul]
  rw [topCellEvaluation_native_product x d n hn p a b s A h.1 (of_decide_eq_true h.2)]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

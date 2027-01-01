import OX07NativePrism
import SC24NativeShuffle
import SC24ShuffleAllIntegral
import SC24TopCup

/-! The original sixteen affine product cells, with rank-drop terms killed
by actual alternating-form dimension and the matching cells integrated by
IF03.  No wedge/cup compatibility is an input to this comparison. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open Set CategoryTheory Convexity
open scoped Simplicial BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 Universal SC22R1 SC22
variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)


theorem pullbackCoefficient_mapped_degree_zero (m r k : ℕ)
    (hdeg : m < k) (f : ⦋r⦌ ⟶ ⦋m⦌)
    (s : (nativeSSet N) _⦋m⦌) (a : InvariantForm N k) :
    EqOn (pullbackCoefficient N I r k
      ((nativeSSet N).map f.op s) a) 0 (IF01.coordinateSimplex r) := by
  intro z hz
  have h := pullbackCoefficient_natural N I m r k f s a hz
  have hv := SC01.finiteForm_degree_vanish (E := IF01.Coordinates m)
    (by simpa [IF01.Coordinates] using hdeg)
    (pullbackCoefficient N I m k s a (simplexCoordinateMap f z))
  exact h.trans ((congrArg (fun c => c.compContinuousLinearMap (simplexCoordinateDerivative f)) hv).trans
    (by ext v; rfl))

theorem topCellEvaluation_wrong_degree (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) (hdeg : A.length ≠ p.val) :
    topCellEvaluation N I 4 p a b s (simplex (shuffleCell 4 A)) = 0 := by
  rw [topCellEvaluation_valid N I 4 p a b s _ (original_shuffle_valid A hA)]
  let sl := realizeCell (nativeSSet N) 4 4 s (shuffleCell 4 A)
    (original_shuffle_valid A hA) false
  let sr := realizeCell (nativeSSet N) 4 4 s (shuffleCell 4 A)
    (original_shuffle_valid A hA) true
  have he : EqOn (topPairCoefficient N I 4 p a b sl sr) 0
      (IF01.coordinateSimplex 4) := by
    intro z hz
    by_cases hd : A.length < p.val
    · have hzero := pullbackCoefficient_mapped_degree_zero N I A.length 4 p.val hd
        (shuffleLeft A hA)
        ((nativeSSet N).map
          (cutFront A.length (original_shuffle_length A hA)).op s) a hz
      have hleft := congrArg (fun t => pullbackCoefficient N I 4 p.val t a z)
        (realize_shuffle_left (nativeSSet N) s A hA)
      exact (congrArg (fun c => topWedge p c (pullbackCoefficient N I 4 (4-p.val) sr b z))
        (hleft.trans hzero)).trans (topWedge_zero_left p _)
    · have hlen := original_shuffle_length A hA
      have hd' : 4-A.length < 4-p.val := by omega
      have hzero := pullbackCoefficient_mapped_degree_zero N I (4-A.length) 4 (4-p.val) hd'
        (shuffleRight A hA)
        ((nativeSSet N).map
          (cutBack A.length (original_shuffle_length A hA)).op s) b hz
      have hright := congrArg (fun t => pullbackCoefficient N I 4 (4-p.val) t b z)
        (realize_shuffle_right (nativeSSet N) s A hA)
      exact (congrArg (fun c => topWedge p (pullbackCoefficient N I 4 p.val sl a z) c)
        (hright.trans hzero)).trans (topWedge_zero_right p _)
  change coefficientIntegral 4 (topPairCoefficient N I 4 p a b sl sr) = 0
  rw [coefficientIntegral_congr 4 _ _ he]
  simp [coefficientIntegral]



theorem topCellEvaluation_native_product (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) (hp : A.length = p.val) :
    topCellEvaluation N I 4 p a b s (simplex (shuffleCell 4 A)) =
      coefficientIntegral 4 (Euclidean.pathTopForm p
        (pullbackCoefficient N I p.val p.val (topFront (nativeSSet N) p s) a)
        (pullbackCoefficient N I (4-p.val) (4-p.val) (topBack (nativeSSet N) p s) b) A) := by
  rw [topCellEvaluation_valid N I 4 p a b s _ (original_shuffle_valid A hA)]
  have hleft : realizeCell (nativeSSet N) 4 4 s (shuffleCell 4 A)
      (original_shuffle_valid A hA) false =
        (nativeSSet N).map (shuffleLeftFor p A hA hp).op
          (topFront (nativeSSet N) p s) := by
    unfold realizeCell topFront
    rw [shuffle_leftFor_factor p A hA hp,op_comp,Functor.map_comp]
    rfl
  have hright : realizeCell (nativeSSet N) 4 4 s (shuffleCell 4 A)
      (original_shuffle_valid A hA) true =
        (nativeSSet N).map (shuffleRightFor p A hA hp).op
          (topBack (nativeSSet N) p s) := by
    unfold realizeCell topBack
    rw [shuffle_rightFor_factor p A hA hp,op_comp,Functor.map_comp]
    rfl
  apply coefficientIntegral_congr 4
  intro z hz
  have ha := pullbackCoefficient_natural N I p.val 4 p.val (shuffleLeftFor p A hA hp)
    (topFront (nativeSSet N) p s) a hz
  have hb := pullbackCoefficient_natural N I (4-p.val) 4 (4-p.val) (shuffleRightFor p A hA hp)
    (topBack (nativeSSet N) p s) b hz
  simp only [shuffle_left_coordinate,shuffle_left_derivative] at ha
  simp only [shuffle_right_coordinate,shuffle_right_derivative] at hb
  exact congrArg₂ (topWedge p)
    ((congrArg (fun t => pullbackCoefficient N I 4 p.val t a z) hleft).trans ha)
    ((congrArg (fun t => pullbackCoefficient N I 4 (4-p.val) t b z) hright).trans hb)

theorem topCellEvaluation_shuffle (p : Fin 5)
    (a : InvariantForm N p.val) (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋4⦌) :
    topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4) =
      (((subsets 4).filter (fun A => A.length = p.val)).map (fun A =>
        shuffleSign A • coefficientIntegral 4 (Euclidean.pathTopForm p
          (pullbackCoefficient N I p.val p.val (topFront (nativeSSet N) p s) a)
          (pullbackCoefficient N I (4-p.val) (4-p.val) (topBack (nativeSSet N) p s) b) A))).sum := by
  unfold alexanderWhitneyDiagonal
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_apply,map_zsmul]
  rw [list_sum_map_filter_eq (subsets 4) _ (fun A => A.length = p.val) (by
    intro A hA hp
    change topCellEvaluation N I 4 p a b s (shuffleSign A • simplex (shuffleCell 4 A)) = 0
    rw [map_zsmul,topCellEvaluation_wrong_degree N I p a b s A hA hp,smul_zero])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro A hA
  have h := List.mem_filter.mp hA
  change topCellEvaluation N I 4 p a b s (shuffleSign A • simplex (shuffleCell 4 A)) = _
  rw [map_zsmul]
  rw [topCellEvaluation_native_product N I p a b s A h.1 (of_decide_eq_true h.2)]


end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07

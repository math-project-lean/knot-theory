import SC24LowerShuffleFaces
import SC24LowerPrismIntegral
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem lowerCellEvaluation_wrong_degree (l : LowerSplit)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌)
    (A : List ℕ) (hA : A ∈ subsets l.degree) (hdeg : A.length ≠ l.left) :
    lowerCellEvaluation x d n hn l.degree l a b s (simplex (shuffleCell l.degree A)) = 0 := by
  rw [lowerCellEvaluation_valid x d n hn l.degree l a b s _ (lower_shuffle_valid l A hA)]
  let sl := realizeCell (actualSmoothSingular x d n hn) l.degree l.degree s (shuffleCell l.degree A)
    (lower_shuffle_valid l A hA) false
  let sr := realizeCell (actualSmoothSingular x d n hn) l.degree l.degree s (shuffleCell l.degree A)
    (lower_shuffle_valid l A hA) true
  have he : EqOn (lowerPairCoefficient x d n hn l.degree l a b sl sr) 0
      (IF01.coordinateSimplex l.degree) := by
    intro z hz
    by_cases hd : A.length < l.left
    · have hzero := pullbackCoefficient_mapped_degree_zero x d n hn A.length l.degree l.left hd
        (lowerShuffleLeftRaw l A hA)
        ((actualSmoothSingular x d n hn).map
          (lowerCutFront l A.length (lower_shuffle_length l A hA)).op s) a hz
      have hleft := congrArg (fun t => pullbackCoefficient x d n hn l.degree l.left t a z)
        (realize_lower_shuffle_left l (actualSmoothSingular x d n hn) s A hA)
      exact (congrArg (fun c => lowerWedge l c (pullbackCoefficient x d n hn l.degree l.right sr b z))
        (hleft.trans hzero)).trans (lowerWedge_zero_left l _)
    · have hlen := lower_shuffle_length l A hA
      have hl := LowerSplit.left_le l
      have hd' : l.degree-A.length < l.degree-l.left := by omega
      have hzero := pullbackCoefficient_mapped_degree_zero x d n hn (l.degree-A.length) l.degree l.right hd'
        (lowerShuffleRightRaw l A hA)
        ((actualSmoothSingular x d n hn).map
          (lowerCutBack l A.length (lower_shuffle_length l A hA)).op s) b hz
      have hright := congrArg (fun t => pullbackCoefficient x d n hn l.degree l.right t b z)
        (realize_lower_shuffle_right l (actualSmoothSingular x d n hn) s A hA)
      exact (congrArg (fun c => lowerWedge l (pullbackCoefficient x d n hn l.degree l.left sl a z) c)
        (hright.trans hzero)).trans (lowerWedge_zero_right l _)
  change coefficientIntegral l.degree (lowerPairCoefficient x d n hn l.degree l a b sl sr) = 0
  rw [coefficientIntegral_congr l.degree _ _ he]
  simp [coefficientIntegral]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

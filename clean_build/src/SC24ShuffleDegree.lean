import SC24ShuffleFaces
import SC24RelativePrism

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem alternating_zero_apply (k : ℕ) (v : Fin k → E) :
    (0 : E [⋀^Fin k]→L[ℝ] ℂ) v = 0 := rfl
theorem alternating_complex_smul_apply (k : ℕ) (c : ℂ)
    (a : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin k → E) : (c • a) v = c * a v := rfl

theorem topWedge_zero_right (p : Fin 5) (a : E [⋀^Fin p.val]→L[ℝ] ℂ) :
    topWedge p a 0 = 0 := by
  fin_cases p
  · ext v
    change (a Fin.elim0) * (0 : ℂ) = 0
    exact mul_zero _
  · ext v
    change SC03.complexWedge₁ 3 a (0 : E [⋀^Fin 3]→L[ℝ] ℂ) v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 4, (-1 : ℤ)^i.val • (a (fun _ => v i) * 0)) = 0
    simp
  · ext v
    change SC03.complexWedge₂₂ a (0 : E [⋀^Fin 2]→L[ℝ] ℂ) v = 0
    rw [SC03.complexWedge₂₂_apply]
    change a ![v 0,v 1] * 0 - a ![v 0,v 2] * 0 + a ![v 0,v 3] * 0 +
      a ![v 2,v 3] * 0 - a ![v 1,v 3] * 0 + a ![v 1,v 2] * 0 = 0
    ring
  · ext v
    change -SC03.complexWedge₁ 3 (0 : E [⋀^Fin 1]→L[ℝ] ℂ) a v = 0
    rw [SC03.complexWedge₁_apply]
    change -(∑ i : Fin 4, (-1 : ℤ)^i.val • (0 * a (i.removeNth v))) = 0
    simp
  · ext v
    change (0 : ℂ) * a v = 0
    exact zero_mul _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem pullbackCoefficient_mapped_degree_zero (m r k : ℕ)
    (hdeg : m < k) (f : ⦋r⦌ ⟶ ⦋m⦌)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (a : SC01.OmegaF x d n hn k) :
    EqOn (pullbackCoefficient x d n hn r k
      ((actualSmoothSingular x d n hn).map f.op s) a) 0 (IF01.coordinateSimplex r) := by
  intro z hz
  have h := pullbackCoefficient_natural x d n hn m r k f s a hz
  have hv := SC01.finiteForm_degree_vanish (E := IF01.Coordinates m)
    (by simpa [IF01.Coordinates] using hdeg)
    (pullbackCoefficient x d n hn m k s a (simplexCoordinateMap f z))
  exact h.trans ((congrArg (fun c => c.compContinuousLinearMap (simplexCoordinateDerivative f)) hv).trans
    (by ext v; rfl))

theorem topCellEvaluation_wrong_degree (p : Fin 5)
    (a : SC01.OmegaF x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) (hdeg : A.length ≠ p.val) :
    topCellEvaluation x d n hn 4 p a b s (simplex (shuffleCell 4 A)) = 0 := by
  rw [topCellEvaluation_valid x d n hn 4 p a b s _ (original_shuffle_valid A hA)]
  let sl := realizeCell (actualSmoothSingular x d n hn) 4 4 s (shuffleCell 4 A)
    (original_shuffle_valid A hA) false
  let sr := realizeCell (actualSmoothSingular x d n hn) 4 4 s (shuffleCell 4 A)
    (original_shuffle_valid A hA) true
  have he : EqOn (topPairCoefficient x d n hn 4 p a b sl sr) 0
      (IF01.coordinateSimplex 4) := by
    intro z hz
    by_cases hd : A.length < p.val
    · have hzero := pullbackCoefficient_mapped_degree_zero x d n hn A.length 4 p.val hd
        (shuffleLeft A hA)
        ((actualSmoothSingular x d n hn).map
          (cutFront A.length (original_shuffle_length A hA)).op s) a hz
      have hleft := congrArg (fun t => pullbackCoefficient x d n hn 4 p.val t a z)
        (realize_shuffle_left (actualSmoothSingular x d n hn) s A hA)
      exact (congrArg (fun c => topWedge p c (pullbackCoefficient x d n hn 4 (4-p.val) sr b z))
        (hleft.trans hzero)).trans (topWedge_zero_left p _)
    · have hlen := original_shuffle_length A hA
      have hd' : 4-A.length < 4-p.val := by omega
      have hzero := pullbackCoefficient_mapped_degree_zero x d n hn (4-A.length) 4 (4-p.val) hd'
        (shuffleRight A hA)
        ((actualSmoothSingular x d n hn).map
          (cutBack A.length (original_shuffle_length A hA)).op s) b hz
      have hright := congrArg (fun t => pullbackCoefficient x d n hn 4 (4-p.val) t b z)
        (realize_shuffle_right (actualSmoothSingular x d n hn) s A hA)
      exact (congrArg (fun c => topWedge p (pullbackCoefficient x d n hn 4 p.val sl a z) c)
        (hright.trans hzero)).trans (topWedge_zero_right p _)
  change coefficientIntegral 4 (topPairCoefficient x d n hn 4 p a b sl sr) = 0
  rw [coefficientIntegral_congr 4 _ _ he]
  simp [coefficientIntegral]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

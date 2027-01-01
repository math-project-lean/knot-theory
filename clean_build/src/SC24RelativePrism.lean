import SC24PrismCochain

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Simplicial BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC20Actual SC22 SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem topWedge_zero_left (p : Fin 5) (b : E [⋀^Fin (4-p.val)]→L[ℝ] ℂ) :
    topWedge p 0 b = 0 := by
  fin_cases p <;> ext v <;>
    simp [topWedge,SC03.complexWedge₀,SC03.nativeZeroScalar,
      SC03.complexWedge₁_apply,SC03.complexWedge₂₂_apply]
  change (0 : ℂ) * b v = 0
  simp

theorem realizeCell_natural {S T : SSet.{0}} (f : S ⟶ T)
    (m k : ℕ) (s : S _⦋m⦌) (c : Universal.Cell) (hc : Valid m k c) (right : Bool) :
    realizeCell T m k (f.app _ s) c hc right =
      f.app _ (realizeCell S m k s c hc right) := by
  exact ConcreteCategory.congr_hom (f.naturality (cellMap m k c hc right).op).symm s

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem topPairIntegral_boundary_left (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋4⦌)
    (t : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topPairIntegral x d n hn p a.val b
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) t = 0 := by
  let sf := (filledSmoothBoundaryPair x d n hn).hom.app _ s
  have hz := relative_affineReadback_zero x d n hn 4 p.val sf.val sf.property a
    (boundary_generator_mem x d n hn 4 s)
    (pullbackCoefficient x d n hn 4 p.val sf a.val)
    (simplexCoefficient_smooth x d n hn 4 p.val sf.val sf.property a.val).continuousOn
    (simplexCoefficient_readback x d n hn 4 p.val sf.val sf.property a.val)
  have he : EqOn (topPairCoefficient x d n hn 4 p a.val b sf t) 0
      (IF01.coordinateSimplex 4) := by
    intro z hsz
    exact (congrArg (fun A => topWedge p A (pullbackCoefficient x d n hn 4 (4-p.val) t b z))
      (hz hsz)).trans (topWedge_zero_left p _)
  unfold topPairIntegral
  rw [coefficientIntegral_congr 4 _ _ he]
  simp [coefficientIntegral]

theorem topCellEvaluation_boundary_left (m : ℕ) (p : Fin 5)
    (a : SC01.Erel x d n hn p.val) (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (filledSmoothBoundaryPair x d n hn).left _⦋m⦌)
    (c : Universal.Chain) (hc : c ∈ Good m 4) :
    topCellEvaluation x d n hn m p a.val b
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) c = 0 := by
  apply good_evaluation_congr m 4 _ 0 _ c hc
  intro t ht
  rw [topCellEvaluation_valid x d n hn m p a.val b _ t ht]
  have he := realizeCell_natural (filledSmoothBoundaryPair x d n hn).hom m 4 s t ht false
  exact (congrArg (fun z => topPairIntegral x d n hn p a.val b z
    (realizeCell (actualSmoothSingular x d n hn) m 4
      ((filledSmoothBoundaryPair x d n hn).hom.app _ s) t ht true)) he).trans
    (topPairIntegral_boundary_left x d n hn p a b _ _)

theorem prismCochain_boundary_zero (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) :
    (SSet.chainComplexMap (filledSmoothBoundaryPair x d n hn).hom rationalCoeff).f 3 ≫
      prismCochain x d n hn p a.val b = 0 := by
  apply cochainOfValues_boundary_zero
  intro s
  exact topCellEvaluation_boundary_left x d n hn 3 p a b s (prism 3) prism_good_three

def relativePrismCochain (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) 3 :=
  relativeDesc _ 3 (prismCochain x d n hn p a.val b) (prismCochain_boundary_zero x d n hn p a b)

theorem relativePrismCochain_forget (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) :
    relativeForget (filledSmoothBoundaryPair x d n hn) 3 (relativePrismCochain x d n hn p a b) =
      prismCochain x d n hn p a.val b := relativeDesc_forget _ _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

import SC24ClosedWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev pullbackCoefficient (m k : ℕ)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (a : SC01.OmegaF x d n hn k) :=
  simplexCoefficient x d n hn m k s.val s.property a

theorem actualAffineReadback_zero (m k : ℕ)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) :
    ActualAffineReadback x d n hn m k s.val (0 : SC01.OmegaF x d n hn k) (fun _ => 0) := by
  letI := capFilledChartedSpace x d n hn
  intro p U hU f hf hsrc hread z hz hzU
  ext v
  rfl

theorem pullbackCoefficient_closed (m k : ℕ)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (a : SC01.OmegaF x d n hn k)
    (hclosed : letI := capFilledChartedSpace x d n hn;
      letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) k a = 0)
    (z : IF01.Coordinates m) (hz : z ∈ interior (IF01.coordinateSimplex m)) :
    extDerivWithin (pullbackCoefficient x d n hn m k s a)
      (interior (IF01.coordinateSimplex m)) z = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨alpha,beta,ha,hb,ra,rb,hD⟩ :=
    actual_glued_pullback_native_D x d n hn m k s.val s.property a
  have he := actualAffineReadback_unique x d n hn m k s.val s.property a
    (pullbackCoefficient x d n hn m k s a) alpha
    (simplexCoefficient_readback x d n hn m k s.val s.property a) ra
  have hbzero : EqOn beta (fun _ => 0) (IF01.coordinateSimplex m) := by
    rw [hclosed] at rb
    exact actualAffineReadback_unique x d n hn m (k+1) s.val s.property 0 beta
      (fun _ => 0) rb (actualAffineReadback_zero x d n hn m (k+1) s)
  rw [extDerivWithin_congr' (he.mono interior_subset) hz, hD z hz]
  exact hbzero (interior_subset hz)

/-- The two projections of a universal product simplex retain their own
original SC22 pullbacks; no product-manifold carrier is substituted. -/
def pairCoefficient (m : ℕ) (a b : SC01.OmegaF x d n hn 2)
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin 4]→L[ℝ] ℂ :=
  fun z => SC03.complexWedge₂₂
    (pullbackCoefficient x d n hn m 2 s a z)
    (pullbackCoefficient x d n hn m 2 t b z)

def pairIntegral (a b : SC01.OmegaF x d n hn 2)
    (s t : (actualSmoothSingular x d n hn) _⦋4⦌) : ℂ :=
  coefficientIntegral 4 (pairCoefficient x d n hn 4 a b s t)

theorem pairCoefficient_smooth (m : ℕ) (a b : SC01.OmegaF x d n hn 2)
    (s t : (actualSmoothSingular x d n hn) _⦋m⦌) :
    ContDiffOn ℝ ∞ (pairCoefficient x d n hn m a b s t) (IF01.coordinateSimplex m) :=
  SC03.complexWedge₂₂_smooth
    (simplexCoefficient_smooth x d n hn m 2 s.val s.property a)
    (simplexCoefficient_smooth x d n hn m 2 t.val t.property b)

theorem pairCoefficient_face (a b : SC01.OmegaF x d n hn 2)
    (s t : (actualSmoothSingular x d n hn) _⦋5⦌) (i : Fin 6) :
    EqOn (pairCoefficient x d n hn 4 a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t))
      (coordinateFacePullback 4 4 i (pairCoefficient x d n hn 5 a b s t))
      (IF01.coordinateSimplex 4) := by
  let sf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s
  let tf := (actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t
  have ha := actualAffineReadback_face x d n hn 4 2 i s.val s.property a _ _
    (simplexCoefficient_readback x d n hn 5 2 s.val s.property a)
    (simplexCoefficient_readback x d n hn 4 2 sf.val sf.property a)
  have hb := actualAffineReadback_face x d n hn 4 2 i t.val t.property b _ _
    (simplexCoefficient_readback x d n hn 5 2 t.val t.property b)
    (simplexCoefficient_readback x d n hn 4 2 tf.val tf.property b)
  intro z hz
  change SC03.complexWedge₂₂
    (pullbackCoefficient x d n hn 4 2 sf a z)
    (pullbackCoefficient x d n hn 4 2 tf b z) = _
  exact (congrArg₂ SC03.complexWedge₂₂ (ha hz) (hb hz)).trans
    (SC03.complexWedge₂₂_comp _ _ _).symm

/-- Actual closed-source Stokes for each universal pair of projected
five-simplices, with the original ordered-face signs. -/
theorem pairIntegral_stokes (a b : SC01.OmegaF x d n hn 2)
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn; SC01.nativeD (𝓡∂4) 2 a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn; SC01.nativeD (𝓡∂4) 2 b = 0)
    (s t : (actualSmoothSingular x d n hn) _⦋5⦌) :
    (∑ i : Fin 6, IF03.faceSign i.val • pairIntegral x d n hn a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op t)) = 0 := by
  have hD (z : IF01.Coordinates 5) (hz : z ∈ interior (IF01.coordinateSimplex 5)) :
      extDerivWithin (pairCoefficient x d n hn 5 a b s t)
        (interior (IF01.coordinateSimplex 5)) z = 0 :=
    middle_wedge_closed _ _ _ z
      ((simplexCoefficient_smooth x d n hn 5 2 s.val s.property a).mono interior_subset)
      ((simplexCoefficient_smooth x d n hn 5 2 t.val t.property b).mono interior_subset)
      hz (isOpen_interior.uniqueDiffOn z hz)
      (pullbackCoefficient_closed x d n hn 5 2 s a ha z hz)
      (pullbackCoefficient_closed x d n hn 5 2 t b hb z hz)
  have hs := closed_simplex_stokes 4 (pairCoefficient x d n hn 5 a b s t)
    (pairCoefficient_smooth x d n hn 5 a b s t) hD
  rw [original_boundaryIntegral_eq] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact coefficientIntegral_congr 4 _ _ (pairCoefficient_face x d n hn a b s t i)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24

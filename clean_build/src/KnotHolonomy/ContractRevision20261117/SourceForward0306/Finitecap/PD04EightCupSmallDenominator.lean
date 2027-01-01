import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightCubeClosedCochainValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
def blockZero44 (b : Bool) := blockProj44 b ⁻¹' ({0} : Set (V 4))
theorem blockZero44_closed (b : Bool) : IsClosed (blockZero44 b) := isClosed_singleton.preimage (blockProj44 b).continuous
theorem blockZero44_inter : blockZero44 false ∩ blockZero44 true = {(0:V 8)} := by
  ext x; constructor
  · rintro ⟨hl,hr⟩
    change blockProj44 false x = 0 at hl; change blockProj44 true x = 0 at hr
    change x = 0
    ext i; fin_cases i
    · exact congrArg (fun z : V 4 => z 0) hl
    · exact congrArg (fun z : V 4 => z 1) hl
    · exact congrArg (fun z : V 4 => z 2) hl
    · exact congrArg (fun z : V 4 => z 3) hl
    · exact congrArg (fun z : V 4 => z 0) hr
    · exact congrArg (fun z : V 4 => z 1) hr
    · exact congrArg (fun z : V 4 => z 2) hr
    · exact congrArg (fun z : V 4 => z 3) hr
  · rintro rfl;exact ⟨rfl,rfl⟩
def eightClosedCup (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) := z44Cup (physicalFourProbe L false) (physicalFourProbe L true)
theorem faceProbe44_vanishes_on_block (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (b : Bool) (s : integralSingularSimplex 8 (V 8))
    (hs : ∀ t, blockProj44 b (integralSingularSimplexEquiv 8 (V 8) s t) ≠ 0) :
    physicalFourProbe L b (integralSimplexChain 4 (awSelect (TopCat.of (V 8)) (awSelect44 b) s)) = 0 := by
  let σ := awSelect (TopCat.of (V 8)) (awSelect44 b) s
  let g := integralSingularSimplexMap 4 (blockProj44 b) σ
  let f := (integralSingularSimplexEquiv 4 (V 4)) g
  have h : ∀ t, f t ≠ 0 := fun t => hs (StdSimplex.map (awSelect44 b).toOrderHom t)
  have z := actualFourProbe_outside L f h
  rw [actualFourProbe_on,Equiv.symm_apply_apply] at z
  change L (fourPointProj (((integralSingularChainMap (blockProj44 b)).f 4).hom (integralSimplexChain 4 σ))) = 0
  rw [integralSimplexChain_map];exact z
theorem eightClosedCup_small_generator (L : fourPointChains.X 4 →ₗ[ℤ] ℤ) (s : integralSingularSimplex 8 (V 8))
    (h : s ∈ (ambientSmallDenominator (X:=TopCat.of (V 8)) (blockZero44 false) (blockZero44 true)).obj _) :
    eightClosedCup L (integralSimplexChain 8 s) = 0 := by
  obtain ⟨i,hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of (V 8)) _ s).mp h
  unfold eightClosedCup; rw [z44Cup_simplex]; unfold z44Val
  fin_cases i
  · exact mul_eq_zero_of_left (faceProbe44_vanishes_on_block L false s (fun t => hi (mem_range_self t))) _
  · exact mul_eq_zero_of_right _ (faceProbe44_vanishes_on_block L true s (fun t => hi (mem_range_self t)))
#print axioms eightClosedCup_small_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04

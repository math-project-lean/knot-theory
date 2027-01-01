import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourCubeClosedCochainValue
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralSmallSupportDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSmallRelativeBridge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set Function DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped BigOperators Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 PD05
def blockZero (b : Bool) := blockProj b ⁻¹' ({0} : Set (V 2))
theorem blockZero_closed (b : Bool) : IsClosed (blockZero b) := isClosed_singleton.preimage (blockProj b).continuous
theorem blockZero_inter : blockZero false ∩ blockZero true = {(0:V 4)} := by
  ext x; constructor
  · rintro ⟨hl,hr⟩
    change blockProj false x = 0 at hl; change blockProj true x = 0 at hr
    change x = 0
    ext i; fin_cases i
    · exact congrArg (fun z : V 2 => z 0) hl
    · exact congrArg (fun z : V 2 => z 1) hl
    · exact congrArg (fun z : V 2 => z 0) hr
    · exact congrArg (fun z : V 2 => z 1) hr
  · rintro rfl;exact ⟨rfl,rfl⟩
def fourClosedCup (L : planePointChains.X 2 →ₗ[ℤ] ℤ) := z22Cup (physicalTwoProbe L false) (physicalTwoProbe L true)
theorem faceProbe_vanishes_on_block (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (b : Bool) (s : integralSingularSimplex 4 (V 4))
    (hs : ∀ t, blockProj b (integralSingularSimplexEquiv 4 (V 4) s t) ≠ 0) :
    physicalTwoProbe L b (integralSimplexChain 2 (awSelect (TopCat.of (V 4)) (awSelect22 b) s)) = 0 := by
  let σ := awSelect (TopCat.of (V 4)) (awSelect22 b) s
  let g := integralSingularSimplexMap 2 (blockProj b) σ
  let f := (integralSingularSimplexEquiv 2 (V 2)) g
  have h : ∀ t, f t ≠ 0 := fun t => hs (StdSimplex.map (awSelect22 b).toOrderHom t)
  have z := actualPlaneProbe_outside L f h
  rw [actualPlaneProbe_on,Equiv.symm_apply_apply] at z
  change L (planeTwoProj (((integralSingularChainMap (blockProj b)).f 2).hom (integralSimplexChain 2 σ))) = 0
  rw [integralSimplexChain_map];exact z
theorem fourClosedCup_small_generator (L : planePointChains.X 2 →ₗ[ℤ] ℤ) (s : integralSingularSimplex 4 (V 4))
    (h : s ∈ (ambientSmallDenominator (X:=TopCat.of (V 4)) (blockZero false) (blockZero true)).obj _) :
    fourClosedCup L (integralSimplexChain 4 s) = 0 := by
  obtain ⟨i,hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of (V 4)) _ s).mp h
  unfold fourClosedCup; rw [z22Cup_simplex]; unfold z22Val
  fin_cases i
  · exact mul_eq_zero_of_left (faceProbe_vanishes_on_block L false s (fun t => hi (mem_range_self t))) _
  · exact mul_eq_zero_of_right _ (faceProbe_vanishes_on_block L true s (fun t => hi (mem_range_self t)))
#print axioms fourClosedCup_small_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04

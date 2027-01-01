import P032TE06IntegralPointCycle
import P032TE06PointNaturality
import P032TE06LiteralFourCube

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceLocalSquare
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalCubeChainTransport
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open DG01 DG01.RationalCap TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalPositiveSquare_rationalization :
    originalPositiveSquareChain = fromIntegerBasis 2
      (cubeChain 2 (originalPlaneCubeSimplex 0 1)) := by
  rw [PD04.square_chain_expansion, map_sub]
  simp only [fromIntegerBasis_simplex]
  have h (b : Bool) : originalPositiveTriangle b = PD04.squareSimplex (PD04.planePerm b) := by
    apply (integralSingularSimplexEquiv 2 (PD04.V 2)).injective
    apply ContinuousMap.ext
    intro t
    change PD04.vertexMap (cubeVertex 2 (PD04.planePerm b)) t =
      originalPlaneCubeSimplex 0 1 (PD04.planePerm b) t
    simp only [originalPlaneCubeSimplex, ContinuousMap.coe_mk, zero_add, one_smul]
    exact PD04.signed_cube_realization _ _
  unfold originalPositiveSquareChain
  rw [h false,h true]
  rfl

def originalPlanePositiveClass :
    (originalPunctureRelative originalPlaneTop (0 : PD04.V 2)).homology 2 :=
  HomologicalComplex.homologyMap
    (originalPuncturePairComparison originalPlaneTop (0 : PD04.V 2)).hom 2
    ((integerToRationalRelativeH ({(0 : PD04.V 2)}ᶜ) 2).hom PD04.literalPlaneTwo)

theorem originalPositiveSquare_readback :
    ∃ ha : originalPunctureRelativeCycle originalPlaneTop (0 : PD04.V 2) 1
        originalPositiveSquareChain,
      originalPunctureClass originalPlaneTop (0 : PD04.V 2) 1
        originalPositiveSquareChain ha = originalPlanePositiveClass := by
  rw [originalPositiveSquare_rationalization]
  obtain ⟨ha,hc⟩ := originalIntegerPointChain_readback originalPlaneTop (0 : PD04.V 2) 1
    (originalRelativeTwoCycle ({(0 : PD04.V 2)}ᶜ)
      (cubeChain 2 (originalPlaneCubeSimplex 0 1))
      (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num)))
    (cubeChain 2 (originalPlaneCubeSimplex 0 1)) rfl
  exact ⟨ha,hc.symm⟩

def originalPositiveSquare_relative :
    originalPunctureRelativeCycle originalPlaneTop (0 : PD04.V 2) 1
      originalPositiveSquareChain := Classical.choose originalPositiveSquare_readback

theorem originalPositiveSquare_class :
    originalPunctureClass originalPlaneTop (0 : PD04.V 2) 1
      originalPositiveSquareChain originalPositiveSquare_relative = originalPlanePositiveClass :=
  Classical.choose_spec originalPositiveSquare_readback

theorem originalBlockSplit_avoids :
    Set.MapsTo originalBlockSplit (puncture originalFourTop (0 : PD04.V 4))
      (puncture (actualProduct originalPlaneTop originalPlaneTop) ((0 : PD04.V 2),0)) := by
  intro v hv he
  apply hv
  change v = 0
  have hl : PD04.blockProj false v = 0 := congrArg Prod.fst he
  have hr : PD04.blockProj true v = 0 := congrArg Prod.snd he
  ext i
  fin_cases i
  · exact congrArg (fun z : PD04.V 2 => z 0) hl
  · exact congrArg (fun z : PD04.V 2 => z 1) hl
  · exact congrArg (fun z : PD04.V 2 => z 0) hr
  · exact congrArg (fun z : PD04.V 2 => z 1) hr

/-- The fixed positive original four-cube, rationalized by the original
coefficient transformation and transported by the actual block coordinates. -/
def originalFourPositiveClass :
    (originalPunctureRelative (actualProduct originalPlaneTop originalPlaneTop)
      ((0 : PD04.V 2),0)).homology 4 :=
  HomologicalComplex.homologyMap
    (originalPunctureMap (0 : PD04.V 4) ((0 : PD04.V 2),0)
      originalBlockSplit originalBlockSplit_avoids) 4
    (HomologicalComplex.homologyMap
      (originalPuncturePairComparison originalFourTop (0 : PD04.V 4)).hom 4
      ((integerToRationalRelativeH ({(0 : PD04.V 4)}ᶜ) 4).hom PD04.literalFourClass))

/-- The local product of the two fixed positive square classes is precisely
the original positive four-cube class.  All twenty-four terms and their signs
are retained by the literal chain identity. -/
theorem original_positive_squares_product_is_fixed_four_cube :
    originalLocalProduct originalPlaneTop originalPlaneTop (0 : PD04.V 2) (0 : PD04.V 2)
      originalPlanePositiveClass originalPlanePositiveClass = originalFourPositiveClass := by
  obtain ⟨hc,hclass⟩ := originalIntegerPointChain_readback originalFourTop (0 : PD04.V 4) 3
    PD04.literalFourCycle (cubeChain 4 PD04.fourOriginal) PD04.literalFourCycle_chain
  have hm := originalPunctureClass_map (0 : PD04.V 4) ((0 : PD04.V 2),0)
    originalBlockSplit originalBlockSplit_avoids 3
    (fromIntegerBasis 4 (cubeChain 4 PD04.fourOriginal)) hc
  have hstep := congrArg (fun z : (originalPunctureRelative originalFourTop (0 : PD04.V 4)).homology 4 =>
    (HomologicalComplex.homologyMap
      (originalPunctureMap (0 : PD04.V 4) ((0 : PD04.V 2),0)
        originalBlockSplit originalBlockSplit_avoids) 4).hom z) hclass
  have hcub := hstep.trans hm
  change originalFourPositiveClass = _ at hcub
  rw [hcub]
  rw [← originalPositiveSquare_class]
  rw [originalLocalProduct_representatives]
  congr 1
  exact original_two_squares_shuffle_literal_four_cube

#print axioms originalPositiveSquare_class
#print axioms original_positive_squares_product_is_fixed_four_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06

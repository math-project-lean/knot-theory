import KnotHolonomy.ContractRevision20261109.SourceComplexSquareProduct001

/-! The same original overlap chain is the actual product of the two
complex square boundaries, followed by the original radial torus map.
All identifications take place on the original integral chains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalSquareProductRadial001
open KnotHolonomy.Dots.SharedGeometry DifferentialGeometry.Topology
open SourceOriginalCubeFourClass001 SourceOriginalCubePunctureChains001
open SourceOriginalCubeMayerEvaluation001 SourceOriginalCubeComplexEvaluation001
open SourceComplexProductCover001 SourcePuncturedComplexRadial
open SourceIntegralCarrierBoundary001 SourceSquareBoundaryPaths001
open SourceIntegralSingularProduct001 SourceSingularProductNaturality001
open SourceComplexSquareProduct001
universe u

theorem complex_nonzero_coordinate (z:ℂ) (hz:z≠0) : z.re≠0 ∨ z.im≠0 := by
  by_contra h
  push Not at h
  exact hz (Complex.ext h.1 h.2)

def squareProductPunctureEmbedding : C(PuncturedComplex×PuncturedComplex,OriginalPuncture) where
  toFun z:=⟨complexStandardCoordinates (z.1.val,z.2.val),
    (complexStandardCoordinates_puncture _).mp
      (fun h=>z.1.property (congrArg Prod.fst h))⟩
  continuous_toFun:=squareProductEmbedding.continuous.subtype_mk _

theorem squareProductPunctureEmbedding_left (z:PuncturedComplex×PuncturedComplex) :
    squareProductPunctureEmbedding z∈U := by
  rcases complex_nonzero_coordinate z.1.val z.1.property with hr|hi
  · exact ⟨0,by norm_num,hr⟩
  · exact ⟨1,by norm_num,hi⟩

theorem squareProductPunctureEmbedding_right (z:PuncturedComplex×PuncturedComplex) :
    squareProductPunctureEmbedding z∈V := by
  rcases complex_nonzero_coordinate z.2.val z.2.property with hr|hi
  · exact ⟨2,by norm_num,hr⟩
  · exact ⟨3,by norm_num,hi⟩

def squareProductOverlapEmbedding : C(PuncturedComplex×PuncturedComplex,↥(U∩V)) where
  toFun z:=⟨squareProductPunctureEmbedding z,
    squareProductPunctureEmbedding_left z,squareProductPunctureEmbedding_right z⟩
  continuous_toFun:=squareProductPunctureEmbedding.continuous.subtype_mk _

theorem integralChainMap_comp_apply {X Y Z:Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f:C(X,Y)) (g:C(Y,Z)) (n:ℕ) (a:(integralSingularChains X).X n) :
    (integralSingularChainMap g).f n ((integralSingularChainMap f).f n a)=
      (integralSingularChainMap (g.comp f)).f n a := by
  exact (congrArg (fun k=>k.f n a) (integralSingularChainMap_comp f g)).symm

theorem originalCubeUVChain_actual_product :
    (integralSingularChainMap squareProductOverlapEmbedding).f 2
      (chainProduct11 squareBoundaryChainI squareBoundaryChainI)=originalCubeUVChain := by
  apply integralSingularChainInclusion_injective 2 (U∩V)
  rw [originalCubeUVChain,carrierChain_inclusion]
  apply integralSingularChainInclusion_injective 2 originalPunctureSet
  rw [originalProductPunctureChain,carrierChain_inclusion,
    integralChainMap_comp_apply,integralChainMap_comp_apply]
  exact squareBoundaryProduct_embedding

theorem originalSquareProductTorusMap_comp :
    originalSquareProductTorusMap.comp squareProductOverlapEmbedding=
      puncturedRadial.prodMap puncturedRadial := by
  apply ContinuousMap.ext
  intro z
  rfl

def radialSquareBoundaryChainI : (integralSingularChains Circle).X 1 :=
  (integralSingularChainMap puncturedRadial).f 1 squareBoundaryChainI

theorem radialSquareBoundaryChainI_cycle :
    (integralSingularChains Circle).d 1 0 radialSquareBoundaryChainI=0 := by
  rw [radialSquareBoundaryChainI,←integralSingularChainMap_boundary,
    squareBoundaryChainI_cycle,map_zero]

theorem originalCubeUVChain_radial_product :
    (integralSingularChainMap originalSquareProductTorusMap).f 2 originalCubeUVChain=
      chainProduct11 radialSquareBoundaryChainI radialSquareBoundaryChainI := by
  rw [←originalCubeUVChain_actual_product,integralChainMap_comp_apply,
    originalSquareProductTorusMap_comp,chainProduct11_naturality]
  rfl

#print axioms originalCubeUVChain_actual_product
#print axioms originalCubeUVChain_radial_product
end KnotHolonomy.ContractRevision20261109.SourceOriginalSquareProductRadial001

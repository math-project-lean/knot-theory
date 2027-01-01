import KnotHolonomy.ContractRevision20261109.SourceSquareClockGeometry001
import KnotHolonomy.ContractRevision20261109.SourceOriginalSquareProductRadial001

/-! Literal integral boundaries identify the original signed square
boundary with the ORIGINAL positive circle clock. The basepoint motion
is an actual free homotopy in the punctured plane. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceSquarePositiveClockBoundary001
open DifferentialGeometry.Topology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.CircleFundamentalGroup
open SourceSquareBoundaryPaths001 SourceSquareClockGeometry001 SourceIntegralPathBoundaries001
open SourcePuncturedComplexRadial SourceOriginalSquareProductRadial001
open SourceIntegralSingularProduct001 SourceOriginalCubePunctureChains001
open SourceOriginalCubeComplexEvaluation001

abbrev squareCorner : PuncturedComplex := squarePuncturedVertex ![false,false]

theorem squareCorner_value : squareCorner.val=-1-Complex.I := by
  change (⟨-1,-1⟩:ℂ)=(-1:ℂ)-Complex.I
  apply Complex.ext
  · change (-1:ℝ)=-1-0
    ring
  · change (-1:ℝ)=-0-1
    ring

def clockLoop (z:PuncturedComplex) : Path z z where
  toFun t:=⟨z.val*(positiveLoop t:ℂ),mul_ne_zero z.property (circle_ne_zero _)⟩
  continuous_toFun:=(continuous_const.mul
    (continuous_subtype_val.comp positiveLoop.continuous)).subtype_mk _
  source':=by apply Subtype.ext; simp
  target':=by apply Subtype.ext; simp

theorem clockLoop_corner_value (t:I) :
    (clockLoop squareCorner t).val=cornerClock (2*Real.pi*(t:ℝ)) := by
  change squareCorner.val*(positiveLoop t:ℂ)=_
  rw [squareCorner_value]
  rfl

theorem clockLoop_one_value (t:I) :
    clockLoop (unitCircleInclusion 1) t=unitCircleInclusion (positiveLoop t) := by
  apply Subtype.ext
  change (1:ℂ)*(positiveLoop t:ℂ)=(positiveLoop t:ℂ)
  exact one_mul _

def squareClockHomotopy : C(I×I,PuncturedComplex) where
  toFun q:=⟨complexBlend q.1 (squareBoundaryLoop q.2).val
    (cornerClock (2*Real.pi*(q.2:ℝ))),squareClockBlend_ne_zero q.1 q.2⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    have hs:Continuous (fun q:I×I=>(q.1:ℝ)):=continuous_subtype_val.comp continuous_fst
    have ht:Continuous (fun q:I×I=>(q.2:ℝ)):=continuous_subtype_val.comp continuous_snd
    have hp:Continuous (fun q:I×I=>(squareBoundaryLoop q.2).val):=
      continuous_subtype_val.comp (squareBoundaryLoop.continuous.comp continuous_snd)
    have hc:Continuous (fun q:I×I=>cornerClock (2*Real.pi*(q.2:ℝ))):=
      continuous_const.mul (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul ht)))
    exact ((continuous_const.sub hs).smul hp).add (hs.smul hc)

theorem squareClockHomotopy_zero (t:I) : squareClockHomotopy (0,t)=squareBoundaryLoop t := by
  apply Subtype.ext
  change complexBlend 0 _ _=_
  simp [complexBlend]

theorem squareClockHomotopy_one (t:I) : squareClockHomotopy (1,t)=clockLoop squareCorner t := by
  apply Subtype.ext
  rw [clockLoop_corner_value]
  change complexBlend 1 _ _=_
  simp [complexBlend]

theorem squareClockHomotopy_side (s:I) : squareClockHomotopy (s,0)=squareClockHomotopy (s,1) := by
  apply Subtype.ext
  change complexBlend s (squareBoundaryLoop 0).val (cornerClock (2*Real.pi*(0:ℝ)))=
    complexBlend s (squareBoundaryLoop 1).val (cornerClock (2*Real.pi*(1:ℝ)))
  rw [Path.source,Path.target]
  simp [cornerClock]

theorem squareCornerBlend_ne_zero (s:I) : complexBlend s (-1-Complex.I) 1≠0 := by
  intro he
  have hi:=congrArg Complex.im he
  rw [complexBlend_im] at hi
  norm_num at hi
  have hs:(s:ℝ)=1 := by linarith
  have hr:=congrArg Complex.re he
  rw [complexBlend_re] at hr
  norm_num [hs] at hr

def cornerMoveHomotopy : C(I×I,PuncturedComplex) where
  toFun q:=⟨complexBlend q.1 (-1-Complex.I) 1*(positiveLoop q.2:ℂ),
    mul_ne_zero (squareCornerBlend_ne_zero q.1) (circle_ne_zero _)⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    have hs:Continuous (fun q:I×I=>(q.1:ℝ)):=continuous_subtype_val.comp continuous_fst
    have hc:Continuous (fun q:I×I=>complexBlend q.1 (-1-Complex.I) 1):=
      ((continuous_const.sub hs).smul continuous_const).add (hs.smul continuous_const)
    exact hc.mul (continuous_subtype_val.comp (positiveLoop.continuous.comp continuous_snd))

theorem cornerMoveHomotopy_zero (t:I) : cornerMoveHomotopy (0,t)=clockLoop squareCorner t := by
  apply Subtype.ext
  change complexBlend 0 (-1-Complex.I) 1*(positiveLoop t:ℂ)=squareCorner.val*(positiveLoop t:ℂ)
  rw [squareCorner_value]
  simp [complexBlend]

theorem cornerMoveHomotopy_one (t:I) :
    cornerMoveHomotopy (1,t)=clockLoop (unitCircleInclusion 1) t := by
  rw [clockLoop_one_value]
  apply Subtype.ext
  change complexBlend 1 (-1-Complex.I) 1*(positiveLoop t:ℂ)=(positiveLoop t:ℂ)
  simp [complexBlend]

theorem cornerMoveHomotopy_side (s:I) : cornerMoveHomotopy (s,0)=cornerMoveHomotopy (s,1) := by
  apply Subtype.ext
  change complexBlend s (-1-Complex.I) 1*(positiveLoop 0:ℂ)=
    complexBlend s (-1-Complex.I) 1*(positiveLoop 1:ℂ)
  rw [Path.source,Path.target]

def squarePositiveClockComparisonI : (integralSingularChains PuncturedComplex).X 2 :=
  squareBoundaryLoopComparison-freeHomotopyChainI squareClockHomotopy-
    freeHomotopyChainI cornerMoveHomotopy

theorem squarePositiveClockComparisonI_boundary :
    (integralSingularChains PuncturedComplex).d 2 1 squarePositiveClockComparisonI=
      squareBoundaryChainI-pathChainI (clockLoop (unitCircleInclusion 1)) := by
  rw [squarePositiveClockComparisonI,map_sub,map_sub,squareBoundaryLoopComparison_boundary,
    freeHomotopyChainI_boundary squareClockHomotopy squareBoundaryLoop (clockLoop squareCorner)
      squareClockHomotopy_zero squareClockHomotopy_one squareClockHomotopy_side,
    freeHomotopyChainI_boundary cornerMoveHomotopy (clockLoop squareCorner)
      (clockLoop (unitCircleInclusion 1)) cornerMoveHomotopy_zero cornerMoveHomotopy_one
      cornerMoveHomotopy_side]
  abel

theorem radialClockOne_chain :
    (integralSingularChainMap puncturedRadial).f 1
      (pathChainI (clockLoop (unitCircleInclusion 1)))=pathChainI positiveLoop := by
  rw [pathChainI,integralSimplexChain_map,pathChainI]
  congr 1
  apply (integralSingularSimplexEquiv 1 Circle).injective
  apply ContinuousMap.ext
  intro t
  change puncturedRadial (clockLoop (unitCircleInclusion 1) (oneSimplexHomeomorph t))=
    positiveLoop (oneSimplexHomeomorph t)
  rw [clockLoop_one_value]
  exact congrArg (fun f:C(Circle,Circle)=>f (positiveLoop (oneSimplexHomeomorph t)))
    puncturedRadial_unitCircleInclusion

def radialSquareClockComparisonI : (integralSingularChains Circle).X 2 :=
  (integralSingularChainMap puncturedRadial).f 2 squarePositiveClockComparisonI

theorem radialSquareClockComparisonI_boundary :
    (integralSingularChains Circle).d 2 1 radialSquareClockComparisonI=
      radialSquareBoundaryChainI-pathChainI positiveLoop := by
  rw [radialSquareClockComparisonI,←integralSingularChainMap_boundary,
    squarePositiveClockComparisonI_boundary,map_sub,radialClockOne_chain]
  rfl

def originalRadialClockTorusBoundaryI : (integralSingularChains (Circle×Circle)).X 3 :=
  chainProduct21 radialSquareClockComparisonI radialSquareBoundaryChainI-
    chainProduct12 (pathChainI positiveLoop) radialSquareClockComparisonI

theorem originalRadialClockTorusBoundaryI_boundary :
    (integralSingularChains (Circle×Circle)).d 3 2 originalRadialClockTorusBoundaryI=
      (integralSingularChainMap originalSquareProductTorusMap).f 2 originalCubeUVChain-
        chainProduct11 (pathChainI positiveLoop) (pathChainI positiveLoop) := by
  rw [originalCubeUVChain_radial_product]
  exact chainProduct11_change_by_boundaries _ _ _ _ _ _ (pathChainI_loop_cycle positiveLoop)
    radialSquareBoundaryChainI_cycle radialSquareClockComparisonI_boundary
    radialSquareClockComparisonI_boundary

#print axioms squarePositiveClockComparisonI_boundary
#print axioms originalRadialClockTorusBoundaryI_boundary
end KnotHolonomy.ContractRevision20261109.SourceSquarePositiveClockBoundary001

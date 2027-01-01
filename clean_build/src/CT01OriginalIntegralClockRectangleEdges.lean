import CT01OriginalIntegralClockRectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Convexity DifferentialGeometry.Topology
open scoped unitInterval Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralClockRectangleEdges
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT01OutgoingSameSeamSupportedChain CT01OriginalIntegralClockRectangle CT01OriginalClockPrismLocalization
local notation "J" => unitInterval
local notation "Q" => J × J
local notation "B" => J × Circle
local notation "S" => StdSimplex ℝ (Fin 2)

def oneCoord : C(S,J) := ⟨oneSimplexHomeomorph,oneSimplexHomeomorph.continuous⟩

def angularArcChain (f : C(J,Circle)) : (chains Circle).X 1 :=
  integralSimplexChain 1 (singularSimplex (f.comp oneCoord))

def verticalClockChain (θ : Circle) : (chains B).X 1 :=
  integralSimplexChain 1 (singularSimplex
    (⟨fun q : S => (oneCoord q,θ),oneCoord.continuous.prodMk continuous_const⟩ : C(S,B)))

private theorem simplexCoord01 (p : S) : simplexInterval ![0,1] p = oneCoord p := by
  apply Subtype.ext
  change (∑ i : Fin 2,p.weights i * (![0,1] i : ℝ)) = (oneSimplexHomeomorph p : ℝ)
  simp [Fin.sum_univ_two,oneSimplexHomeomorph,StdSimplex.homeomorphI_apply_coe]

private theorem simplexCoordConstant (u : J) (p : S) : simplexInterval ![u,u] p = u := by
  apply Subtype.ext
  change (∑ i : Fin 2,p.weights i * (![u,u] i).val) = u.val
  have h : (fun i : Fin 2 => (![u,u] i : J).val) = fun _ => u.val := by
    funext i; fin_cases i <;> rfl
  change (∑ i : Fin 2,p.weights i * (fun k : Fin 2 => (![u,u] k : J).val) i) = _
  rw [h,←Finset.sum_mul,p.total_of_fintype,one_mul]

private theorem horizontalSquare (u : J) (p : S) :
    simplexSquare ![(u,0),(u,1)] p = (u,oneCoord p) :=
  Prod.ext (simplexCoordConstant u p) (simplexCoord01 p)

private theorem verticalSquare (u : J) (p : S) :
    simplexSquare ![(0,u),(1,u)] p = (oneCoord p,u) :=
  Prod.ext (simplexCoord01 p) (simplexCoordConstant u p)

theorem push_integral_simplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (n : ℕ) (s : C(StdSimplex ℝ (Fin (n+1)),X)) :
    (push f).f n (integralSimplexChain n (singularSimplex s)) =
      integralSimplexChain n (singularSimplex (f.comp s)) := by
  let coef := integralSingularCoefficients
  let j := TopCat.toSSet.map (TopCat.ofHom f)
  have E : (singularSet X).ιChainComplex (singularSimplex s) ≫ (SSet.chainComplexMap j coef).f n =
      (singularSet Y).ιChainComplex (singularSimplex (f.comp s)) := by
    rw [SSet.ι_chainComplexMap_f]
    rfl
  exact ConcreteCategory.congr_hom E (show coef from ⟨1⟩)

theorem rectangle_horizontal (f : C(J,Circle)) (u : J) :
    rectangleEdge (rectangleMap f) (u,0) (u,1) =
      (push (prismEnd u)).f 1 (angularArcChain f) := by
  unfold angularArcChain
  rw [push_integral_simplex]
  unfold rectangleEdge vertexSimplex
  apply congrArg (integralSimplexChain 1)
  congr 1
  apply ContinuousMap.ext
  intro p
  change (rectangleMap f) (simplexSquare ![(u,0),(u,1)] p) = (u,f (oneCoord p))
  rw [horizontalSquare]
  rfl

theorem rectangle_vertical (f : C(J,Circle)) (u : J) :
    rectangleEdge (rectangleMap f) (0,u) (1,u) = verticalClockChain (f u) := by
  unfold rectangleEdge vertexSimplex verticalClockChain
  apply congrArg (integralSimplexChain 1)
  congr 1
  apply ContinuousMap.ext
  intro p
  change (rectangleMap f) (simplexSquare ![(0,u),(1,u)] p) = (oneCoord p,f u)
  rw [verticalSquare]
  rfl

/-- Exact naturality of the two displayed affine source triangles, not a
hypothesis about the historical full prism implementation. -/
theorem rectangleZ_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(Q,X)) (g : C(X,Y)) :
    (push g).f 2 (rectangleZ F) = rectangleZ (g.comp F) := by
  change ((push g).f 2).hom _ = _
  rw [rectangleZ,rectangleZ,map_sub]
  unfold rectangleTriangle vertexSimplex
  change (push g).f 2 (integralSimplexChain _ _) - (push g).f 2 (integralSimplexChain _ _) = _
  rw [push_integral_simplex,push_integral_simplex]
  rfl

theorem rectangleZ_endpoint_formula (f : C(J,Circle)) :
    (chains B).d 2 1 (rectangleZ (rectangleMap f)) =
      (push (prismEnd 1)).f 1 (angularArcChain f) - (push (prismEnd 0)).f 1 (angularArcChain f) +
      verticalClockChain (f 0) - verticalClockChain (f 1) := by
  rw [rectangleZ_boundary,rectangle_horizontal,rectangle_horizontal,rectangle_vertical,rectangle_vertical]

#print axioms rectangleZ_push
#print axioms rectangleZ_endpoint_formula
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralClockRectangleEdges

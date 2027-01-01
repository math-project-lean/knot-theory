import CT01OriginalClockPrismLocalization
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Convexity DifferentialGeometry.Topology
open scoped unitInterval Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralClockRectangle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT01OutgoingSameSeamSupportedChain

local notation "J" => unitInterval
local notation "Q" => J × J
local notation "B" => J × Circle
local notation "S" => StdSimplex ℝ (Fin 2)

def rectangleMap (θ : C(J,Circle)) : C(Q,B) :=
  ⟨fun p => (p.1,θ p.2),continuous_fst.prodMk (θ.continuous.comp continuous_snd)⟩

def rectangleEdge {X : Type} [TopologicalSpace X] (F : C(Q,X)) (a b : Q) : (chains X).X 1 :=
  integralSimplexChain 1 (vertexSimplex F ![a,b])

def rectangleTriangle {X : Type} [TopologicalSpace X] (F : C(Q,X)) (a b c : Q) : (chains X).X 2 :=
  integralSimplexChain 2 (vertexSimplex F ![a,b,c])

def rectangleZ {X : Type} [TopologicalSpace X] (F : C(Q,X)) : (chains X).X 2 :=
  rectangleTriangle F (0,0) (1,0) (1,1) - rectangleTriangle F (0,0) (0,1) (1,1)

private theorem rectangleTriangle_boundary {X : Type} [TopologicalSpace X] (F : C(Q,X))
    (a b c : Q) : (chains X).d 2 1 (rectangleTriangle F a b c) =
      rectangleEdge F b c - rectangleEdge F a c + rectangleEdge F a b := by
  let coeffZ := integralSingularCoefficients
  let C := (singularSet X).chainComplex coeffZ
  have e₀ : (singularSet X).δ 0 (vertexSimplex F ![a,b,c]) =
      vertexSimplex F ![b,c] := by rw [vertexSimplex_face]; rfl
  have e₁ : (singularSet X).δ 1 (vertexSimplex F ![a,b,c]) =
      vertexSimplex F ![a,c] := by rw [vertexSimplex_face]; rfl
  have e₂ : (singularSet X).δ 2 (vertexSimplex F ![a,b,c]) =
      vertexSimplex F ![a,b] := by rw [vertexSimplex_face]; rfl
  let e (u v : Q) : coeffZ ⟶ C.X 1 := (singularSet X).ιChainComplex (vertexSimplex F ![u,v])
  have h : (singularSet X).ιChainComplex (vertexSimplex F ![a,b,c]) ≫ C.d 2 1 =
      e b c - e a c + e a b := by
    dsimp only [C]
    rw [SSet.ιChainComplex_d]
    (simp [Fin.sum_univ_three,e₀,e₁,e₂,e]; abel)
  exact ConcreteCategory.congr_hom h (show coeffZ from ⟨1⟩)

theorem rectangleZ_boundary {X : Type} [TopologicalSpace X] (F : C(Q,X)) :
    (chains X).d 2 1 (rectangleZ F) =
      rectangleEdge F (1,0) (1,1) - rectangleEdge F (0,0) (0,1) +
      rectangleEdge F (0,0) (1,0) - rectangleEdge F (0,1) (1,1) := by
  change ((chains X).d 2 1).hom
    (rectangleTriangle F (0,0) (1,0) (1,1) - rectangleTriangle F (0,0) (0,1) (1,1)) = _
  rw [map_sub]
  change (chains X).d 2 1 (rectangleTriangle F (0,0) (1,0) (1,1)) -
    (chains X).d 2 1 (rectangleTriangle F (0,0) (0,1) (1,1)) = _
  rw [rectangleTriangle_boundary,rectangleTriangle_boundary]
  abel

/-- This is an integral oriented B−A rectangle in the exact clock-first
order. The theorem computes its signed four-side boundary on the NO-SWAP
physical retained-square coordinates after arbitrary continuous posting. -/
theorem retained_rectangleZ_signed_boundary (F : C(Q,B)) :
    (chains B).d 2 1 (rectangleZ F) =
      rectangleEdge F (1,0) (1,1) - rectangleEdge F (0,0) (0,1) +
      rectangleEdge F (0,0) (1,0) - rectangleEdge F (0,1) (1,1) :=
  rectangleZ_boundary F

#print axioms rectangleZ_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalIntegralClockRectangle

import CT01OriginalIntegralClockRectangleEdges
import CT01OriginalPositiveIntegralLoopClipping

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Convexity DifferentialGeometry.Topology
open scoped Simplicial unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalThinClockThreeArcs
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261109.SourceSingularSquareSubdivision
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open CT01OutgoingSameSeamSupportedChain

private def timeSimplexZ {X : Type} [TopologicalSpace X] (f : C(unitInterval,X)) {n : ℕ}
    (v : Fin (n+1) → unitInterval) : (singularSet X) _⦋n⦌ :=
  singularSimplex (f.comp (simplexInterval v))

private theorem timeSimplexZ_face {X : Type} [TopologicalSpace X] (f : C(unitInterval,X)) {n : ℕ}
    (v : Fin (n+2) → unitInterval) (i : Fin (n+2)) :
    (singularSet X).δ i (timeSimplexZ f v) = timeSimplexZ f (v ∘ i.succAbove) := by
  rw [timeSimplexZ,singularSimplex_face,timeSimplexZ]
  congr 1
  ext p
  exact congrArg f (simplexInterval_map v i.succAbove p)

private def positiveArcZ (a b : unitInterval) : (chains Circle).X 1 :=
  integralSimplexChain 1 (timeSimplexZ positiveLoop.toContinuousMap ![a,b])

private def positiveTriangleZ (a b c : unitInterval) : (chains Circle).X 2 :=
  integralSimplexChain 2 (timeSimplexZ positiveLoop.toContinuousMap ![a,b,c])

private theorem positiveTriangleZ_boundary (a b c : unitInterval) :
    (chains Circle).d 2 1 (positiveTriangleZ a b c) =
      positiveArcZ a b + positiveArcZ b c - positiveArcZ a c := by
  let f := positiveLoop.toContinuousMap
  have e₀ : (singularSet Circle).δ 0 (timeSimplexZ f ![a,b,c]) =
      timeSimplexZ f ![b,c] := by rw [timeSimplexZ_face]; rfl
  have e₁ : (singularSet Circle).δ 1 (timeSimplexZ f ![a,b,c]) =
      timeSimplexZ f ![a,c] := by rw [timeSimplexZ_face]; rfl
  have e₂ : (singularSet Circle).δ 2 (timeSimplexZ f ![a,b,c]) =
      timeSimplexZ f ![a,b] := by rw [timeSimplexZ_face]; rfl
  let coeffZ := integralSingularCoefficients
  let C := (singularSet Circle).chainComplex coeffZ
  let e (u v : unitInterval) : coeffZ ⟶ C.X 1 :=
    (singularSet Circle).ιChainComplex (timeSimplexZ f ![u,v])
  have h : (singularSet Circle).ιChainComplex (timeSimplexZ f ![a,b,c]) ≫ C.d 2 1 =
      e a b + e b c - e a c := by
    dsimp only [C]
    rw [SSet.ιChainComplex_d]
    (simp [Fin.sum_univ_three,e₀,e₁,e₂,e]; abel)
  exact ConcreteCategory.congr_hom h (show coeffZ from ⟨1⟩)

private theorem full_arc_native : positiveArcZ 0 1 = originalPositiveCircleChain := by
  unfold positiveArcZ originalPositiveCircleChain timeSimplexZ
  apply congrArg (integralSimplexChain 1)
  change singularSimplex _ = singularSimplex (positiveLoop.toContinuousMap.comp
    ⟨oneSimplexHomeomorph,oneSimplexHomeomorph.continuous⟩)
  congr 1
  apply ContinuousMap.ext
  intro p
  apply congrArg positiveLoop
  apply Subtype.ext
  simp [simplexInterval,Fin.sum_univ_two,oneSimplexHomeomorph,StdSimplex.homeomorphI_apply_coe]

open CT01OriginalIntegralClockRectangleEdges CT01OriginalPositiveIntegralLoopClipping
open CT01ActualRetainedClockAngleSquare

def quarter₁ : unitInterval := ⟨1/4,by norm_num⟩
def quarter₃ : unitInterval := ⟨3/4,by norm_num⟩

def restrictLoopTime (a b : unitInterval) : C(unitInterval,unitInterval) := by
  let f : ℝ → ℝ := fun u => (1-u)*a.val+u*b.val
  have inI (u : unitInterval) : f u.val ∈ unitInterval := by
    change 0 ≤ (1-u.val)*a.val+u.val*b.val ∧ (1-u.val)*a.val+u.val*b.val ≤ 1
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) a.property.1)
      (mul_nonneg u.property.1 b.property.1),?_⟩
    have h₁ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr u.property.2)
    have h₂ := mul_le_mul_of_nonneg_left b.property.2 u.property.1
    linarith
  exact ⟨fun u => ⟨f u.val,inI u⟩,
    ((show Continuous f by dsimp [f]; fun_prop).comp continuous_subtype_val).subtype_mk inI⟩

def loopArc (a b : unitInterval) : C(unitInterval,Circle) :=
  positiveLoop.toContinuousMap.comp (restrictLoopTime a b)

theorem loopArc_zero (a b : unitInterval) : loopArc a b 0 = positiveLoop a := by
  apply congrArg positiveLoop
  apply Subtype.ext
  change (1-(0:ℝ))*a.val+0*b.val = a.val
  ring

theorem loopArc_one (a b : unitInterval) : loopArc a b 1 = positiveLoop b := by
  apply congrArg positiveLoop
  apply Subtype.ext
  change (1-(1:ℝ))*a.val+1*b.val = b.val
  ring

private theorem loopArc_chain (a b : unitInterval) :
    angularArcChain (loopArc a b) = positiveArcZ a b := by
  unfold angularArcChain positiveArcZ timeSimplexZ
  apply congrArg (integralSimplexChain 1)
  congr 1
  apply ContinuousMap.ext
  intro p
  apply congrArg positiveLoop
  apply Subtype.ext
  change (1-(oneSimplexHomeomorph p : ℝ))*a.val+(oneSimplexHomeomorph p : ℝ)*b.val =
    (∑ i : Fin 2,p.weights i * (![a,b] i).val)
  have h : (∑ i : Fin 2,p.weights i) = 1 := p.total_of_fintype
  rw [Fin.sum_univ_two] at h
  have hu : (oneSimplexHomeomorph p : ℝ) = p.weights 1 := by
    simp [oneSimplexHomeomorph,StdSimplex.homeomorphI_apply_coe]
  rw [hu,Fin.sum_univ_two]
  change (1-p.weights 1)*a.val+p.weights 1*b.val =
    p.weights 0*a.val+p.weights 1*b.val
  have hh : 1-p.weights 1 = p.weights 0 := by linarith
  rw [hh]

/-- Same actual native integral loop split into its three affine
quarter-traversals. The missing term is the boundary of two explicit
angular triangles, before either posting or taking a quotient. -/
theorem native_positive_loop_three_arcs :
    ∃ w : (chains Circle).X 2,
      (chains Circle).d 2 1 w = originalPositiveCircleChain -
        (angularArcChain (loopArc 0 quarter₁) +
          angularArcChain (loopArc quarter₁ quarter₃) +
          angularArcChain (loopArc quarter₃ 1)) := by
  refine ⟨-(positiveTriangleZ 0 quarter₁ 1 + positiveTriangleZ quarter₁ quarter₃ 1),?_⟩
  change ((chains Circle).d 2 1).hom _ = _
  rw [map_neg,map_add]
  change -((chains Circle).d 2 1 (positiveTriangleZ 0 quarter₁ 1) +
    (chains Circle).d 2 1 (positiveTriangleZ quarter₁ quarter₃ 1)) = _
  rw [positiveTriangleZ_boundary,positiveTriangleZ_boundary,loopArc_chain,loopArc_chain,loopArc_chain,full_arc_native]
  abel

theorem native_middle_arc_exact_physical_angle :
    loopArc quarter₁ quarter₃ = originalIntegralPositiveMiddleAngleMap := by
  apply ContinuousMap.ext
  intro u
  change Circle.exp (2*Real.pi*((1-u.val)*(1/4)+u.val*(3/4))) =
    Circle.exp (Real.pi/2+Real.pi*u.val)
  apply congrArg Circle.exp
  ring

theorem native_left_arc_avoids (u : unitInterval) :
    loopArc 0 quarter₁ u ≠ Circle.exp Real.pi := by
  apply positiveLoop_outer_times_avoid_center
  left
  change (1-u.val)*0+u.val*(1/4) ≤ 1/4
  linarith [u.property.2]

theorem native_right_arc_avoids (u : unitInterval) :
    loopArc quarter₃ 1 u ≠ Circle.exp Real.pi := by
  apply positiveLoop_outer_times_avoid_center
  right
  change 3/4 ≤ (1-u.val)*(3/4)+u.val*1
  linarith [u.property.1]

theorem native_positive_loop_closes : positiveLoop 0 = positiveLoop 1 :=
  positiveLoop.source.trans positiveLoop.target.symm

#print axioms native_positive_loop_three_arcs
#print axioms native_middle_arc_exact_physical_angle
#print axioms native_left_arc_avoids
#print axioms native_right_arc_avoids
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalThinClockThreeArcs

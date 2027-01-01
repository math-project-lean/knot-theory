import CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Convexity DifferentialGeometry.Topology
open scoped Simplicial unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalPositiveIntegralLoopClipping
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

private theorem loopReal (s : unitInterval) :
    (positiveLoop s : ℂ).re = Real.cos (2*Real.pi*(s:ℝ)) := by
  change (Circle.exp (2*Real.pi*(s:ℝ)) : ℂ).re = _
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_re _

/-- The exact two closed exterior time ranges of the original one-turn loop
avoid the local point, including both cut endpoints. -/
theorem positiveLoop_outer_times_avoid_center (s : unitInterval)
    (hs : (s:ℝ) ≤ 1/4 ∨ 3/4 ≤ (s:ℝ)) :
    positiveLoop s ≠ Circle.exp Real.pi := by
  have hp := Real.pi_pos
  have h₀ : 0 ≤ (s:ℝ) := s.property.1
  have h₁ : (s:ℝ) ≤ 1 := s.property.2
  have hc : 0 ≤ Real.cos (2*Real.pi*(s:ℝ)) := by
    rcases hs with hl | hr
    · have hlo := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) h₀
      have hhi := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*Real.pi by positivity)
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    · have e : 2*Real.pi*(s:ℝ) = (2*Real.pi*(s:ℝ)-2*Real.pi)+2*Real.pi := by ring
      rw [e, Real.cos_add_two_pi]
      have hlo := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*Real.pi by positivity)
      have hhi := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*Real.pi by positivity)
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  intro he
  have hr := congrArg (fun z : Circle => (z : ℂ).re) he
  rw [loopReal, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at hr
  linarith

private theorem simplexInterval_bounds (a b : unitInterval) (hab : (a:ℝ) ≤ (b:ℝ))
    (p : StdSimplex ℝ (Fin 2)) :
    (a:ℝ) ≤ (simplexInterval ![a,b] p : ℝ) ∧
      (simplexInterval ![a,b] p : ℝ) ≤ (b:ℝ) := by
  change (a:ℝ) ≤ ∑ i : Fin 2, p.weights i * (![a,b] i).val ∧
    (∑ i : Fin 2, p.weights i * (![a,b] i).val) ≤ (b:ℝ)
  have ht : p.weights 0 + p.weights 1 = 1 := by
    simpa only [Fin.sum_univ_two] using p.total_of_fintype
  simp only [Fin.sum_univ_two]
  change (a:ℝ) ≤ p.weights 0*(a:ℝ)+p.weights 1*(b:ℝ) ∧
    p.weights 0*(a:ℝ)+p.weights 1*(b:ℝ) ≤ (b:ℝ)
  have ha := mul_le_mul_of_nonneg_left hab (p.weights_nonneg 1)
  have hb := mul_le_mul_of_nonneg_left hab (p.weights_nonneg 0)
  have hta := congrArg (fun r : ℝ => r*(a:ℝ)) ht
  have htb := congrArg (fun r : ℝ => r*(b:ℝ)) ht
  constructor <;> nlinarith

/-- Both exact outer singular edges take values in the actual complement.
The full outer arcs are not asserted to lie in the *local* excision interval. -/
theorem original_outer_simplex_images_avoid_puncture
    (p : StdSimplex ℝ (Fin 2)) :
    let l : unitInterval := ⟨1/4, by norm_num⟩
    let r : unitInterval := ⟨3/4, by norm_num⟩
    positiveLoop (simplexInterval ![0,l] p) ∈ ({Circle.exp Real.pi} : Set Circle)ᶜ ∧
    positiveLoop (simplexInterval ![r,1] p) ∈ ({Circle.exp Real.pi} : Set Circle)ᶜ := by
  dsimp only
  constructor
  · exact positiveLoop_outer_times_avoid_center _ (Or.inl
      (simplexInterval_bounds 0 ⟨1/4, by norm_num⟩ (by norm_num) p).2)
  · exact positiveLoop_outer_times_avoid_center _ (Or.inr
      (simplexInterval_bounds ⟨3/4, by norm_num⟩ 1 (by norm_num) p).1)


abbrev integralAngularComplement : Set Circle := ({Circle.exp Real.pi} : Set Circle)ᶜ

def originalIntegralPositiveMiddleArc : (chains Circle).X 1 :=
  positiveArcZ ⟨1/4, by norm_num⟩ ⟨3/4, by norm_num⟩

private theorem included_positive_outer (a b : unitInterval)
    (h : ∀ p : StdSimplex ℝ (Fin 2),
      positiveLoop (simplexInterval ![a,b] p) ∈ integralAngularComplement) :
    ∃ v : (chains (↥integralAngularComplement)).X 1,
      (push (singularSubspaceInclusion integralAngularComplement)).f 1 v = positiveArcZ a b := by
  let F : C(StdSimplex ℝ (Fin 2), ↥integralAngularComplement) :=
    ⟨fun p => ⟨positiveLoop (simplexInterval ![a,b] p),h p⟩,
      (positiveLoop.continuous.comp (simplexInterval ![a,b]).continuous).subtype_mk _⟩
  refine ⟨integralSimplexChain 1 (singularSimplex F),?_⟩
  let coeffZ := integralSingularCoefficients
  let j := TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion integralAngularComplement))
  have E :
      (singularSet (↥integralAngularComplement)).ιChainComplex (singularSimplex F) ≫
        (SSet.chainComplexMap j coeffZ).f 1 =
      (singularSet Circle).ιChainComplex (timeSimplexZ positiveLoop.toContinuousMap ![a,b]) := by
    rw [SSet.ι_chainComplexMap_f]
    rfl
  exact ConcreteCategory.congr_hom E (show coeffZ from ⟨1⟩)

/-- Exact integral representative of the positive native loop in the
punctured angular quotient, with the actual same increasing middle arc. -/
theorem original_positive_integral_loop_clips_to_middle :
    ∃ u : (chains Circle).X 2, ∃ v : (chains (↥integralAngularComplement)).X 1,
      originalPositiveCircleChain - originalIntegralPositiveMiddleArc =
      (chains Circle).d 2 1 u +
      (push (singularSubspaceInclusion integralAngularComplement)).f 1 v := by
  let l : unitInterval := ⟨1/4, by norm_num⟩
  let r : unitInterval := ⟨3/4, by norm_num⟩
  let j := push (singularSubspaceInclusion integralAngularComplement)
  obtain ⟨v₀,h₀⟩ := included_positive_outer 0 l (fun p => (original_outer_simplex_images_avoid_puncture p).1)
  obtain ⟨v₁,h₁⟩ := included_positive_outer r 1 (fun p => (original_outer_simplex_images_avoid_puncture p).2)
  refine ⟨-(positiveTriangleZ 0 l 1 + positiveTriangleZ l r 1),v₀+v₁,?_⟩
  change originalPositiveCircleChain - positiveArcZ l r =
    ((chains Circle).d 2 1).hom (-(positiveTriangleZ 0 l 1 + positiveTriangleZ l r 1)) +
      (j.f 1).hom (v₀+v₁)
  rw [map_neg,map_add,map_add]
  change originalPositiveCircleChain - positiveArcZ l r =
    -((chains Circle).d 2 1 (positiveTriangleZ 0 l 1) + (chains Circle).d 2 1 (positiveTriangleZ l r 1)) +
      (j.f 1 v₀+j.f 1 v₁)
  rw [positiveTriangleZ_boundary,positiveTriangleZ_boundary,h₀,h₁,full_arc_native]
  abel

open CT01ActualRetainedClockAngleSquare

def originalIntegralPositiveMiddleAngleMap : C(unitInterval,Circle) :=
  ⟨fun v => Circle.exp (outgoingAngle v),
    Circle.exp.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩

/-- Positive clipping is literally the angular factor used by the
verified physical retained square, not a reflected or rotated arc. -/
theorem original_positive_integral_middle_is_retained_angle :
    originalIntegralPositiveMiddleArc =
      integralSimplexChain 1 (singularSimplex (originalIntegralPositiveMiddleAngleMap.comp
        ⟨oneSimplexHomeomorph,oneSimplexHomeomorph.continuous⟩)) := by
  change integralSimplexChain 1 (timeSimplexZ positiveLoop.toContinuousMap
    ![⟨1/4, by norm_num⟩, ⟨3/4, by norm_num⟩]) = _
  apply congrArg (integralSimplexChain 1)
  unfold timeSimplexZ
  congr 1
  apply ContinuousMap.ext
  intro p
  change Circle.exp (2*Real.pi*(simplexInterval ![⟨1/4, by norm_num⟩, ⟨3/4, by norm_num⟩] p : ℝ)) =
    Circle.exp (Real.pi/2+Real.pi*(oneSimplexHomeomorph p : ℝ))
  have t : p.weights 0 + p.weights 1 = 1 := by
    have h : (∑ i : Fin 2, p.weights i) = 1 := p.total_of_fintype
    rw [Fin.sum_univ_two] at h
    exact h
  have u : (oneSimplexHomeomorph p : ℝ) = p.weights 1 := by
    simp [oneSimplexHomeomorph,StdSimplex.homeomorphI_apply_coe]
  apply congrArg Circle.exp
  simp only [u]
  have htime : (simplexInterval ![⟨1/4, by norm_num⟩, ⟨3/4, by norm_num⟩] p : ℝ) =
      p.weights 0*(1/4)+p.weights 1*(3/4) := by
    change (∑ i : Fin 2,p.weights i*(![1/4,3/4] i : ℝ)) = _
    rw [Fin.sum_univ_two]
    rfl
  have h0 : p.weights 0 = 1 - p.weights 1 := by linarith
  rw [htime,h0]
  ring

#print axioms original_positive_integral_loop_clips_to_middle
#print axioms original_positive_integral_middle_is_retained_angle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalPositiveIntegralLoopClipping

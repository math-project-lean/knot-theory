import KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
import KnotHolonomy.ContractRevision20261029.TraceOneTwoExteriorAlgebra
import KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

/-!
The actual adjoint curvature trace square is a genuine alternating four-form.
Its six-shuffle evaluation is exactly the original traceWedgeCoefficient,
including the 31 convention. This supplies basis-independent signed density
for the same weak curvature; it does not assert global Stokes or assign energy.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionContinuity
open KnotHolonomy.ContractRevision20261029.NativeRelativeTransgressionPullback
open KnotHolonomy.ContractRevision20261029.TraceOneTwoExteriorAlgebra
open KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

def traceTwoTwoPre (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    T →L[ℝ] (T [⋀^Fin 3]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => traceOneTwoWedge V (F.toContinuousMultilinearMap.curryLeft X) G
      map_add' := by
        intro X Y
        rw [map_add, traceOneTwoWedge_add_left]
      map_smul' := by
        intro c X
        rw [map_smul, traceOneTwoWedge_smul_left]
        rfl }

theorem traceTwoTwoPre_apply (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (X : T) (w : Fin 3 → T) :
    traceTwoTwoPre V F G X w =
      realTraceProduct V (F ![X,w 0]) (G ![w 1,w 2]) -
      realTraceProduct V (F ![X,w 1]) (G ![w 0,w 2]) +
      realTraceProduct V (F ![X,w 2]) (G ![w 0,w 1]) := by
  change traceOneTwoWedge V (F.toContinuousMultilinearMap.curryLeft X) G w = _
  rw [traceOneTwoWedge_apply]
  rfl

theorem adjointTwoForm_swap (F : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (X Y : T) :
    F ![Y,X] = -F ![X,Y] := by
  have h := F.toAlternatingMap.map_swap (v := ![X,Y]) (i := 0) (j := 1) (by decide)
  have he : (![X,Y] ∘ Equiv.swap (0 : Fin 2) 1) = ![Y,X] := by
    funext i; fin_cases i <;> rfl
  rw [he] at h
  exact h

/-- Two alternating insertions count each of the six shuffles twice. -/
def traceTwoTwoFourForm (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    T [⋀^Fin 4]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin (traceTwoTwoPre V F G)

theorem traceTwoTwoFourForm_apply (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (w : Fin 4 → T) :
    traceTwoTwoFourForm V F G w =
      twoTwoCoefficient (actualTracePairing V)
        (fun i j => F ![w i,w j]) (fun i j => G ![w i,w j]) := by
  have h0 : Fin.removeNth (0 : Fin 4) w = ![w 1,w 2,w 3] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 4) w = ![w 0,w 2,w 3] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 4) w = ![w 0,w 1,w 3] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.removeNth (3 : Fin 4) w = ![w 0,w 1,w 2] := by
    ext i; fin_cases i <;> rfl
  rw [traceTwoTwoFourForm, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, neg_smul, smul_eq_mul]
  norm_num
  change Fin.tail w = ![w 1,w 2,w 3] at h0
  rw [h0,h1,h2,h3]
  simp only [traceTwoTwoPre_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  rw [adjointTwoForm_swap V F (w 0) (w 1),
    adjointTwoForm_swap V F (w 0) (w 2), adjointTwoForm_swap V F (w 1) (w 2),
    adjointTwoForm_swap V F (w 0) (w 3), adjointTwoForm_swap V F (w 1) (w 3),
    adjointTwoForm_swap V F (w 2) (w 3)]
  simp only [twoTwoCoefficient, actualTracePairing_apply, realTraceProduct_eq,
    inner_neg_left]
  ring

theorem traceTwoTwoFourForm_eq_original_six
    (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (w : Fin 4 → T) :
    traceTwoTwoFourForm V F G w =
      ∑ i : Fin 6, realTraceProduct V
        (F ![w (ASDGeometry.pairFirst i),w (ASDGeometry.pairSecond i)])
        (G ![w (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)),
          w (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))]) := by
  rw [traceTwoTwoFourForm_apply, twoTwoCoefficient_eq_original_six
    (actualTracePairing V) _ _ (fun i j => adjointTwoForm_swap V F (w i) (w j))
      (fun i j => adjointTwoForm_swap V G (w i) (w j))]
  simp only [actualTracePairing_apply]

section Naturality
universe w x
variable (W : Type w) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]
    {U : Type x} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- The same six-shuffle form is natural under the original tangent map
and original adjoint isometry, without a selected physical frame. -/
theorem traceTwoTwoFourForm_pullback
    (I : AdjointFiber V ≃ₗᵢ[ℝ] AdjointFiber W) (L : U →L[ℝ] T)
    (F G : T [⋀^Fin 2]→L[ℝ] AdjointFiber V)
    (F' G' : U [⋀^Fin 2]→L[ℝ] AdjointFiber W)
    (hF : ∀ X Y, F' ![X,Y] = I (F ![L X,L Y]))
    (hG : ∀ X Y, G' ![X,Y] = I (G ![L X,L Y])) (w : Fin 4 → U) :
    traceTwoTwoFourForm W F' G' w = traceTwoTwoFourForm V F G (fun i => L (w i)) := by
  simp only [traceTwoTwoFourForm_eq_original_six, hF, hG, realTraceProduct_isometry]
end Naturality

section Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors ASDGeometry
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)

/-- The actual weak curvature itself supplies this four-form. -/
def physicalCurvatureTraceFourForm (F : ASDClosedGraph.TwoForm E) (q : Complement G) :
    TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact traceTwoTwoFourForm (E.Fiber q) (F q) (F q)

theorem physicalCurvatureTraceFourForm_nativeFrame
    (F : ASDClosedGraph.TwoForm E) (q : Complement G) :
    physicalCurvatureTraceFourForm E F q (tangentFrame G q) =
      ASDClosedGraph.traceWedgeCoefficient E F q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  rw [traceWedgeCoefficient_eq_six]
  unfold physicalCurvatureTraceFourForm
  rw [traceTwoTwoFourForm_eq_original_six]
  rfl

def physicalCurvatureC2FourForm (F : ASDClosedGraph.TwoForm E) (q : Complement G) :
    TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ :=
  (1 / (8 * Real.pi^2) : ℝ) • physicalCurvatureTraceFourForm E F q

theorem curvatureKappaDensity_eq_fourForm
    (g : Metric G) (F : ASDClosedGraph.TwoForm E) (q : Complement G) :
    ASDClosedGraph.curvatureKappaDensity E g F q =
      physicalCurvatureC2FourForm E F q (tangentFrame G q) / volumeCoefficient G g q := by
  rw [physicalCurvatureC2FourForm, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, physicalCurvatureTraceFourForm_nativeFrame]
  simp only [ASDClosedGraph.curvatureKappaDensity, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact signed original metric density in every genuine tangent basis. -/
theorem curvatureKappaDensity_any_basis
    (g : Metric G) (F : ASDClosedGraph.TwoForm E) (q : Complement G)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    ASDClosedGraph.curvatureKappaDensity E g F q =
      physicalCurvatureC2FourForm E F q b /
        (KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeScalarOrientationSign
          (orientationForm G q b) *
        Real.sqrt ((KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates.actualMetricBilinear
          g q).toMatrix b).det) := by
  rw [curvatureKappaDensity_eq_fourForm]
  exact nativeFourFormRatio_any_basis G g q (physicalCurvatureC2FourForm E F q) b
end Physical

#print axioms traceTwoTwoFourForm_apply
#print axioms traceTwoTwoFourForm_pullback
#print axioms physicalCurvatureTraceFourForm_nativeFrame
#print axioms curvatureKappaDensity_any_basis
end KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
end

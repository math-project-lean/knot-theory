import KnotHolonomy.ContractRevision20261031.ActualBoundaryUntwistedRectangle
import KnotHolonomy.ContractRevision20261031.FixedContinuousBoxDerivative

/-!
A local potential for the SAME actual continuously represented untwisted
boundary kernel field. The smaller box, original phase and all geometry are
chosen before eta. Rectangle identities supply the coordinate increments;
the coefficients are only C0. No original smoothness, period or cohomology
input is added. SOURCE_ONLY pending native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotential
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance ActualClosedScalarModelWeak
open ActualBoundaryContinuousUntwistedCurl NativeLocalConeCoordinateReadout
open ActualBoundaryUntwistedRectangle FixedContinuousThreeRectangle
open FixedContinuousBoxPotential FixedContinuousBoxDerivative

private theorem rectanglePoint_zero (r x y : ℝ) :
    threeRectanglePoint 0 (WithLp.toLp 2 (fun _ : Fin 1 => r)) (x,y) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![r,x,y] := by
  apply (threeFirstSplit 0).injective
  rw [threeRectanglePoint,ContinuousLinearEquiv.apply_symm_apply,threeFirstSplit_apply]
  ext j <;> fin_cases j <;> rfl

private theorem rectanglePoint_one (r x y : ℝ) :
    threeRectanglePoint 1 (WithLp.toLp 2 (fun _ : Fin 1 => r)) (x,y) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y,r,x] := by
  apply (threeFirstSplit 1).injective
  rw [threeRectanglePoint,ContinuousLinearEquiv.apply_symm_apply,threeFirstSplit_apply]
  ext j <;> fin_cases j <;> rfl

private theorem rectanglePoint_two (r x y : ℝ) :
    threeRectanglePoint 2 (WithLp.toLp 2 (fun _ : Fin 1 => r)) (x,y) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x,y,r] := by
  apply (threeFirstSplit 2).injective
  rw [threeRectanglePoint,ContinuousLinearEquiv.apply_symm_apply,threeFirstSplit_apply]
  ext j <;> fin_cases j <;> rfl

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

theorem exists_actualBoundaryLocalPotential
    (hAb : AbelianBoundary S) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ W : Set (Model 3), IsOpen W ∧
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ W ∧
      W ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ∃ psi : Model 3 → ℝ, ContDiffOn ℝ ∞ psi W ∧
        psi (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0 ∧
        (∀ x ∈ W, ∀ d : Fin 3,
          fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
            ActualAbelianRootReadouts.scalarModelConnectionCoefficient
              (ASDGeometry.endKnot (K := K) side) z0
              (S.boundary side).val (S.boundary side).property.1 d x) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          ∃ (b : Fin 3 → Fin 3 → Model 3 → ℝ) (F : Fin 3 → Model 3 → ℝ),
            (∀ c i, ContinuousOn (b c i) W) ∧
            (∀ c i, actualBoundaryUntwistedReadout S hS z0 side psi eta c i
              =ᵐ[volume.restrict W] b c i) ∧
            (∀ c, F c (nativeConeModelCoordinates
              (ASDGeometry.endKnot (K := K) side) z0 p) = 0) ∧
            ∀ c x, x ∈ W → HasFDerivAt (F c)
              ((coordinateCovector (fun i y => b c i ((EuclideanSpace.equiv (Fin 3) ℝ).symm y))
                ((EuclideanSpace.equiv (Fin 3) ℝ) x)).comp
                  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap) x := by
  obtain ⟨V,hV,hp,hVU,psi,hpsi,hpsi0,hgrad,hactual⟩ :=
    exists_actualBoundaryUntwistedRectangle S hS z0 side hAb p
  let e : Model 3 ≃L[ℝ] ThreeCoordinates := EuclideanSpace.equiv (Fin 3) ℝ
  let center : ThreeCoordinates :=
    e (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p)
  have hopen : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
  have hcV : center ∈ e.symm ⁻¹' V := by
    simpa only [center,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hp
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hcV)
  let lo : ThreeCoordinates := fun i => center i-r
  let hi : ThreeCoordinates := fun i => center i+r
  let Q := coordinateBox lo hi
  have hcQ : center ∈ Q := by
    intro i
    dsimp only [lo,hi]
    constructor <;> linarith
  have hQV : Q ⊆ e.symm ⁻¹' V := by
    intro x hx
    apply hball
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    apply abs_lt.mpr
    have hh := hx i
    dsimp only [lo,hi] at hh
    constructor <;> linarith [hh.1,hh.2]
  let W := e ⁻¹' Q
  have hW : IsOpen W := (coordinateBox_isOpen lo hi).preimage e.continuous
  have hWV : W ⊆ V := by
    intro x hx
    have h := hQV hx
    simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨W,hW,hcQ,hWV.trans hVU,psi,hpsi.mono hWV,hpsi0,
    (fun x hx d => hgrad x (hWV hx) d),?_⟩
  intro eta
  obtain ⟨b,hb,hba,hrectangle⟩ := hactual eta
  let a : Fin 3 → Fin 3 → ThreeCoordinates → ℝ := fun c i x => b c i (e.symm x)
  have ha (c i : Fin 3) : ContinuousOn (a c i) Q :=
    (hb c i).comp e.symm.continuous.continuousOn (fun x hx => hQV hx)
  have hrect (c : Fin 3) : BoxRectangles lo hi (a c) := by
    refine ⟨?_,?_,?_⟩
    · intro x0 x1 y0 y1 z hx0 hx1 hy0 hy1 hz
      have hsub : ∀ xy ∈ uIcc x0 x1 ×ˢ uIcc y0 y1,
          threeRectanglePoint 2 (WithLp.toLp 2 (fun _ : Fin 1 => z)) xy ∈ V := by
        intro xy hxy
        rw [rectanglePoint_two]
        exact hQV ((vector_mem_coordinateBox lo hi xy.1 xy.2 z).mpr
          ⟨ordConnected_Ioo.uIcc_subset hx0 hx1 hxy.1,
            ordConnected_Ioo.uIcc_subset hy0 hy1 hxy.2,hz⟩)
      have h := hrectangle c 2 (WithLp.toLp 2 (fun _ : Fin 1 => z)) x0 x1 y0 y1 hsub
      simpa only [rectanglePoint_two,coneHodgeFirst,coneHodgeSecond,a,e,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons] using h
    · intro x0 x1 y z0 z1 hx0 hx1 hy hz0 hz1
      have hsub : ∀ xy ∈ uIcc z0 z1 ×ˢ uIcc x0 x1,
          threeRectanglePoint 1 (WithLp.toLp 2 (fun _ : Fin 1 => y)) xy ∈ V := by
        intro xy hxy
        rw [rectanglePoint_one]
        exact hQV ((vector_mem_coordinateBox lo hi xy.2 y xy.1).mpr
          ⟨ordConnected_Ioo.uIcc_subset hx0 hx1 hxy.2,hy,
            ordConnected_Ioo.uIcc_subset hz0 hz1 hxy.1⟩)
      have h := hrectangle c 1 (WithLp.toLp 2 (fun _ : Fin 1 => y)) z0 z1 x0 x1 hsub
      simpa only [rectanglePoint_one,coneHodgeFirst,coneHodgeSecond,a,e,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons] using h.symm
    · intro x y0 y1 z0 z1 hx hy0 hy1 hz0 hz1
      have hsub : ∀ xy ∈ uIcc y0 y1 ×ˢ uIcc z0 z1,
          threeRectanglePoint 0 (WithLp.toLp 2 (fun _ : Fin 1 => x)) xy ∈ V := by
        intro xy hxy
        rw [rectanglePoint_zero]
        exact hQV ((vector_mem_coordinateBox lo hi x xy.1 xy.2).mpr
          ⟨hx,ordConnected_Ioo.uIcc_subset hy0 hy1 hxy.1,
            ordConnected_Ioo.uIcc_subset hz0 hz1 hxy.2⟩)
      have h := hrectangle c 0 (WithLp.toLp 2 (fun _ : Fin 1 => x)) y0 y1 z0 z1 hsub
      simpa only [rectanglePoint_zero,coneHodgeFirst,coneHodgeSecond,a,e,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons] using h
  let F : Fin 3 → Model 3 → ℝ := fun c x => orderedPotential (a c) center (e x)
  refine ⟨b,F,(fun c i => (hb c i).mono hWV),
    (fun c i => ae_restrict_of_ae_restrict_of_subset hWV (hba c i)),?_,?_⟩
  · intro c
    exact orderedPotential_base (a c) center
  · intro c x hx
    exact (orderedPotential_hasFDerivAt lo hi (a c) (ha c) (hrect c)
      center hcQ (e x) hx).comp x e.toContinuousLinearMap.hasFDerivAt

#print axioms rectanglePoint_zero
#print axioms rectanglePoint_one
#print axioms rectanglePoint_two
#print axioms exists_actualBoundaryLocalPotential
end KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotential
end

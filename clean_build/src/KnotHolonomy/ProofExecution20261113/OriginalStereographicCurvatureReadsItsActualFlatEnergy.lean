import KnotHolonomy.ProofExecution20261113.S4SameFundamentalCurvatureInNormalCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalStereographicCurvatureReadsItsActualFlatEnergy

universe u

def ExpectedWholeB2567 : Prop :=
  ∀ (N : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model N.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → N.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q),
    ∀ (a : S4) (c : Bool) (U : Set E4)
      (C : Fin 4 → E4 → ASDAdjoint.AdjointModel)
      (W : Fin 4 → S4NativeGlobalCurvature.SmoothField),
      IsOpen U →
      (∀ i, ContDiffOn ℝ ∞ (C i) U) →
      (∀ x ∈ U, sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet) →
      (∀ x ∈ U, ∀ i, W i (sphereMap c x) = nativeTangent c x (basis i)) →
      (∀ x ∈ U, ∀ i j,
        VectorField.mlieBracket (𝓡 4) (fun p => W i p) (fun p => W j p) (sphereMap c x) = 0) →
      (∀ x ∈ U, ∀ i,
        S4FundamentalConnectionCoordinates.fundamentalGamma N A a (sphereMap c x)
          (nativeTangent c x (basis i)) = matrixRead (C i x)) →
      ∀ x : E4, x ∈ U →
      ∀ hx : sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart N a).baseSet,
        let K := fun i j =>
          S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC a (sphereMap c x) hx
            (exteriorPower.ιMulti ℝ 2 ![nativeTangent c x (basis i), nativeTangent c x (basis j)])
        let F := fun i j => curvatureRow (fun k => C k x)
          (fun k l => fderiv ℝ (C l) x (basis k)) i j
        (∀ i j, K i j = matrixRead (F i j)) ∧
        (∀ i j, F j i = -F i j) ∧
        physicalSixPair K = coordinateTwoSquare F

open scoped _root_.Topology Matrix Matrix.Norms.Elementwise

private abbrev Adjoint := ASDAdjoint.AdjointModel
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private def matrixReading : Adjoint →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixRead
    map_add' := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
    map_smul' := by
      intro r T
      ext i j
      rfl }

private theorem fderiv_matrixRead (C : E4 → Adjoint) (x v : E4)
    (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ (fun y => matrixRead (C y)) x v = matrixRead (fderiv ℝ C x v) :=
  DFunLike.congr_fun (matrixReading.hasFDerivAt.comp x hC.hasFDerivAt).fderiv v

private theorem matrixRead_curvature (C : Fin 4 → Adjoint) (J : Fin 4 → Fin 4 → Adjoint)
    (i j : Fin 4) :
    matrixRead (curvatureRow C J i j) =
      matrixRead (J i j) - matrixRead (J j i) +
        matrixRead (C i) * matrixRead (C j) - matrixRead (C j) * matrixRead (C i) := by
  obtain ⟨_, hSub, hAdd, hBracket, _⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  rw [curvatureRow, hAdd, hSub, hBracket, add_sub_assoc]

private theorem curvatureRow_swap (C : Fin 4 → Adjoint) (J : Fin 4 → Fin 4 → Adjoint)
    (i j : Fin 4) : curvatureRow C J j i = -curvatureRow C J i j := by
  apply OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix.1
  change matrixReading (curvatureRow C J j i) = matrixReading (-curvatureRow C J i j)
  rw [map_neg]
  change matrixRead (curvatureRow C J j i) = -matrixRead (curvatureRow C J i j)
  rw [matrixRead_curvature, matrixRead_curvature]
  abel

theorem the_same_stereographic_curvature_reads_its_actual_flat_energy :
    ExpectedWholeB2567.{u} := by
  intro N A hA hC a c U C W hOpen hSmooth hChart hFields hBracket hGamma x hx hxChart K F
  let Γ (i : Fin 4) (y : E4) := S4FundamentalConnectionCoordinates.fundamentalGamma N A a
    (sphereMap c y) (nativeTangent c y (basis i))
  have hNormal :=
    @S4SameFundamentalCurvatureInNormalCoordinates.the_original_fundamental_cartan_curvature_pulls_back_in_the_actual_normal_fields.{u}
      N A hA a U hOpen (sphereMap c) (sphereMap_smooth c ∞).contMDiffOn hChart W hFields hBracket
  have hBivector :=
    (@S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact.{u}
      N A hA hC a (sphereMap c x) hxChart).2.2.1
  have hFlat (i j : Fin 4) : K i j =
      fderiv ℝ (Γ j) x (basis i) - fderiv ℝ (Γ i) x (basis j) +
        Γ i x * Γ j x - Γ j x * Γ i x := by
    have hRead := hBivector (fun p => W i p) (fun p => W j p)
      ((W i).contMDiff.mdifferentiableAt (by simp))
      ((W j).contMDiff.mdifferentiableAt (by simp))
    have hCompare := hRead.trans (hNormal.2 x hx i j).2
    rw [hFields x hx i, hFields x hx j] at hCompare
    exact hCompare
  have hGammaAt (i : Fin 4) : Γ i x = matrixRead (C i x) := hGamma x hx i
  have hDeriv (i j : Fin 4) :
      fderiv ℝ (Γ j) x (basis i) = matrixRead (fderiv ℝ (C j) x (basis i)) := by
    have hLocal : Γ j =ᶠ[𝓝 x] fun y => matrixRead (C j y) :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hx) (fun y hy => hGamma y hy j)
    have hd : DifferentiableAt ℝ (C j) x :=
      ((hSmooth j).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    rw [hLocal.fderiv_eq]
    exact fderiv_matrixRead (C j) x (basis i) hd
  have hK (i j : Fin 4) : K i j = matrixRead (F i j) := by
    rw [hFlat, hDeriv, hDeriv, hGammaAt, hGammaAt]
    exact (matrixRead_curvature (fun l => C l x) (fun k l => fderiv ℝ (C l) x (basis k)) i j).symm
  have hSkew (i j : Fin 4) : F j i = -F i j :=
    curvatureRow_swap (fun l => C l x) (fun k l => fderiv ℝ (C l) x (basis k)) i j
  refine ⟨hK, hSkew, ?_⟩
  have hRead : K = fun i j => matrixRead (F i j) := funext fun i => funext (hK i)
  rw [hRead]
  exact @OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_physical_two_form_square_is_its_unordered_six_native_pairs
    F hSkew

end KnotHolonomy.ProofExecution20261113.OriginalStereographicCurvatureReadsItsActualFlatEnergy

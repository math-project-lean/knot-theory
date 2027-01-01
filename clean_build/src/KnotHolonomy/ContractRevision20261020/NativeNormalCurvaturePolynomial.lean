import KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator
import KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial

/-! Pointwise naturality of the same curvature polynomial under the
actual normal fiber and tangent maps. Its zero, first and reference
tensors retain exactly the given common pullback relation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeModelCurvaturePolynomial NativeWeakCurvatureConstruction
open NativeOrbifoldCommutator NativeCurvatureCoefficientPolynomial

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

theorem nativeModelWeakCurvature_actualPullback
    (a : CovariantTensor E 1) (da : CovariantTensor E 2) (Fref : ASDClosedGraph.TwoForm E)
    (aC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (dC rC : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (ha : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin 1 → Model 4),
      aC z.val v = C.fiberIsometry z
        (a (coverPoint nu C.chart z) (fun l => coverTangent nu C.chart z (v l))))
    (hd : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin 2 → Model 4),
      dC z.val v = C.fiberIsometry z
        (da (coverPoint nu C.chart z) (fun l => coverTangent nu C.chart z (v l))))
    (hr : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin 2 → Model 4),
      rC z.val v = C.fiberIsometry z
        (Fref (coverPoint nu C.chart z) (fun l => coverTangent nu C.chart z (v l))))
    (z : OffAxisSource (G := G) nu C.chart) (v : Fin 2 → Model 4) :
    nativeModelWeakCurvature aC dC rC z.val v = C.fiberIsometry z
      (actualWeakCurvature E a da Fref (coverPoint nu C.chart z)
        (fun l => coverTangent nu C.chart z (v l))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := coverPoint nu C.chart z
  let I : AdjointFiber (E.Fiber q) →L[ℝ] AdjointModel :=
    (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap
  let vP : Fin 2 → TangentSpace (𝓡 4) q := fun l => coverTangent nu C.chart z (v l)
  let A0 : AdjointFiber (E.Fiber q) := a q (fun _ => vP 0)
  let A1 : AdjointFiber (E.Fiber q) := a q (fun _ => vP 1)
  have hbr : actualCommutator SU2Model (I A0) (I A1) =
      I (actualCommutator (E.Fiber q) A0 A1) := (orbifold_actualCommutator E C z A0 A1).symm
  rw [nativeModelWeakCurvature_apply,hr,hd,hd,ha,ha]
  change I (Fref q vP)+(I (da q vP)-I (da q (vP ∘ Equiv.swap (0 : Fin 2) 1)))+
    actualCommutator SU2Model (I A0) (I A1) = I (actualWeakCurvature E a da Fref q vP)
  rw [hbr,actualWeakCurvature_tuple E a da Fref q,map_add,map_add,map_sub]

end KnotHolonomy.ContractRevision20261020.NativeNormalCurvaturePolynomial

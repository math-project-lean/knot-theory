import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative
import Mathlib.LinearAlgebra.Determinant

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment

open OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative
open private orientedTriple oriented_triple_read from
  KnotHolonomy.ProofExecution20261113.OriginalEveryCompactScalarProbeAnnihilatesTheSameChartCyclicDerivative

/- Alternatization has coefficient one in front of the first term.
   No factorial or additional orientation factor occurs. -/
private theorem probe_top_form_apply
    (L : Model 4 →L[ℝ] ℝ) (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) :
    ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := Model 4) (F := ℝ)
      (n := 3) (L.smulRight B) f =
      ∑ i : Fin 4, L (f i) * B (orientedTriple f i) := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply, oriented_triple_read B f i]
  change ((-1 : ℤ) ^ i.val) • (L (f i) * B (i.removeNth f)) =
    L (f i) * (((-1 : ℤ) ^ i.val) • B (i.removeNth f))
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

private theorem coordinate_det (f : Fin 4 → Model 4) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det f =
      Matrix.det (fun i j : Fin 4 => (f j).ofLp i) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hmat : b.toBasis.toMatrix f = (fun i j : Fin 4 => (f j).ofLp i) := by
    ext i j
    change b.toBasis.repr (f j) i = (f j).ofLp i
    exact (b.coe_toBasis_repr_apply (f j) i).trans
      (EuclideanSpace.basisFun_repr (Fin 4) ℝ (f j) i)
  change b.toBasis.det f = _
  rw [Module.Basis.det_apply, hmat]

private theorem change_of_frame
    (L : Model 4 →L[ℝ] ℝ) (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    (∑ i : Fin 4, L (f i) * B (orientedTriple f i)) =
      Matrix.det (fun i j : Fin 4 => (f j).ofLp i) *
        (∑ i : Fin 4, L (b i) * B (orientedTriple b i)) := by
  intro b
  let D := ContinuousAlternatingMap.alternatizeUncurryFin (𝕜 := ℝ) (E := Model 4) (F := ℝ)
      (n := 3) (L.smulRight B)
  have hdet : D f = D b * b.toBasis.det f :=
    DFunLike.congr_fun (D.toAlternatingMap.eq_smul_basis_det b.toBasis) f
  calc
    _ = D f := (probe_top_form_apply L B f).symm
    _ = D b * b.toBasis.det f := hdet
    _ = Matrix.det (fun i j : Fin 4 => (f j).ofLp i) * D b :=
      (mul_comm _ _).trans (congrArg (· * D b) (coordinate_det f))
    _ = _ := congrArg (Matrix.det (fun i j : Fin 4 => (f j).ofLp i) * ·)
      (probe_top_form_apply L B b)

/-- A weighted frame moment agrees everywhere with the same constant
    times the coordinate moment. Neither the weight nor the frame needs
    separate measurability or regularity away from the probe. -/
theorem only_one_frame_determinant_enters_the_regular_scalar_moment :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let _Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let c : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (c i)];
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.target →
        let L := fun z => fderiv ℝ ψ z;
        let h := fun z => ∑ i : Fin 4, L z (b i) * W (extDeriv A z) b i;
        (∀ (z : Model 4) (f : Fin 4 → Model 4),
          (∑ i : Fin 4, L z (f i) * W (extDeriv A z) f i) =
            Matrix.det (fun i j : Fin 4 => (f j).ofLp i) * h z) ∧
        ∀ (F : Model 4 → Fin 4 → Model 4) (ρ : Model 4 → ℝ) (s : ℝ),
          (∀ z ∈ tsupport ψ, ρ z * Matrix.det (fun i j : Fin 4 => (F z j).ofLp i) = s) →
          let H := fun z => ρ z * ∑ i : Fin 4, L z (F z i) * W (extDeriv A z) (F z) i;
          H = (fun z => s * h z) ∧ Integrable H volume ∧ (∫ z, H z) = 0 := by
  classical
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro _Dref β T hT p e E A b a d c W ψ hψ hK hsub L h
  have hframe (z : Model 4) (f : Fin 4 → Model 4) :
      (∑ i : Fin 4, L z (f i) * W (extDeriv A z) f i) =
        Matrix.det (fun i j : Fin 4 => (f j).ofLp i) * h z :=
    change_of_frame (L z) (extDeriv A z) f
  refine ⟨hframe, ?_⟩
  intro F ρ s hρ H
  obtain ⟨hint, hsupp, hzero, _⟩ :=
    every_compact_scalar_probe_annihilates_the_same_chart_cyclic_derivative
      G g β hT p ψ hψ hK hsub
  have hInt : Integrable h volume := hint
  have hSupp : Function.support h ⊆ tsupport ψ := hsupp
  have hZero : (∫ z, h z) = 0 := hzero
  have heq : H = (fun z => s * h z) := by
    funext z
    change ρ z * (∑ i : Fin 4, L z (F z i) * W (extDeriv A z) (F z) i) = s * h z
    rw [hframe z (F z), ← mul_assoc]
    by_cases hz : z ∈ tsupport ψ
    · rw [hρ z hz]
    · have hout : h z = 0 := Function.notMem_support.mp fun hn => hz (hSupp hn)
      rw [hout, mul_zero, mul_zero]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact hInt.const_mul s
  · rw [heq, integral_const_mul, hZero, mul_zero]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let _Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let b := EuclideanSpace.basisFun (Fin 4) ℝ;
      let a : Fin 4 → Fin 4 := ![1,0,0,0];
      let d : Fin 4 → Fin 4 := ![2,3,1,2];
      let c : Fin 4 → Fin 4 := ![3,2,3,1];
      let W := fun (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → Model 4) (i : Fin 4) =>
        B ![f (a i),f (d i),f (c i)];
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ e.target →
        let L := fun z => fderiv ℝ ψ z;
        let h := fun z => ∑ i : Fin 4, L z (b i) * W (extDeriv A z) b i;
        (∀ (z : Model 4) (f : Fin 4 → Model 4),
          (∑ i : Fin 4, L z (f i) * W (extDeriv A z) f i) =
            Matrix.det (fun i j : Fin 4 => (f j).ofLp i) * h z) ∧
        ∀ (F : Model 4 → Fin 4 → Model 4) (ρ : Model 4 → ℝ) (s : ℝ),
          (∀ z ∈ tsupport ψ, ρ z * Matrix.det (fun i j : Fin 4 => (F z j).ofLp i) = s) →
          let H := fun z => ρ z * ∑ i : Fin 4, L z (F z i) * W (extDeriv A z) (F z) i;
          H = (fun z => s * h z) ∧ Integrable H volume ∧ (∫ z, H z) = 0 := only_one_frame_determinant_enters_the_regular_scalar_moment

end KnotHolonomy.ProofExecution20261113.OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment

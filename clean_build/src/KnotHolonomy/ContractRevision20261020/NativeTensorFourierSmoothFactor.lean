import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierCongruence

/-! Multiplication of an actual adjoint tensor by a fixed-chart smooth
actual adjoint tensor preserves the given local Fourier order. The proof
uses the original finite commutator coefficient polynomial only on the
same actual chart domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeSmoothBianchi

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ AdjointModel)

/-- Exact local regularity of the bracket with the actual smooth right
factor, for every rank and real Fourier order. -/
theorem nativeTensorCommutator_localFourier_smooth_right {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) (s : ℝ) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : ∀ index out, nativeLocalFourierSobolev
      (chartDomain AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel basis a q index out) s)
      (hb : ∀ index out, ContDiffOn ℝ ∞
        (tensorCoefficient AdjointModel basis b q index out)
        (chartDomain AdjointModel (V := Fiber E) q))
      (index : Fin (p+r) → Fin 4) (out : Fin dim),
      nativeLocalFourierSobolev (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out) s := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb index out
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber E) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen AdjointModel (V := Fiber E) q
  have hsum : nativeLocalFourierSobolev U
      (fun z => ∑ left : Fin dim, ∑ right : Fin dim,
        nativeCommutatorConstant basis out left right *
          tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
          tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z) s := by
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro left
    apply nativeLocalFourierSobolev_finsetSum Finset.univ U s
    intro right
    have hc : ContDiffOn ℝ ∞
        (fun z => nativeCommutatorConstant basis out left right *
          tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z) U :=
      contDiffOn_const.mul (hb (fun i => index (Fin.natAdd p i)) right)
    have hterm := nativeLocalFourierSobolev_mul_contDiffOn hU
      (ha (fun i => index (Fin.castAdd r i)) left) hc
    convert hterm using 1
    funext z
    ring
  apply nativeLocalFourierSobolev_of_ae_eq hsum
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  exact (nativeTensorCommutator_fixedChartCoefficient E J basis a b q z hz index out).symm

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

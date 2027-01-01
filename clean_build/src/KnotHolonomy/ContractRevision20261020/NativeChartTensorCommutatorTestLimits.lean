import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeTensorTestConvergence

/-! The compact test integrals of the actual adjoint bracket converge to
those of the bracket of the SAME two limits. This is a local L¹ product
limit of the actual original fixed-chart coefficients, with no L∞ bound
on the smooth approximants. -/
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

theorem nativeTensorCommutator_testTendsto_of_localL2_limits {p r : ℕ}
    (aN : ℕ → ASDAdjoint.CovariantTensor E p)
    (bN : ℕ → ASDAdjoint.CovariantTensor E r)
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (haN : ∀ N q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (aN N) q index out))
      (hbN : ∀ N q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis (bN N) q index out))
      (ha : ∀ q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis a q index out))
      (hb : ∀ q index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
        (tensorCoefficient AdjointModel basis b q index out))
      (hconvA : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis (aN N) q index out -
          tensorCoefficient AdjointModel basis a q index out) 2 (volume.restrict C)) atTop (𝓝 0))
      (hconvB : ∀ q index out (C : Set (Model 4)), IsCompact C →
        C ⊆ chartDomain AdjointModel (V := Fiber E) q →
        Tendsto (fun N => eLpNorm (tensorCoefficient AdjointModel basis (bN N) q index out -
          tensorCoefficient AdjointModel basis b q index out) 2 (volume.restrict C)) atTop (𝓝 0)),
      nativeTensorTestTendsto AdjointModel basis
        (fun N => nativeTensorCommutator E (aN N) (bN N)) (nativeTensorCommutator E a b) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro haN hbN ha hb hconvA hconvB
  intro q index out C hC hCU test htest hzero
  have hprod (left right : Fin dim) :=
    nativeLocalL2_product_test_tendsto (chartDomain AdjointModel (V := Fiber E) q)
      (fun N => tensorCoefficient AdjointModel basis (aN N) q
        (fun i => index (Fin.castAdd r i)) left)
      (fun N => tensorCoefficient AdjointModel basis (bN N) q
        (fun i => index (Fin.natAdd p i)) right)
      (tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left)
      (tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right)
      (fun N => haN N q _ left) (fun N => hbN N q _ right)
      (ha q _ left) (hb q _ right) (hconvA q _ left) (hconvB q _ right)
      C hC hCU test htest hzero
  have hsum := tendsto_finsetSum Finset.univ (fun left _ =>
    tendsto_finsetSum Finset.univ (fun right _ =>
      (tendsto_const_nhds (x := nativeCommutatorConstant basis out left right)).mul (hprod left right)))
  change Tendsto _ atTop (𝓝 (∫ z,
    tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out z*test z))
  rw [nativeTensorCommutator_fixedChart_testPairing E J basis a b q (ha q) (hb q)
    index out C hC hCU test htest hzero]
  exact hsum.congr' (Eventually.of_forall (fun N =>
    (nativeTensorCommutator_fixedChart_testPairing E J basis (aN N) (bN N) q
      (haN N q) (hbN N q) index out C hC hCU test htest hzero).symm))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

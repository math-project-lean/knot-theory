import KnotHolonomy.ContractRevision20261020.NativeCompactTestConvergence
import KnotHolonomy.ContractRevision20261020.NativeChartTensorCommutator

/-! SOURCE CANDIDATE. Genuine compact tests may use equality on their
original chart domain. The SAME actual bracket tensor then has compact
test convergence from products of its SAME fixed-chart factors. This
contains no old global coefficient MemLp or completion transport. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi

/-- No identity outside the actual chart is needed: every allowed test
vanishes outside one compact subset of that same chart. -/
theorem nativeCompactTestConvergence_congr_on {n : ℕ}
    {U : Set (Model n)} {fN gN : ℕ → Model n → ℝ} {f g : Model n → ℝ}
    (hf : nativeCompactTestConvergence U fN f)
    (hN : ∀ N z, z ∈ U → fN N z = gN N z)
    (h0 : ∀ z, z ∈ U → f z = g z) :
    nativeCompactTestConvergence U gN g := by
  intro C hC hCU test ht hs
  obtain ⟨hNI, hI, hlim⟩ := hf C hC hCU test ht hs
  have hN' (N : ℕ) : (fun z => fN N z * test z) = (fun z => gN N z * test z) := by
    funext z
    by_cases hz : z ∈ C
    · rw [hN N z (hCU hz)]
    · rw [hs z hz, mul_zero, mul_zero]
  have h0' : (fun z => f z * test z) = (fun z => g z * test z) := by
    funext z
    by_cases hz : z ∈ C
    · rw [h0 z (hCU hz)]
    · rw [hs z hz, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro N
    rw [← hN' N]
    exact hNI N
  · rw [← h0']
    exact hI
  · simpa only [hN', h0'] using hlim

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ AdjointModel)

theorem actualTensorCommutator_compactTestConvergence {p r : ℕ}
    (aN : ℕ → ASDAdjoint.CovariantTensor E p)
    (bN : ℕ → ASDAdjoint.CovariantTensor E r)
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hproducts : ∀ (index : Fin p → Fin 4) (out : Fin dim)
        (index' : Fin r → Fin 4) (out' : Fin dim),
      nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N z => tensorCoefficient AdjointModel basis (aN N) q index out z *
          tensorCoefficient AdjointModel basis (bN N) q index' out' z)
        (fun z => tensorCoefficient AdjointModel basis a q index out z *
          tensorCoefficient AdjointModel basis b q index' out' z))
      (index : Fin (p+r) → Fin 4) (out : Fin dim),
      nativeCompactTestConvergence (chartDomain AdjointModel (V := Fiber E) q)
        (fun N => tensorCoefficient AdjointModel basis
          (nativeTensorCommutator E (aN N) (bN N)) q index out)
        (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hproducts index out
  let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber E) q
  have hsum : nativeCompactTestConvergence U
      (fun N z => ∑ left : Fin dim, ∑ right : Fin dim,
        nativeCommutatorConstant basis out left right *
          (tensorCoefficient AdjointModel basis (aN N) q (fun i => index (Fin.castAdd r i)) left z *
            tensorCoefficient AdjointModel basis (bN N) q (fun i => index (Fin.natAdd p i)) right z))
      (fun z => ∑ left : Fin dim, ∑ right : Fin dim,
        nativeCommutatorConstant basis out left right *
          (tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
            tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z)) := by
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro left hl
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro right hr
    exact nativeCompactTestConvergence_mul_continuousOn
      (hproducts (fun i => index (Fin.castAdd r i)) left (fun i => index (Fin.natAdd p i)) right)
      (fun _ => nativeCommutatorConstant basis out left right) continuousOn_const
  apply nativeCompactTestConvergence_congr_on hsum
  · intro N z hz
    simpa only [mul_assoc] using
      (nativeTensorCommutator_fixedChartCoefficient E J basis (aN N) (bN N) q z hz index out).symm
  · intro z hz
    simpa only [mul_assoc] using
      (nativeTensorCommutator_fixedChartCoefficient E J basis a b q z hz index out).symm

#print axioms nativeCompactTestConvergence_congr_on
#print axioms actualTensorCommutator_compactTestConvergence
end KnotHolonomy.ContractRevision20261021.ActualChartTestConvergence

import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields

/-! Full C∞ regularity of the literal original connection coefficients.
Only the given native connection's actual smoothness is used, with the
same fixed original frame sections and original chart fields. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (A : CovariantDerivative (𝓡 n) F V)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Every literal native connection coefficient is C∞ on the actual
common chart domain, with no off-chart regularity assertion. -/
theorem nativeConnectionCoefficient_contDiffOn
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (q : M) (i : Fin n) (out input : Fin r) :
    ContDiffOn ℝ ∞ (connectionCoefficient F A b q i out input)
      (chartDomain (n := n) F (V := V) q) := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let e := trivializationAt F V q
  have hfixed : ContDiffOn ℝ ∞
      (fun z => b.repr (e ⟨(extChartAt (𝓡 n) q).symm z,
        A (frameSection F b q input) ((extChartAt (𝓡 n) q).symm z)
          (nativeFixedChartField q i ((extChartAt (𝓡 n) q).symm z))⟩).2 out)
      (chartDomain (n := n) F (V := V) q) := by
    intro z hz
    let x := (extChartAt (𝓡 n) q).symm z
    have hxt : x ∈ (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).baseSet := by
      simpa only [x, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt (𝓡 n) q).map_target hz.1
    have hs := (nativeSmoothConnection_frame_contMDiffAt F A b hA q x input hz.2).clm_bundle_apply
      (nativeFixedChartField_contMDiffAt q i x hxt)
    have hc := (e.contMDiffAt_section_iff hz.2).mp hs
    have hscalar : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => b.repr (e ⟨y, A (frameSection F b q input) y
          (nativeFixedChartField q i y)⟩).2 out) x :=
      (b.coord out).toContinuousLinearMap.contMDiffAt.comp x hc
    have hinverse :=
      (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) q hz.1).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz.1)
    exact (hscalar.comp z hinverse).contDiffAt.contDiffWithinAt
  apply hfixed.congr
  intro z hz
  simp only [connectionCoefficient, nativeFixedChartField_on_chart q z hz.1 i]
  rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

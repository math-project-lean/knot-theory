import KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCorrectionSolvesEveryActualUnweightedCoreEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

open OriginalOneSelectedCorrectionSolvesEveryActualUnweightedCoreEquation
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSolutionAndItsHigherInputReadOnePhysicalTensor

universe u

set_option linter.style.haveILetI false in
/-- The two physical readings use the same selected correction. Only the
higher input is rescaled, and its jet need only agree in the completed space. -/
theorem the_selected_solution_and_its_higher_input_read_one_physical_tensor :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  ∀ (j : ASDAdjoint.CovariantTensor E 0)
    (γ : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0);
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T →
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
      (∀ q : P,
        let Z := CovariantSobolev.jetAt ad g D.val T 1 q;
        ∃ a : Tan q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt G g q a = 0 ∧
          ∀ u v : Tan q,
            Z ![u,v] - Z ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
      ∀ (l : ℕ)
        (a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1))
        (b : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 l),
        a.val.val = T →
        (∀ q : P, S.weight q • b.val.val q = T q) →
        ∀ z : ASDDomains.Sobolev E J S.atlas g S.measure A.val.val D 1 l,
          z.val = ASDDomains.jetMap E J S.atlas g S.measure A.val.val D 1 l b →
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 (l - 1) (fun _ => 1) X.val T ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 l S.weight z T := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro j γ hF α T hT haxis hcurl l a b ha hb z hz
  obtain ⟨_, _, _, hall⟩ :=
    one_selected_correction_solves_every_actual_unweighted_core_equation S j γ hF α T hT haxis hcurl
  obtain ⟨X, hX⟩ := hall l a ha
  refine ⟨X, hX, ?_, ?_⟩
  · have hlow :=
      same_original_core_has_its_literal_unweighted_physical_realization S 1 (l - 1) a
        (ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a) rfl
    rw [ha] at hlow
    rw [hX]
    exact hlow
  · have hhigh :=
      same_original_core_has_its_literal_unweighted_physical_realization S 1 l b z hz
    let read := fun (U : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) U q
    have hscale (q : P) : read T q = S.weight q • read b.val.val q := by
      apply WithLp.ofLp_injective 2
      funext index
      simp only [read, CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Pi.smul_apply, ← hb q, smul_apply,
        one_mul, CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      congr 1
      funext i
      ring
    change read b.val.val =ᵐ[S.measure] fun q => (1 : ℝ) • z.val 0 q at hhigh
    change read T =ᵐ[S.measure] fun q => S.weight q • z.val 0 q
    filter_upwards [hhigh] with q hq
    rw [one_smul] at hq
    exact (hscale q).trans (congrArg (fun v => S.weight q • v) hq)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference;
  let D := S.nativeAdjoint;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let ad := ASDAdjoint.AdjointModel;
  ∀ (j : ASDAdjoint.CovariantTensor E 0)
    (γ : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0);
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T →
      (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • j q 0) →
      (∀ q : P,
        let Z := CovariantSobolev.jetAt ad g D.val T 1 q;
        ∃ a : Tan q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt G g q a = 0 ∧
          ∀ u v : Tan q,
            Z ![u,v] - Z ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
      ∀ (l : ℕ)
        (a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1))
        (b : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 l),
        a.val.val = T →
        (∀ q : P, S.weight q • b.val.val q = T q) →
        ∀ z : ASDDomains.Sobolev E J S.atlas g S.measure A.val.val D 1 l,
          z.val = ASDDomains.jetMap E J S.atlas g S.measure A.val.val D 1 l b →
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 (l - 1) (fun _ => 1) X.val T ∧
            ASDDomains.PhysicalRealization E J S.atlas g S.measure A.val.val D
              1 l S.weight z T := the_selected_solution_and_its_higher_input_read_one_physical_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedSolutionAndItsHigherInputReadOnePhysicalTensor

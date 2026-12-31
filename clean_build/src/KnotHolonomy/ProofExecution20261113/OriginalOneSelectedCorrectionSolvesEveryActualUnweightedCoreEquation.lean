import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing
import Pro002Resume.OriginalConditionalZeroSolution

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

open private actualHodgeAt_smulRight from
  KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open Pro002Resume.OriginalConditionalZeroSolution

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCorrectionSolvesEveryActualUnweightedCoreEquation

universe u

section Action

variable {W V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Commutativity is needed only for the two particular multiples of the axis. -/
private theorem axis_actions_commute
    (L : W →L[ℝ] (V →L[ℝ] V)) (j : W) (x y : W) (r t : ℝ)
    (hx : x = r • j) (hy : y = t • j) (w : V) :
    L x (L y w) = L y (L x w) := by
  rw [hx, hy]
  simp only [map_smul, smul_apply, smul_smul, mul_comm r t]

/-- The alternating jet is on the left in the scalar curl, whereas the reference
action comes first in the Cartan formula. -/
private theorem evaluate_curl
    (L : W →L[ℝ] (V →L[ℝ] V)) (f d c : W) (w : V)
    (h : d + f = c) :
    L f w + L d w = L c w := by
  rw [← h, map_add, add_apply, add_comm]

private theorem cartan_on_axis
    (L : W →L[ℝ] (V →L[ℝ] V)) (j x y f d c : W) (r t : ℝ) (w : V)
    (hx : x = r • j) (hy : y = t • j) (hcurl : d + f = c) :
    L f w + L d w + L x (L y w) - L y (L x w) = L c w := by
  rw [axis_actions_commute L j x y r t hx hy w, add_sub_cancel_right]
  exact evaluate_curl L f d c w hcurl

end Action

/-- A real anti-self-dual form tensored with a single fiber vector is still
anti-self-dual for the same metric and orientation. -/
private theorem scalar_asd_on_axis
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    letI := G.ambientCharts
    ∀ (a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (j : W),
      a + ASDGeometry.hodgeAt G g q a = 0 →
      (1 / 2 : ℝ) • (a.smulRight j + ASDGeometry.hodgeAt G g q (a.smulRight j)) = 0 := by
  let _ := G.ambientCharts
  intro a j ha
  have hsum : a.smulRight j + ASDGeometry.hodgeAt G g q (a.smulRight j) = 0 := by
    rw [actualHodgeAt_smulRight G g q a j]
    apply ContinuousAlternatingMap.ext
    intro v
    have hval : a v + ASDGeometry.hodgeAt G g q a v = 0 :=
      congrArg (fun c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ => c v) ha
    change (a.smulRight j + (ASDGeometry.hodgeAt G g q a).smulRight j) v = 0
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
      ← add_smul, hval, zero_smul]
  rw [hsum, smul_zero]

/- Identify the actual affine curvature on every original smooth test section.
There is no choice of tangent extensions at a prescribed point. -/
set_option linter.style.haveILetI false in
private theorem represents_selected_curl :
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
      ∀ (C : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ q : P,
          let Z := CovariantSobolev.jetAt ad g D.val T 1 q;
          ∀ u v : Tan q,
            Z ![u,v] - Z ![v,u] + γ q ![u,v] • j q 0 = C q ![u,v] • j q 0) →
        ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E A.val.val T)
          (fun q => (C q).smulRight (j q 0)) := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro j γ hF α T hT haxis C hcurl
  let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0)
  obtain ⟨F₀, _, huniq, heval⟩ :=
    the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  have hsame : F = F₀ := huniq F hF
  intro X Y s hX hY hs q
  have hact := heval T hT X Y s hX hY hs q
  rw [← hsame] at hact
  refine hact.trans ?_
  let L := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  let Z := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q
  let u := X q
  let v := Y q
  let x := T q ![u]
  let y := T q ![v]
  let d := Z ![u,v] - Z ![v,u]
  let f := γ q ![u,v] • j q 0
  let c := C q ![u,v] • j q 0
  have hx : x = α q u • j q 0 := haxis q ![u]
  have hy : y = α q v • j q 0 := haxis q ![v]
  have hc : d + f = c := hcurl q u v
  change L f (s q) + L d (s q) + L x (L y (s q)) - L y (L x (s q)) = L c (s q)
  exact cartan_on_axis L (j q 0) x y f d c (α q u) (α q v) (s q) hx hy hc

/-- Only the equation component of this graph pair is zero. The connection
component is the supplied core itself, with its original jet. -/
private theorem core_solution_of_representative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (T : ASDAdjoint.CovariantTensor S.bundle 1)
    (B : ASDClosedGraph.TwoForm S.bundle)
    (hB : ASDClosedGraph.CurvatureRepresents S.bundle
      (ASDAdjoint.addToConnection S.bundle S.reference.val.val T) B)
    (hSD : ∀ q : ASDGeometry.Complement S.completion,
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric B q = 0)
    (l : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (l - 1))
    (ha : a.val.val = T) :
    ∃ X : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint l,
      X.val = ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (l - 1) a := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hdiff : ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint l (fun _ => 1) a = T := by
    change (fun q => (1 : ℝ) • a.val.val q) = T
    rw [ha]
    funext q
    exact one_smul ℝ (T q)
  have hconn : ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint l (fun _ => 1) a =
      ASDAdjoint.addToConnection S.bundle S.reference.val.val T := by
    unfold ASDClosedGraph.coreConnection
    rw [hdiff]
  obtain ⟨b, hb, hjb⟩ := exists_literal_zero_core S 2 (l - 2)
  let aX := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 (l - 1) a
  let bY := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 (l - 2) b
  have hSol : ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint l (fun _ => 1) aX := by
    refine ⟨bY, hjb, ?_⟩
    refine @subset_closure _ _ _ (aX, bY) ?_
    refine ⟨a, b, B, rfl, rfl, ?_, ?_⟩
    · rw [hconn]
      exact hB
    · intro q
      simp only [hb, Pi.zero_apply, hSD q,
        ContinuousAlternatingMap.toContinuousMultilinearMap_zero]
      change (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
        (ASDAdjoint.Fiber S.bundle q)) = (1 : ℝ)⁻¹ • 0
      exact (smul_zero (M := ℝ)
        (A := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
          (ASDAdjoint.Fiber S.bundle q)) ((1 : ℝ)⁻¹)).symm
  exact ⟨⟨aX, hSol⟩, rfl⟩

set_option linter.style.haveILetI false in
/-- Select the same curvature before quantifying over the order and the core. -/
theorem one_selected_correction_solves_every_actual_unweighted_core_equation :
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
      ∃ B : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E A.val.val T) B ∧
        (∀ q : P, ASDClosedGraph.selfDualPart E g B q = 0) ∧
        ∀ (l : ℕ) (a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1)),
          a.val.val = T →
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a := by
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
  intro j γ hF α T hT haxis hcurl
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Z := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1
  let C : ∀ q : P, Tan q [⋀^Fin 2]→L[ℝ] ℝ := fun q => Classical.choose (hcurl q)
  have hstar (q : P) : C q + ASDGeometry.hodgeAt G g q (C q) = 0 :=
    (Classical.choose_spec (hcurl q)).1
  have hcoeff (q : P) (u v : Tan q) :
      Z q ![u,v] - Z q ![v,u] + γ q ![u,v] • j q 0 = C q ![u,v] • j q 0 :=
    (Classical.choose_spec (hcurl q)).2 u v
  let B : ASDClosedGraph.TwoForm E := fun q => (C q).smulRight (j q 0)
  have hB : ASDClosedGraph.CurvatureRepresents E
      (ASDAdjoint.addToConnection E A.val.val T) B :=
    represents_selected_curl S j γ hF α T hT haxis C hcoeff
  have hSD (q : P) : ASDClosedGraph.selfDualPart E g B q = 0 :=
    scalar_asd_on_axis G g q (C q) (j q 0) (hstar q)
  refine ⟨B, hB, hSD, ?_⟩
  intro l a ha
  exact core_solution_of_representative S T B hB hSD l a ha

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
      ∃ B : ASDClosedGraph.TwoForm E,
        ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E A.val.val T) B ∧
        (∀ q : P, ASDClosedGraph.selfDualPart E g B q = 0) ∧
        ∀ (l : ℕ) (a : ASDDomains.OrbifoldCore E J S.atlas g S.measure A.val.val D 1 (l - 1)),
          a.val.val = T →
          ∃ X : ASDClosedGraph.OriginalSolution E J S.atlas g S.measure A D l,
            X.val = ASDDomains.ofCore E J S.atlas g S.measure A.val.val D 1 (l - 1) a := one_selected_correction_solves_every_actual_unweighted_core_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCorrectionSolvesEveryActualUnweightedCoreEquation

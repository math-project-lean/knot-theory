import KnotHolonomy.ProofExecution20261113.OriginalScalarChartPullbackHasItsActualCyclicJet
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint

section ChangeOfChart

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

/- Both derivatives are recorded in the model vector space. The base of
   the inverse derivative is the inverse image of the actual argument.
   In particular we keep the target set in its definition. -/
private def chartForward (p q : P) : Model 4 →L[ℝ] Model 4 :=
  mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p) q

private def chartBackward (p : P) (z : Model 4) : Model 4 →L[ℝ] Model 4 :=
  let e := extChartAt (𝓡 4) p
  mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z

private def chartForm
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p : P) (z : Model 4) : Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  (β ((extChartAt (𝓡 4) p).symm z)).compContinuousLinearMap (chartBackward p z)

private def overlap (p r : P) : Set (Model 4) :=
  (extChartAt (𝓡 4) p).target ∩
    (extChartAt (𝓡 4) p).symm ⁻¹' (extChartAt (𝓡 4) r).source

private def changeChart (p r : P) : Model 4 → Model 4 :=
  (extChartAt (𝓡 4) r) ∘ (extChartAt (𝓡 4) p).symm

private theorem overlap_open (p r : P) : IsOpen (overlap p r) :=
  (continuousOn_extChartAt_symm (I := 𝓡 4) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) p) (isOpen_extChartAt_source (I := 𝓡 4) r)

private theorem image_in_overlap (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source) :
    extChartAt (𝓡 4) p q ∈ overlap p r := by
  let e := extChartAt (𝓡 4) p
  refine ⟨e.map_source hp, ?_⟩
  change e.symm (e q) ∈ (extChartAt (𝓡 4) r).source
  rw [e.left_inv hp]
  exact hr

private theorem transition_at_image (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source) :
    changeChart p r (extChartAt (𝓡 4) p q) = extChartAt (𝓡 4) r q := by
  let e := extChartAt (𝓡 4) p
  exact congrArg (fun y => extChartAt (𝓡 4) r y) (e.left_inv hp)

/- The target is open for the boundaryless model, so the within derivative
   used by the physical form agrees here with the full inverse derivative. -/
private theorem backward_eq (p : P) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    chartBackward p z = mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm z := by
  unfold chartBackward
  exact mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target p).mem_nhds hz)

variable [IsManifold (𝓡 4) ∞ P]

private theorem backward_forward (p q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source) (v : Model 4) :
    chartBackward p (extChartAt (𝓡 4) p q) (chartForward p q v) = v := by
  let e := extChartAt (𝓡 4) p
  let L : Model 4 →L[ℝ] Model 4 :=
    mfderivWithin (𝓡 4) (𝓡 4) e.symm (Set.range (⇑(𝓡 4))) (e q)
  have hcomp : L.comp (chartForward p q) = ContinuousLinearMap.id ℝ (Model 4) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := p) hp
  have heq : chartBackward p (e q) = L := by
    rw [backward_eq p (e q) (e.map_source hp)]
    unfold L
    rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  change chartBackward p (e q) (chartForward p q v) = v
  rw [heq]
  exact congrArg (fun D : Model 4 →L[ℝ] Model 4 => D v) hcomp

/- Both slots are evaluated at the same point before using the scalar
   form there. This avoids transporting the field itself along a curve. -/
private theorem read_chartForm
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p q : P) (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (t : Fin 2 → Model 4) :
    chartForm β p (extChartAt (𝓡 4) p q) (chartForward p q ∘ t) = β q t := by
  let e := extChartAt (𝓡 4) p
  have ht : chartBackward p (e q) ∘ (chartForward p q ∘ t) = t :=
    funext fun i => backward_forward p q hp (t i)
  change β (e.symm (e q)) (chartBackward p (e q) ∘ (chartForward p q ∘ t)) = _
  exact (congrArg (fun s : Fin 2 → Model 4 => β (e.symm (e q)) s) ht).trans
    (congrArg (fun y : P => β y t) (e.left_inv hp))

private theorem inverse_smooth (p : P) {z : Model 4}
    (hz : z ∈ (extChartAt (𝓡 4) p).target) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) p).symm z :=
  (contMDiffWithinAt_extChartAt_symm_target p hz).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hz)

private theorem transition_smooth (p r : P) (z : Model 4) (hz : z ∈ overlap p r) :
    ContDiffAt ℝ ∞ (changeChart p r) z := by
  have hr : (extChartAt (𝓡 4) p).symm z ∈ (chartAt (Model 4) r).source := by
    rw [← extChartAt_source (𝓡 4) r]
    exact hz.2
  have hc := contMDiffAt_extChartAt' (I := 𝓡 4) (x := r) (n := ∞) hr
  exact (hc.comp z (inverse_smooth p hz.1)).contDiffAt

/- On the entire overlap the ordinary derivative of the transition factors
   through the tangent space of the common physical point. -/
private theorem transition_derivative (p r : P) (z : Model 4) (hz : z ∈ overlap p r) :
    fderiv ℝ (changeChart p r) z =
      (chartForward r ((extChartAt (𝓡 4) p).symm z)).comp (chartBackward p z) := by
  have hr : (extChartAt (𝓡 4) p).symm z ∈ (chartAt (Model 4) r).source := by
    rw [← extChartAt_source (𝓡 4) r]
    exact hz.2
  have hd := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓡 4) hr)
    ((inverse_smooth p hz.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  rw [backward_eq p z hz.1]
  exact hd

private theorem transition_derivative_at_image (p r q : P)
    (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source) :
    fderiv ℝ (changeChart p r) (extChartAt (𝓡 4) p q) =
      (chartForward r q).comp (chartBackward p (extChartAt (𝓡 4) p q)) := by
  rw [transition_derivative p r _ (image_in_overlap p r q hp hr),
    (extChartAt (𝓡 4) p).left_inv hp]

/- A pointwise equality at the centre alone would not identify exterior
   derivatives. First compare both chart forms on the open overlap. -/
private theorem chartForm_overlap
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p r : P) (z : Model 4) (hz : z ∈ overlap p r) :
    chartForm β p z =
      (chartForm β r (changeChart p r z)).compContinuousLinearMap
        (fderiv ℝ (changeChart p r) z) := by
  let y := (extChartAt (𝓡 4) p).symm z
  apply ContinuousAlternatingMap.ext
  intro t
  rw [transition_derivative p r z hz]
  change β y (chartBackward p z ∘ t) =
    chartForm β r (extChartAt (𝓡 4) r y) (chartForward r y ∘ (chartBackward p z ∘ t))
  exact (read_chartForm β r y hz.2 (chartBackward p z ∘ t)).symm

private theorem chartForm_germ
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p r q : P) (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source) :
    chartForm β p =ᶠ[𝓝 (extChartAt (𝓡 4) p q)]
      fun z => (chartForm β r (changeChart p r z)).compContinuousLinearMap
        (fderiv ℝ (changeChart p r) z) := by
  have hU := (overlap_open p r).mem_nhds (image_in_overlap p r q hp hr)
  filter_upwards [hU] with z hz
  exact chartForm_overlap β p r z hz

/- Naturality cancels the symmetric second derivatives of the transition.
   Only differentiability of the second chart form at the image is used. -/
private theorem chartForm_exterior_transition
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p r q : P) (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (hr : q ∈ (extChartAt (𝓡 4) r).source)
    (hB : ContDiffAt ℝ ∞ (chartForm β r) (extChartAt (𝓡 4) r q)) :
    extDeriv (chartForm β p) (extChartAt (𝓡 4) p q) =
      (extDeriv (chartForm β r) (extChartAt (𝓡 4) r q)).compContinuousLinearMap
        ((chartForward r q).comp (chartBackward p (extChartAt (𝓡 4) p q))) := by
  let x := extChartAt (𝓡 4) p q
  have hF := transition_smooth p r x (image_in_overlap p r q hp hr)
  have hω : DifferentiableAt ℝ (chartForm β r) (changeChart p r x) := by
    unfold x
    rw [transition_at_image p r q hp]
    exact hB.differentiableAt (by simp)
  have hnat := extDeriv_pullback (f := changeChart p r) (x := x) hω hF (by simp)
  refine (chartForm_germ β p r q hp hr).extDeriv_eq.trans ?_
  refine hnat.trans ?_
  dsimp only [x]
  rw [transition_at_image p r q hp, transition_derivative_at_image p r q hp hr]

/- Evaluation on ordered triples is kept explicit to fix the order
   of the three arguments before applying the centred cyclic identity. -/
private theorem compose_three
    (C : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (D : Model 4 →L[ℝ] Model 4)
    (u v w : Model 4) :
    C.compContinuousLinearMap D ![u,v,w] = C ![D u,D v,D w] := by
  change C (D ∘ ![u,v,w]) = _
  apply congrArg C
  funext i
  fin_cases i <;> rfl

private theorem cyclic_in_fixed_chart
    (β : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (p q : P) (hp : q ∈ (extChartAt (𝓡 4) p).source)
    (J : (Fin 3 → Model 4) → ℝ)
    (hB : ContDiffAt ℝ ∞ (chartForm β q) (extChartAt (𝓡 4) q q))
    (hcyclic : ∀ u v w : Model 4,
      extDeriv (chartForm β q) (extChartAt (𝓡 4) q q)
        ![chartForward q q u,chartForward q q v,chartForward q q w] =
          J ![u,v,w] + J ![v,w,u] + J ![w,u,v]) :
    let x := extChartAt (𝓡 4) p q;
    let E := chartBackward p x;
    (∀ u v w : Model 4, extDeriv (chartForm β p) x ![u,v,w] =
      J ![E u,E v,E w] + J ![E v,E w,E u] + J ![E w,E u,E v]) ∧
    ∀ u v w : Model 4, extDeriv (chartForm β p) x
      ![chartForward p q u,chartForward p q v,chartForward p q w] =
        J ![u,v,w] + J ![v,w,u] + J ![w,u,v] := by
  intro x E
  have hext := chartForm_exterior_transition β p q q hp (mem_extChartAt_source q) hB
  have hmodel (u v w : Model 4) :
      extDeriv (chartForm β p) x ![u,v,w] =
        J ![E u,E v,E w] + J ![E v,E w,E u] + J ![E w,E u,E v] := by
    change extDeriv (chartForm β p) (extChartAt (𝓡 4) p q) ![u,v,w] = _
    rw [hext, compose_three]
    exact hcyclic (E u) (E v) (E w)
  refine ⟨hmodel, ?_⟩
  intro u v w
  have hinv (t : Model 4) : E (chartForward p q t) = t := backward_forward p q hp t
  rw [hmodel, hinv u, hinv v, hinv w]

end ChangeOfChart

/-- Choose one physical chart once. Every point in its source has its
    own first covariant jet, with the same ordered cyclic sum in both
    the inverse and the forward coordinates of the fixed chart. -/
theorem one_fixed_regular_chart_reads_the_physical_cyclic_jet_at_every_point :
∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      ContDiffOn ℝ ∞ A e.target ∧
      ∀ q : P, q ∈ e.source →
        let x := e q;
        let j := mfderiv (𝓡 4) (𝓡 4) e q;
        let J := CovariantSobolev.jetAt ℝ g Dref T 1 q;
        ContDiffAt ℝ ∞ A x ∧
        (∀ t : Fin 2 → TangentSpace (𝓡 4) q, A x (j ∘ t) = β q t) ∧
        (∀ u v w : Model 4, extDeriv A x ![u,v,w] =
          J ![E x u,E x v,E x w] + J ![E x v,E x w,E x u] + J ![E x w,E x u,E x v]) ∧
        ∀ u v w : TangentSpace (𝓡 4) q, extDeriv A x ![j u,j v,j w] =
          J ![u,v,w] + J ![v,w,u] + J ![w,u,v] := by
  classical
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Dref β T hT p e E A
  have hA : ContDiffOn ℝ ∞ A e.target :=
    (OriginalScalarChartPullbackHasItsActualCyclicJet.scalar_chart_pullback_has_its_actual_cyclic_jet
      G g β hT p).1
  refine ⟨hA, ?_⟩
  intro q hq x j J
  have hx : x ∈ e.target := e.map_source hq
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have hat : ContDiffAt ℝ ∞ A x := hA.contDiffAt (hopen.mem_nhds hx)
  have hvalue (t : Fin 2 → TangentSpace (𝓡 4) q) : A x (j ∘ t) = β q t :=
    read_chartForm β p q hq t
  refine ⟨hat, hvalue, ?_⟩
  have hcenter :=
    OriginalScalarChartPullbackHasItsActualCyclicJet.scalar_chart_pullback_has_its_actual_cyclic_jet
      G g β hT q
  have hs : ContDiffAt ℝ ∞ (chartForm β q) (extChartAt (𝓡 4) q q) :=
    hcenter.2.1
  have hc (u v w : Model 4) :
      extDeriv (chartForm β q) (extChartAt (𝓡 4) q q)
        ![chartForward q q u,chartForward q q v,chartForward q q w] =
          J ![u,v,w] + J ![v,w,u] + J ![w,u,v] :=
    hcenter.2.2.2.2 u v w
  exact cyclic_in_fixed_chart β p q hq J hs hc

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ p : P,
      let e := extChartAt (𝓡 4) p;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      ContDiffOn ℝ ∞ A e.target ∧
      ∀ q : P, q ∈ e.source →
        let x := e q;
        let j := mfderiv (𝓡 4) (𝓡 4) e q;
        let J := CovariantSobolev.jetAt ℝ g Dref T 1 q;
        ContDiffAt ℝ ∞ A x ∧
        (∀ t : Fin 2 → TangentSpace (𝓡 4) q, A x (j ∘ t) = β q t) ∧
        (∀ u v w : Model 4, extDeriv A x ![u,v,w] =
          J ![E x u,E x v,E x w] + J ![E x v,E x w,E x u] + J ![E x w,E x u,E x v]) ∧
        ∀ u v w : TangentSpace (𝓡 4) q, extDeriv A x ![j u,j v,j w] =
          J ![u,v,w] + J ![v,w,u] + J ![w,u,v] := one_fixed_regular_chart_reads_the_physical_cyclic_jet_at_every_point

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint

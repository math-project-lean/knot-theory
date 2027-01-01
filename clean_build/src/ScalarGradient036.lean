import NaturalLine
import CovariantFlat036

noncomputable section
open Set
open Filter
open Topology
open Function
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open NativeTargetJets
open NativeInvariantSmoothing
open NativeExteriorJets
open KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart
open Knot036.Trivial
open GG29Construction

private theorem derivative_transport {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : E → G) (φ : E → E) (z : E)
    (D : E ≃L[ℝ] E) (T : F ≃L[ℝ] G)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (φ z))
    (hd : HasFDerivAt φ D.toContinuousLinearMap z)
    (he : (g ∘ φ) =ᶠ[𝓝 z] ((T : F → G) ∘ f)) (w : E) :
    fderiv ℝ g (φ z) w = T (fderiv ℝ f z (D.symm w)) := by
  have hLeft := (hg.hasFDerivAt.comp z hd).fderiv
  have hRight := (T.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hMap := hLeft.symm.trans ((he.fderiv_eq (𝕜 := ℝ)).trans hRight)
  have h := congrArg (fun U : E →L[ℝ] G => U (D.symm w)) hMap
  change fderiv ℝ g (φ z) (D (D.symm w)) = T (fderiv ℝ f z (D.symm w)) at h
  rwa [D.apply_symm_apply] at h

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (R0 : NativeOrderedTensorData A V (neutral B) 0)
  (s : ActualNativeCores.Scalar A V (neutral B) R0)

private def scalarSample (i : A.Chart) (z : A.Model) : V i :=
  s.val i z Fin.elim0

private theorem scalarSample_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (scalarSample B R0 s i) (A.domain i) := by
  have h := (continuousMultilinearCurryFin0 ℝ A.Model (V i)).contDiff.comp_contDiffOn
    (NativeCompactCore.core_smooth s i)
  apply h.congr
  intro z _
  exact congrArg (fun q : Fin 0 → A.Model => s.val i z q) (Subsingleton.elim _ 0)

private theorem scalarSample_diff (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    DifferentiableAt ℝ (scalarSample B R0 s i) z :=
  ((scalarSample_smooth B R0 s i).contDiffAt
    ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)

private theorem sample_deck (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ A.domain i) :
    scalarSample B R0 s i (A.deck i k z) = scalarSample B R0 s i z := by
  have h := congrArg (fun p : NativeOrdered A.dimension 0 (V i) => p Fin.elim0)
    ((NativeCompactCore.core_compatible s).1 i k z hz)
  change s.val i (A.deck i k z) Fin.elim0 =
    R0.deck i k z (s.val i z) Fin.elim0 at h
  rw [R0.deck_apply i k z hz] at h
  have hSlots : (fun j : Fin 0 => (A.deckDerivative i k z).symm (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → A.Model) := Subsingleton.elim _ _
  rw [hSlots] at h
  exact h

private theorem sample_arrow (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    scalarSample B R0 s (A.targetChart a) (A.arrow a z) =
      transfer B (A.sourceChart a) (A.targetChart a) (scalarSample B R0 s (A.sourceChart a) z) := by
  have h := congrArg
    (fun p : NativeOrdered A.dimension 0 (V (A.targetChart a)) => p Fin.elim0)
    ((NativeCompactCore.core_compatible s).2 a z hz)
  change s.val (A.targetChart a) (A.arrow a z) Fin.elim0 =
    R0.overlap a z (s.val (A.sourceChart a) z) Fin.elim0 at h
  rw [R0.overlap_apply a z hz] at h
  have hSlots : (fun j : Fin 0 => (A.derivative a z).symm (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → A.Model) := Subsingleton.elim _ _
  rw [hSlots] at h
  exact h

private def gradientChart (i : A.Chart) (z : A.Model) : NativeOrdered A.dimension 1 (V i) :=
  (continuousMultilinearCurryFin1 ℝ A.Model (V i)).symm
    (fderiv ℝ (scalarSample B R0 s i) z)

private theorem gradientChart_apply (i : A.Chart) (z : A.Model) (w : Fin 1 → A.Model) :
    gradientChart B R0 s i z w = fderiv ℝ (scalarSample B R0 s i) z (w 0) := by
  have hSlots : (![w 0] : Fin 1 → A.Model) = w := by
    funext j
    fin_cases j
    rfl
  calc
    _ = gradientChart B R0 s i z ![w 0] :=
      congrArg (fun q : Fin 1 → A.Model => gradientChart B R0 s i z q) hSlots.symm
    _ = _ := by
      rw [← Knot036.Cutoff.asLine_apply]
      exact congrArg (fun T : A.Model →L[ℝ] V i => T (w 0))
        ((continuousMultilinearCurryFin1 ℝ A.Model (V i)).apply_symm_apply
          (fderiv ℝ (scalarSample B R0 s i) z))

private theorem gradientChart_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (gradientChart B R0 s i) (A.domain i) := by
  have hDeriv : ContDiffOn ℝ ∞ (fderiv ℝ (scalarSample B R0 s i)) (A.domain i) := by
    intro z hz
    exact (((scalarSample_smooth B R0 s i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
  exact (continuousMultilinearCurryFin1 ℝ A.Model (V i)).symm.contDiff.comp_contDiffOn hDeriv

variable (R1 : NativeOrderedTensorData A V (neutral B) 1)

private theorem gradientChart_deck (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ A.domain i) :
    gradientChart B R0 s i (A.deck i k z) = R1.deck i k z (gradientChart B R0 s i z) := by
  let f := scalarSample B R0 s i
  let D := A.deckDerivative i k z
  let T := ContinuousLinearEquiv.refl ℝ (V i)
  have hGerm : (f ∘ A.deck i k) =ᶠ[𝓝 z] ((T : V i → V i) ∘ f) := by
    filter_upwards [(A.domain_open i).eventually_mem hz] with y hy
    exact sample_deck B R0 s i k y hy
  have hD : HasFDerivAt (A.deck i k) D.toContinuousLinearMap z := by
    have hMap := (A.deckDerivative_eq i k z hz).trans
      (fderivWithin_of_isOpen (A.domain_open i) hz)
    change HasFDerivAt (A.deck i k) (A.deckDerivative i k z).toContinuousLinearMap z
    rw [hMap]
    exact (((A.deck_smooth i k).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  apply ContinuousMultilinearMap.ext
  intro w
  rw [gradientChart_apply, R1.deck_apply i k z hz, gradientChart_apply]
  exact derivative_transport f f (A.deck i k) z D T
    (scalarSample_diff B R0 s i z hz)
    (scalarSample_diff B R0 s i (A.deck i k z) (A.deck_mem i k z hz)) hD hGerm (w 0)

private theorem gradientChart_arrow (L : NativeAtlasLaws A)
    (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    gradientChart B R0 s (A.targetChart a) (A.arrow a z) =
      R1.overlap a z (gradientChart B R0 s (A.sourceChart a) z) := by
  let f := scalarSample B R0 s (A.sourceChart a)
  let g := scalarSample B R0 s (A.targetChart a)
  let D := A.derivative a z
  let T := transfer B (A.sourceChart a) (A.targetChart a)
  have hGerm : (g ∘ A.arrow a) =ᶠ[𝓝 z] ((T : V (A.sourceChart a) → V (A.targetChart a)) ∘ f) := by
    filter_upwards [(A.arrowDomain_open a).eventually_mem hz] with y hy
    exact sample_arrow B R0 s a y hy
  have hD : HasFDerivAt (A.arrow a) D.toContinuousLinearMap z := by
    change HasFDerivAt (A.arrow a) (A.derivative a z).toContinuousLinearMap z
    rw [tangent_chart_deriv a z hz]
    exact (((A.arrow_smooth a).contDiffAt
      ((A.arrowDomain_open a).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hy : A.arrow a z ∈ A.domain (A.targetChart a) := by
    rw [← L.inverse_source a]
    exact A.arrowDomain_subset (L.inverse a) (L.inverse_mem a z hz)
  apply ContinuousMultilinearMap.ext
  intro w
  rw [gradientChart_apply, R1.overlap_apply a z hz, gradientChart_apply]
  exact derivative_transport f g (A.arrow a) z D T
    (scalarSample_diff B R0 s (A.sourceChart a) z (A.arrowDomain_subset a hz))
    (scalarSample_diff B R0 s (A.targetChart a) (A.arrow a z) hy) hD hGerm (w 0)

private def gradientFamily (i : A.Chart) : A.Model → NativeOrdered A.dimension 1 (V i) :=
  (A.domain i).indicator (gradientChart B R0 s i)

private theorem gradientFamily_on (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    gradientFamily B R0 s i z = gradientChart B R0 s i z :=
  indicator_of_mem hz _

variable [CompactSpace M]

def scalarGradient (B : NativeAdjointData A V)
    (R0 : NativeOrderedTensorData A V (neutral B) 0)
    (R1 : NativeOrderedTensorData A V (neutral B) 1)
    (L : NativeAtlasLaws A) (s : ActualNativeCores.Scalar A V (neutral B) R0) :
    ActualNativeCores.Source A V (neutral B) R1 := by
  refine NativeCompactCore.ofFamily (R := R1.toNativeLinearTransport) (gradientFamily B R0 s)
    (fun i => (gradientChart_smooth B R0 s i).congr (fun z hz => gradientFamily_on B R0 s i z hz))
    ?_ univ isCompact_univ (fun _ _ _ hz => (hz (mem_univ _)).elim)
    (fun i _ hz => indicator_of_notMem hz (gradientChart B R0 s i))
  constructor
  · intro i k z hz
    change gradientFamily B R0 s i (A.deck i k z) = R1.deck i k z (gradientFamily B R0 s i z)
    rw [gradientFamily_on B R0 s i z hz, gradientFamily_on B R0 s i _ (A.deck_mem i k z hz)]
    exact gradientChart_deck B R0 s R1 i k z hz
  · intro a z hz
    change gradientFamily B R0 s (A.targetChart a) (A.arrow a z) =
      R1.overlap a z (gradientFamily B R0 s (A.sourceChart a) z)
    rw [gradientFamily_on B R0 s _ _ (A.arrowDomain_subset a hz),
      gradientFamily_on B R0 s _ _ (A.arrow_mem a z hz)]
    exact gradientChart_arrow B R0 s R1 L a z hz

theorem scalarGradient_read (B : NativeAdjointData A V)
    (R0 : NativeOrderedTensorData A V (neutral B) 0)
    (R1 : NativeOrderedTensorData A V (neutral B) 1)
    (L : NativeAtlasLaws A) (s : ActualNativeCores.Scalar A V (neutral B) R0)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) (w : A.Model) :
    (scalarGradient B R0 R1 L s).val i z ![w] = fderiv ℝ (fun y => s.val i y Fin.elim0) z w := by
  change gradientFamily B R0 s i z ![w] = _
  rw [gradientFamily_on B R0 s i z hz, gradientChart_apply] <;> rfl

#print axioms scalarGradient
#print axioms scalarGradient_read

end Knot036.Coh
end

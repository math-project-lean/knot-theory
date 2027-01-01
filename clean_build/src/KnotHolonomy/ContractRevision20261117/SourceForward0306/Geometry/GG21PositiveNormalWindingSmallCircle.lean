import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingHomotopy
import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
noncomputable section
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

def scaledDerivative (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) : ℂ →L[ℝ] ℂ := r • A.toContinuousLinearMap

theorem scaledDerivative_det (A : ℂ ≃L[ℝ] ℂ) (r : ℝ) :
    normalDet (scaledDerivative A r)=r^2*normalDet A.toContinuousLinearMap := by
  simp only [normalDet,scaledDerivative,ContinuousLinearMap.smul_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem scaledDerivative_positive (A : ℂ ≃L[ℝ] ℂ) (hA : 0<normalDet A.toContinuousLinearMap)
    (r : ℝ) (hr : 0<r) : 0<normalDet (scaledDerivative A r) := by
  rw [scaledDerivative_det]
  positivity

def circleVector (r : ℝ) (z : Circle) : ℂ := r • (z:ℂ)

theorem circleVector_norm (r : ℝ) (hr : 0<r) (z : Circle) : ‖circleVector r z‖=r := by
  simp [circleVector,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

theorem circleVector_ne_zero (r : ℝ) (hr : 0<r) (z : Circle) : circleVector r z≠0 :=
  smul_ne_zero (ne_of_gt hr) (Circle.coe_ne_zero z)

theorem small_circle_nonzero (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (δ : ℝ)
    (hsafe : ∀ v : ℂ, ‖v‖<δ → v≠0 → ∀ t∈Icc (0:ℝ) 1, A v+t • (F v-A v)≠0)
    (r : ℝ) (hr : 0<r) (hrδ : r<δ) (z : Circle) : F (circleVector r z)≠0 := by
  have h := hsafe (circleVector r z) (by rw [circleVector_norm r hr];exact hrδ)
    (circleVector_ne_zero r hr z) 1 (by norm_num)
  simpa using h

def nonlinearCircle (F : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun z : Circle => F (circleVector r z)))
    (hn : ∀ z : Circle, F (circleVector r z)≠0) : C(Circle,PuncturedNormal) :=
  puncturedMap (fun z => F (circleVector r z)) hc hn

def smallLinearizationHomotopy (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0<normalDet A.toContinuousLinearMap) (δ : ℝ)
    (hsafe : ∀ v : ℂ, ‖v‖<δ → v≠0 → ∀ t∈Icc (0:ℝ) 1, A v+t • (F v-A v)≠0)
    (r : ℝ) (hr : 0<r) (hrδ : r<δ)
    (hc : Continuous (fun z : Circle => F (circleVector r z))) :
    (positiveLinearCircle (scaledDerivative A r) (scaledDerivative_positive A hA r hr)).Homotopy
      (nonlinearCircle F r hc (small_circle_nonzero F A δ hsafe r hr hrδ)) := by
  apply puncturedHomotopy _ _ (fun x => A (circleVector r x.2)+(x.1:ℝ) •
    (F (circleVector r x.2)-A (circleVector r x.2)))
  · have hz : Continuous (fun x : unitInterval×Circle => (x.2:ℂ)) := continuous_subtype_val.comp continuous_snd
    have hv : Continuous (fun x : unitInterval×Circle => circleVector r x.2) := by
      have hh := (continuous_const : Continuous (fun _ : unitInterval×Circle => (r:ℂ))).mul hz
      have he : ((fun _ : unitInterval×Circle => (r:ℂ)) * (fun x => (x.2:ℂ))) =
          (fun x : unitInterval×Circle => circleVector r x.2) := by
        funext x
        rfl
      rw [he] at hh
      exact hh
    have ha := A.continuous.comp hv
    have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ha.add (ht.smul ((hc.comp continuous_snd).sub ha))
  · intro x
    exact hsafe (circleVector r x.2) (by rw [circleVector_norm r hr];exact hrδ)
      (circleVector_ne_zero r hr x.2) x.1 x.1.property
  · intro z
    change A (r • (z:ℂ)) + (0:ℝ) • _ = r • A (z:ℂ)
    rw [zero_smul,add_zero]
    exact A.map_smul r (z:ℂ)
  · intro z
    simp [nonlinearCircle,puncturedMap]

def smallPositiveHomotopy (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0<normalDet A.toContinuousLinearMap) (δ : ℝ)
    (hsafe : ∀ v : ℂ, ‖v‖<δ → v≠0 → ∀ t∈Icc (0:ℝ) 1, A v+t • (F v-A v)≠0)
    (r : ℝ) (hr : 0<r) (hrδ : r<δ)
    (hc : Continuous (fun z : Circle => F (circleVector r z))) :
    (nonlinearCircle F r hc (small_circle_nonzero F A δ hsafe r hr hrδ)).Homotopy positiveCircle :=
  (smallLinearizationHomotopy F A hA δ hsafe r hr hrδ hc).symm.trans
    (positiveLinearHomotopy (scaledDerivative A r) (scaledDerivative_positive A hA r hr))

#print axioms smallPositiveHomotopy
/-- The safe radius and positive class homotopy are produced from the actual derivative.
Only continuity of the actual restricted circle map is needed, so local C1 charts suffice. -/
theorem exists_positive_small_circle (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) :
    ∃ δ>0, ∀ r, 0<r → r<δ →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hn : ∀ z : Circle, F (circleVector r z)≠0,
        (nonlinearCircle F r hc hn).Homotopic positiveCircle := by
  obtain ⟨δ,hδ,hsafe⟩ := exists_nonzero_linearization_ball F hF0 A hD
  refine ⟨δ,hδ,?_⟩
  intro r hr hrδ hc
  exact ⟨small_circle_nonzero F A δ hsafe r hr hrδ,
    ⟨smallPositiveHomotopy F A hA δ hsafe r hr hrδ hc⟩⟩

#print axioms exists_positive_small_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

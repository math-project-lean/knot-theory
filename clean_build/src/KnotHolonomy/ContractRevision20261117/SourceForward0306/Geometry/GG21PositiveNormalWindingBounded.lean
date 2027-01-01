import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingBall
noncomputable section
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

def SafeBound (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (δ : ℝ) : Prop :=
  ∀ v : ℂ, ‖v‖<δ → v≠0 → ∀ t∈Icc (0:ℝ) 1,
    (A v+t • (F v-A v)≠0) ∧
    ‖A v+t • (F v-A v)‖≤(‖A.toContinuousLinearMap‖+1)*‖v‖

theorem safeBound_circle (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (δ R r : ℝ)
    (hsafe : SafeBound F A δ) (hr : 0<r) (hrδ : r<δ)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R) (z : Circle) :
    ‖F (circleVector r z)‖<R ∧ F (circleVector r z)≠0 := by
  obtain ⟨hn,hb⟩ := hsafe (circleVector r z) (by rw [circleVector_norm r hr];exact hrδ)
    (circleVector_ne_zero r hr z) 1 (by norm_num)
  have hn' : F (circleVector r z)≠0 := by simpa using hn
  have hb' : ‖F (circleVector r z)‖≤(‖A.toContinuousLinearMap‖+1)*r := by
    simpa only [one_smul,add_sub_cancel,circleVector_norm r hr] using hb
  exact ⟨hb'.trans_lt hR,hn'⟩

def nonlinearBallCircle (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (δ R r : ℝ)
    (hsafe : SafeBound F A δ) (hr : 0<r) (hrδ : r<δ)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R)
    (hc : Continuous (fun z : Circle => F (circleVector r z))) : C(Circle,PuncturedBall R) :=
  ballMap R (fun z => F (circleVector r z)) hc (safeBound_circle F A δ R r hsafe hr hrδ hR)

theorem smaller_linear_bound (A : ℂ ≃L[ℝ] ℂ) (R r : ℝ) (hr : 0<r)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R) : ‖A.toContinuousLinearMap‖*r<R := by
  nlinarith

theorem smaller_radius_bound (A : ℂ ≃L[ℝ] ℂ) (R r : ℝ) (hr : 0<r)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R) : r<R := by
  nlinarith [norm_nonneg A.toContinuousLinearMap]

def boundedLinearizationHomotopy (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ) (δ R r : ℝ)
    (hsafe : SafeBound F A δ) (hr : 0<r) (hrδ : r<δ)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R)
    (hc : Continuous (fun z : Circle => F (circleVector r z))) :
    (linearBallCircle R A r hr (smaller_linear_bound A R r hr hR)).Homotopy
      (nonlinearBallCircle F A δ R r hsafe hr hrδ hR hc) := by
  apply ballHomotopy _ _ (fun x => A (circleVector r x.2)+(x.1:ℝ) •
    (F (circleVector r x.2)-A (circleVector r x.2)))
  · have hv : Continuous (fun x : unitInterval×Circle => circleVector r x.2) :=
      (circleVector_continuous r).comp continuous_snd
    have ha := A.continuous.comp hv
    have ht : Continuous (fun x : unitInterval×Circle => (x.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ha.add (ht.smul ((hc.comp continuous_snd).sub ha))
  · intro x
    obtain ⟨hn,hb⟩ := hsafe (circleVector r x.2) (by rw [circleVector_norm r hr];exact hrδ)
      (circleVector_ne_zero r hr x.2) x.1 x.1.property
    refine ⟨?_,hn⟩
    rw [circleVector_norm r hr] at hb
    exact hb.trans_lt hR
  · intro z
    change A (circleVector r z)+(0:ℝ) • _=A (circleVector r z)
    rw [zero_smul,add_zero]
  · intro z
    change A (circleVector r z)+(1:ℝ) • (F (circleVector r z)-A (circleVector r z))=F (circleVector r z)
    simp

def boundedPositiveHomotopy (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0<normalDet A.toContinuousLinearMap) (δ R r : ℝ)
    (hsafe : SafeBound F A δ) (hr : 0<r) (hrδ : r<δ)
    (hR : (‖A.toContinuousLinearMap‖+1)*r<R)
    (hc : Continuous (fun z : Circle => F (circleVector r z))) :
    (nonlinearBallCircle F A δ R r hsafe hr hrδ hR hc).Homotopy
      (positiveBallCircle R r hr (smaller_radius_bound A R r hr hR)) :=
  (boundedLinearizationHomotopy F A δ R r hsafe hr hrδ hR hc).symm.trans
    ((boundedColumnHomotopy R A hA r hr (smaller_linear_bound A R r hr hR)).trans
      (boundedCoefficientHomotopy R (linearCoefficient A r) (linearCoefficient_ne_zero A r hr)
        ((linearCoefficient_norm_le A r hr).trans_lt (smaller_linear_bound A R r hr hR))
        r hr (smaller_radius_bound A R r hr hR)))

#print axioms boundedPositiveHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
open DifferentialGeometry.Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19

/-- A genuine small ball is preserved throughout the produced homotopy. -/
theorem exists_positive_circle_in_ball (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) (R : ℝ) (hR : 0<R) :
    ∃ ε>0, ε≤R/(‖A.toContinuousLinearMap‖+1) ∧ ∀ r (hr : 0<r), r<ε →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hrR : r<R, ∃ hs : ∀ z : Circle, ‖F (circleVector r z)‖<R ∧ F (circleVector r z)≠0,
        (ballMap R (fun z => F (circleVector r z)) hc hs).Homotopic
          (positiveBallCircle R r hr hrR) := by
  obtain ⟨δ,hδ,hsafe⟩ := exists_safe_bounded_linearization F hF0 A hD
  have hp : 0<‖A.toContinuousLinearMap‖+1 := by positivity
  refine ⟨min δ (R/(‖A.toContinuousLinearMap‖+1)),lt_min hδ (div_pos hR hp),min_le_right _ _,?_⟩
  intro r hr hrε hc
  have hrd : r<δ := hrε.trans_le (min_le_left _ _)
  have hrr : (‖A.toContinuousLinearMap‖+1)*r<R := by
    have h := (lt_div_iff₀ hp).mp (hrε.trans_le (min_le_right δ _))
    nlinarith
  exact ⟨smaller_radius_bound A R r hr hrr,safeBound_circle F A δ R r hsafe hr hrd hrr,
    ⟨boundedPositiveHomotopy F A hA δ R r hsafe hr hrd hrr hc⟩⟩

/-- Every actual continuous tube-coordinate inclusion consumes the bounded homotopy.
No preferred meridian or physical linking value is supplied as a premise. -/
theorem exists_positive_circle_tube_homology (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0)
    (hA : 0<normalDet A.toContinuousLinearMap) (R : ℝ) (hR : 0<R) :
    ∃ ε>0, ∀ r (hr : 0<r), r<ε →
      ∀ hc : Continuous (fun z : Circle => F (circleVector r z)),
      ∃ hrR : r<R, ∃ hs : ∀ z : Circle, ‖F (circleVector r z)‖<R ∧ F (circleVector r z)≠0,
        ∀ (X : Type) [TopologicalSpace X] (tube : C(PuncturedBall R,X)),
          integralSingularHomologyMap 1 (tube.comp (ballMap R (fun z => F (circleVector r z)) hc hs)) positiveCircleClass =
            integralSingularHomologyMap 1 (tube.comp (positiveBallCircle R r hr hrR)) positiveCircleClass := by
  obtain ⟨ε,hε,_,hall⟩ := exists_positive_circle_in_ball F hF0 A hD hA R hR
  refine ⟨ε,hε,?_⟩
  intro r hr hrε hc
  obtain ⟨hrR,hs,hh⟩ := hall r hr hrε hc
  refine ⟨hrR,hs,?_⟩
  intro X inst tube
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp]
  have h := congrArg (fun L => L positiveCircleClass) (integralSingularHomologyMap_homotopic 1 hh)
  exact congrArg (integralSingularHomologyMap 1 tube) h

#print axioms exists_positive_circle_in_ball
#print axioms exists_positive_circle_tube_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

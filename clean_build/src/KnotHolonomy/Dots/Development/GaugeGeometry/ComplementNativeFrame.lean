import KnotHolonomy.Dots.Development.GaugeGeometry.ComplementFrameCoordinates
import KnotHolonomy.Dots.Development.GaugeGeometry.ComplementFrameNeighborhood
import KnotHolonomy.Dots.Development.GaugeGeometry.OpenDomainPullback

/-!
# Actual local native SU2 frames on the fixed knot complement

The coordinate frame is transferred to the actual chart-ball neighborhood in
Complement K. Its equation is the native PDE for the literal inclusion pullback
of the original canonical tangent form. The actual restricted chart geometry,
positive radius, center membership and simple connectivity remain explicit.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace TopologicalSpace Set Metric ChartedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry

/-- Original tangent values are recovered by the actual chart coefficient
and actual forward-chart tangent velocity, throughout the true chart source. -/
theorem complementChartForm_chartVelocity (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a p : Complement K)
    (hp : p ∈ (extChartAt (𝓡 3) a).source) (v : TangentSpace (𝓡 3) p) :
    complementChartForm K A a (extChartAt (𝓡 3) a p) (chartVelocity K a p v) = A p v := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) hp
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hv := congrArg (fun L => L v) hi
  change mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm
    (extChartAt (𝓡 3) a p)
    (mfderiv (𝓡 3) 𝓘(ℝ, ComplementCoordinates) (extChartAt (𝓡 3) a) p v) = v at hv
  simp only [complementChartForm, coordinatePullback_apply, chartVelocity, mvfderiv,
    ContinuousLinearMap.comp_apply]
  have he := congrArg (fun w => A ((extChartAt (𝓡 3) a).symm (extChartAt (𝓡 3) a p)) w) hv
  exact he.trans (congrArg (fun q => A q v) ((extChartAt (𝓡 3) a).left_inv hp))

/-- The coordinate-ball native form is literally the pullback of the original
complement form along the actual restricted inverse chart. -/
theorem complementFrame_openDomain_pullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) (r : ℝ)
    (hr : ball (extChartAt (𝓡 3) a a) r ⊆ (extChartAt (𝓡 3) a).target) :
    openDomainForm (⟨ball (extChartAt (𝓡 3) a a) r, isOpen_ball⟩ : Opens ComplementCoordinates)
      (complementChartForm K A a) =
      manifoldPullback 𝓘(ℝ, ComplementCoordinates) (𝓡 3) A
        (fun x : (⟨ball (extChartAt (𝓡 3) a a) r, isOpen_ball⟩ : Opens ComplementCoordinates) =>
          (extChartAt (𝓡 3) a).symm (x : ComplementCoordinates)) :=
  openDomainForm_coordinatePullback (𝓡 3) _ A (extChartAt (𝓡 3) a).symm
    (fun _ hx => (complementChartInverse_contMDiffAt K a (hr hx)).mdifferentiableAt (by simp))

/-- The actual local SU2 frame on the original complement neighborhood,
obtained by composing the constructed coordinate matrix with the actual chart. -/
def complementNeighborhoodSU2Frame (K : Representative) (a : Complement K) (r : ℝ)
    (U : ComplementCoordinates → Matrix2)
    (hSU : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2) :
    complementFrameNeighborhood K a r → SU2 := fun p =>
  ⟨U (extChartAt (𝓡 3) a (p : Complement K)), hSU _ p.property.2⟩

/-- Actual local matrix smoothness transfers to the actual open complement
submanifold, with no extension beyond that neighborhood. -/
theorem complementNeighborhoodSU2Frame_contMDiff (K : Representative)
    (a : Complement K) (r : ℝ) (U : ComplementCoordinates → Matrix2)
    (hSU : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2)
    (hU : ContDiffOn ℝ ∞ U (ball (extChartAt (𝓡 3) a a) r)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun p : complementFrameNeighborhood K a r =>
        (complementNeighborhoodSU2Frame K a r U hSU p : Matrix2)) :=
  hU.contMDiffOn.comp_contMDiff (complementFrameNeighborhood_chart_contMDiff K a r)
    (fun p => p.property.2)

/-- The actual coordinate frame PDE gives the genuine native tangent PDE for
the literal pullback of original A along the neighborhood inclusion. -/
theorem complementNeighborhoodSU2Frame_mvfderiv (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) (r : ℝ)
    (U : ComplementCoordinates → Matrix2)
    (hSU : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2)
    (hU : ContDiffOn ℝ ∞ U (ball (extChartAt (𝓡 3) a a) r))
    (hPDE : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, ∀ v : ComplementCoordinates,
      fderiv ℝ U x v = -(complementChartForm K A a x v * U x))
    (p : complementFrameNeighborhood K a r) (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q : complementFrameNeighborhood K a r =>
        (complementNeighborhoodSU2Frame K a r U hSU q : Matrix2)) p v =
      -(manifoldPullback (𝓡 3) (𝓡 3) A
        (Subtype.val : complementFrameNeighborhood K a r → Complement K) p v *
          (complementNeighborhoodSU2Frame K a r U hSU p : Matrix2)) := by
  have hUa : DifferentiableAt ℝ U (extChartAt (𝓡 3) a (p : Complement K)) :=
    ((hU _ p.property.2).contDiffAt (isOpen_ball.mem_nhds p.property.2)).differentiableAt (by simp)
  have hchart := (complementFrameNeighborhood_chart_contMDiff K a r).mdifferentiable (by simp) p
  have hUcomp := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] Matrix2 => L v)
    (mvfderiv_comp p hUa.mdifferentiableAt hchart)
  rw [mvfderiv_eq_fderiv] at hUcomp
  change mvfderiv (𝓡 3) (fun q : complementFrameNeighborhood K a r =>
      U (extChartAt (𝓡 3) a (q : Complement K))) p v =
    fderiv ℝ U (extChartAt (𝓡 3) a (p : Complement K))
      (mvfderiv (𝓡 3) (fun q : complementFrameNeighborhood K a r =>
        extChartAt (𝓡 3) a (q : Complement K)) p v) at hUcomp
  have hi := (contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
    (U := complementFrameNeighborhood K a r)).mdifferentiable (by simp) p
  have hc := congrArg (fun L : TangentSpace (𝓡 3) p →L[ℝ] ComplementCoordinates => L v)
    (mvfderiv_comp p
      ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) p.property.1).mdifferentiableAt (by simp)) hi)
  change mvfderiv (𝓡 3) (fun q : complementFrameNeighborhood K a r =>
      extChartAt (𝓡 3) a (q : Complement K)) p v =
    chartVelocity K a (p : Complement K)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : complementFrameNeighborhood K a r → Complement K) p v) at hc
  have hd := hUcomp.trans (congrArg (fderiv ℝ U (extChartAt (𝓡 3) a (p : Complement K))) hc)
  have hrecover := complementChartForm_chartVelocity K A a (p : Complement K)
    (by
      rw [extChartAt_source]
      exact ((mem_complementFrameNeighborhood_iff K a (p : Complement K) r).mp p.property).1)
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : complementFrameNeighborhood K a r → Complement K) p v)
  exact hd.trans ((hPDE _ p.property.2 _).trans
    (congrArg (fun B : Matrix2 => -(B * U (extChartAt (𝓡 3) a (p : Complement K)))) hrecover))

/-- Full-SU2 faithful columns of the constructed local frame are parallel
for the original native connection restricted to the actual neighborhood. -/
theorem complementNeighborhoodSU2Frame_nativeParallel (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) (r : ℝ)
    (U : ComplementCoordinates → Matrix2)
    (hSU : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2)
    (hU : ContDiffOn ℝ ∞ U (ball (extChartAt (𝓡 3) a a) r))
    (hPDE : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, ∀ v : ComplementCoordinates,
      fderiv ℝ U x v = -(complementChartForm K A a x v * U x))
    (c : FundamentalFiber) (p : complementFrameNeighborhood K a r) (v : TangentSpace (𝓡 3) p) :
    nativeFundamentalConnection (𝓡 3)
      (manifoldPullback (𝓡 3) (𝓡 3) A
        (Subtype.val : complementFrameNeighborhood K a r → Complement K))
      (fun q => fundamentalAction (complementNeighborhoodSU2Frame K a r U hSU q) c) p v = 0 :=
  nativeFundamentalConnection_su2Frame_parallel (𝓡 3) _ _
    ((complementNeighborhoodSU2Frame_contMDiff K a r U hSU hU).mdifferentiable (by simp))
    (complementNeighborhoodSU2Frame_mvfderiv K A a r U hSU hU hPDE) c p v

/-- The actual inverse full-SU2 gauge trivializes the original form on this
actual open complement neighborhood. -/
theorem complementNeighborhoodSU2Frame_inverseGauge (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (a : Complement K) (r : ℝ)
    (U : ComplementCoordinates → Matrix2)
    (hSU : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, U x ∈ SU2)
    (hU : ContDiffOn ℝ ∞ U (ball (extChartAt (𝓡 3) a a) r))
    (hPDE : ∀ x ∈ ball (extChartAt (𝓡 3) a a) r, ∀ v : ComplementCoordinates,
      fderiv ℝ U x v = -(complementChartForm K A a x v * U x)) :
    manifoldGaugeTransform (𝓡 3)
      (manifoldPullback (𝓡 3) (𝓡 3) A
        (Subtype.val : complementFrameNeighborhood K a r → Complement K))
      (fun q => (complementNeighborhoodSU2Frame K a r U hSU q)⁻¹) = 0 :=
  manifoldGaugeTransform_inverse_of_parallelFrame (𝓡 3) _ _
    ((complementNeighborhoodSU2Frame_contMDiff K a r U hSU hU).mdifferentiable (by simp))
    (complementNeighborhoodSU2Frame_mvfderiv K A a r U hSU hU hPDE)

/-- Genuine local nonabelian Poincare on the actual Complement K: at every
point of a supplied smooth flat su2-valued original form, there is an actual
simply connected open chart-ball neighborhood with a smooth full-SU2 native
parallel frame and actual inverse-gauge zero. All geometric data are retained. -/
theorem exists_complement_smooth_SU2_nativeFrame (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0) (a : Complement K) :
    ∃ r : ℝ, 0 < r ∧ ball (extChartAt (𝓡 3) a a) r ⊆ (extChartAt (𝓡 3) a).target ∧
      let S := complementFrameNeighborhood K a r
      a ∈ S ∧ IsSimplyConnected (S : Set (Complement K)) ∧
      ∃ g : S → SU2,
        ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)) ∧
        (∀ p v, mvfderiv (𝓡 3) (fun q : S => (g q : Matrix2)) p v =
          -(manifoldPullback (𝓡 3) (𝓡 3) A (Subtype.val : S → Complement K) p v * (g p : Matrix2))) ∧
        (∀ (c : FundamentalFiber) (p : S) (v : TangentSpace (𝓡 3) p),
          nativeFundamentalConnection (𝓡 3)
            (manifoldPullback (𝓡 3) (𝓡 3) A (Subtype.val : S → Complement K))
            (fun q => fundamentalAction (g q) c) p v = 0) ∧
        manifoldGaugeTransform (𝓡 3)
          (manifoldPullback (𝓡 3) (𝓡 3) A (Subtype.val : S → Complement K)) (fun p => (g p)⁻¹) = 0 := by
  obtain ⟨r, hr, hrTarget, U, hU, hSU, hPDE⟩ :=
    exists_complementChart_smooth_SU2_matrixFrame K A hA hreg hflat a
  exact ⟨r, hr, hrTarget, mem_complementFrameNeighborhood K a r hr,
    complementFrameNeighborhood_simplyConnected K a r hr hrTarget,
    complementNeighborhoodSU2Frame K a r U hSU,
    complementNeighborhoodSU2Frame_contMDiff K a r U hSU hU,
    complementNeighborhoodSU2Frame_mvfderiv K A a r U hSU hU hPDE,
    complementNeighborhoodSU2Frame_nativeParallel K A a r U hSU hU hPDE,
    complementNeighborhoodSU2Frame_inverseGauge K A a r U hSU hU hPDE⟩

end KnotHolonomy.Dots.Development.GaugeGeometry
